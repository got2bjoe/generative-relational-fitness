#!/usr/bin/env python3
"""
GRF Empirical Investigation Across Two Independently Established Natural Systems.

Dataset 1: E. coli core metabolic network (BiGG e_coli_core.json; Orth et al. 2010)
  URL: https://bigg.ucsd.edu/static/models/e_coli_core.json
  SHA-256: 7bedec10576cfe935b19218dc881f3fb14f890a1871448fc19a9b4ee15b448d8
  Tests:
    - Benchmark 1A: Single-gene essentiality (137 genes) under aerobic glucose minimal
      medium (EX_glc__D_e lb=-10, EX_o2_e lb=-1000). Compares:
        * Substance baselines: gene reaction degree, max/mean metabolite degree
        * GRF qualitative enabling-cut (CE46): forward stoichiometric reachability
          from exchange food set to biomass precursors (pure qualitative closure)
        * GRF stoichiometric sole-producer bottleneck (CE47): whether gene knockout
          removes the sole remaining reaction capable of producing any required
          biomass reactant under steady-state directionality
    - Benchmark 1B: Pairwise synthetic lethality across ALL non-essential gene pairs
      (A viable alone, B viable alone, {A, B} lethal together — real biological
      collective viability from individually dispensable parts & minimal 2-cuts).
      Compares GRF shared-reaction (GPR isozyme OR-cut) and shared-metabolite-producer
      2-cut detectors against degree-product / degree-sum substance baselines.

Dataset 2: Web of Life empirical plant-pollinator mutualistic networks
  - M_PL_001 (Arroyo et al. 1982, Andean shrub-pollinator web)
  - M_PL_044 (Kato et al. 1990 / Kakutani et al. 1990, Japanese forest web)
  URLs: https://www.web-of-life.es/get_networks.php?network_name=M_PL_001 (and M_PL_044)
  Tests:
    - Benchmark 2A: Single-species removal triggering secondary extinction (partner
      loses ALL remaining mutualistic links) — compares species degree & partner
      redundancy (GRF enabling-cut) against intrinsic weight/degree centrality.
    - Benchmark 2B: Pairwise synthetic secondary extinction (two individually
      non-triggering species whose JOINT removal leaves >= 1 partner species with
      zero remaining links — minimal 2-element enabling cut, CE46). Compares GRF
      shared-partner 2-cut detector against degree-sum / weight-sum baselines.

Copyright (c) 2026 Joseph Michael Garrity (MIT License for experiments/).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import re
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Set, Tuple

import numpy as np
from scipy.optimize import linprog


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# GPR Boolean parser (safe recursive-descent, zero eval)
# ---------------------------------------------------------------------------

def tokenize_gpr(expr: str) -> List[str]:
    return re.findall(r"\(|\)|\band\b|\bor\b|[A-Za-z0-9_.\-]+", expr)


def eval_gpr(expr: str, active_genes: Set[str]) -> bool:
    tokens = tokenize_gpr(expr)
    if not tokens:
        return True
    pos = 0

    def parse_or() -> bool:
        nonlocal pos
        val = parse_and()
        while pos < len(tokens) and tokens[pos] == "or":
            pos += 1
            rhs = parse_and()
            val = val or rhs
        return val

    def parse_and() -> bool:
        nonlocal pos
        val = parse_atom()
        while pos < len(tokens) and tokens[pos] == "and":
            pos += 1
            rhs = parse_atom()
            val = val and rhs
        return val

    def parse_atom() -> bool:
        nonlocal pos
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            val = parse_or()
            if pos < len(tokens) and tokens[pos] == ")":
                pos += 1
            return val
        pos += 1
        return tok in active_genes

    return parse_or()


def genes_in_gpr(expr: str) -> Set[str]:
    return {t for t in tokenize_gpr(expr) if t not in ("(", ")", "and", "or")}


# ---------------------------------------------------------------------------
# Metrics helper
# ---------------------------------------------------------------------------

def prf1(tp: int, fp: int, fn: int, total: int, pos_total: int) -> Dict[str, float]:
    prec = tp / (tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / (tp + fn) if (tp + fn) > 0 else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) > 0 else 0.0
    base_rate = pos_total / total if total > 0 else 0.0
    enrich = (prec / base_rate) if base_rate > 0 else 0.0
    return {
        "tp": tp, "fp": fp, "fn": fn,
        "precision": round(prec, 4),
        "recall": round(rec, 4),
        "f1": round(f1, 4),
        "base_rate": round(base_rate, 6),
        "enrichment_over_random": round(enrich, 2),
    }


def precision_at_k(scores: List[Tuple[float, bool]], k: int) -> Dict[str, float]:
    ranked = sorted(scores, key=lambda x: (-x[0], 0))
    top = ranked[:k]
    tp = sum(1 for _, lab in top if lab)
    pos_total = sum(1 for _, lab in scores if lab)
    fp = k - tp
    fn = pos_total - tp
    return prf1(tp, fp, fn, len(scores), pos_total)


# ---------------------------------------------------------------------------
# Dataset 1: E. coli core metabolism (BiGG e_coli_core.json)
# ---------------------------------------------------------------------------

def run_ecoli(model_path: Path) -> Dict[str, object]:
    model = json.loads(model_path.read_text())
    mets = [m["id"] for m in model["metabolites"]]
    met_idx = {m: i for i, m in enumerate(mets)}
    rxns = model["reactions"]
    rxn_idx = {r["id"]: i for i, r in enumerate(rxns)}
    genes = sorted(g["id"] for g in model["genes"])
    all_genes = set(genes)

    n_met, n_rxn = len(mets), len(rxns)
    S = np.zeros((n_met, n_rxn))
    lb = np.zeros(n_rxn)
    ub = np.zeros(n_rxn)
    c = np.zeros(n_rxn)
    bio_id = "BIOMASS_Ecoli_core_w_GAM"

    for j, r in enumerate(rxns):
        for m, coeff in r["metabolites"].items():
            S[met_idx[m], j] = coeff
        lb[j] = r["lower_bound"]
        ub[j] = r["upper_bound"]
        if r["id"] == bio_id:
            c[j] = -1.0  # maximize biomass

    # Ensure standard aerobic glucose minimal medium
    if "EX_glc__D_e" in rxn_idx:
        lb[rxn_idx["EX_glc__D_e"]] = -10.0
    if "EX_o2_e" in rxn_idx:
        lb[rxn_idx["EX_o2_e"]] = -1000.0

    b_eq = np.zeros(n_met)

    def solve_fba(blocked_rxns: Set[int]) -> float:
        cur_lb = lb.copy()
        cur_ub = ub.copy()
        for j in blocked_rxns:
            cur_lb[j] = 0.0
            cur_ub[j] = 0.0
        bounds = [(float(cur_lb[j]), float(cur_ub[j])) for j in range(n_rxn)]
        res = linprog(c, A_eq=S, b_eq=b_eq, bounds=bounds, method="highs")
        if res.success and res.fun is not None:
            return float(-res.fun)
        return 0.0

    wt_growth = solve_fba(set())
    thresh = 0.01 * wt_growth

    # Precompute gene -> reactions and GPR dependencies
    rxn_gprs = [r.get("gene_reaction_rule", "") for r in rxns]
    rxn_genes = [genes_in_gpr(g) for g in rxn_gprs]
    gene_to_rxns: Dict[str, Set[int]] = {g: set() for g in genes}
    for j, gs in enumerate(rxn_genes):
        for g in gs:
            if g in gene_to_rxns:
                gene_to_rxns[g].add(j)

    # Identify food metabolites (exchange reactions with lb < 0) and biomass reactants
    food_mets: Set[int] = set()
    for j, r in enumerate(rxns):
        if len(r["metabolites"]) == 1 and lb[j] < 0:
            m = next(iter(r["metabolites"]))
            food_mets.add(met_idx[m])
    bio_j = rxn_idx[bio_id]
    bio_reactants = {met_idx[m] for m, coeff in rxns[bio_j]["metabolites"].items() if coeff < 0}
    bio_products = {met_idx[m] for m, coeff in rxns[bio_j]["metabolites"].items() if coeff > 0}

    # Directed qualitative reachability closure (RPCS/RAF-style) ignoring stoichiometry
    def qual_reach_from(seed: Set[int], blocked: Set[int]) -> Tuple[bool, int]:
        avail = set(seed)
        changed = True
        while changed:
            changed = False
            for j, r in enumerate(rxns):
                if j in blocked or j == bio_j:
                    continue
                subs_fwd = {met_idx[m] for m, v in r["metabolites"].items() if v < 0}
                prods_fwd = {met_idx[m] for m, v in r["metabolites"].items() if v > 0}
                if ub[j] > 0 and subs_fwd.issubset(avail):
                    new = prods_fwd - avail
                    if new:
                        avail |= new
                        changed = True
                if lb[j] < 0 and prods_fwd.issubset(avail):
                    new = subs_fwd - avail
                    if new:
                        avail |= new
                        changed = True
        reached = len(bio_reactants & avail)
        return (reached == len(bio_reactants)), reached

    # Real-world A2/RPCS bootstrap ladder:
    #   (1) food_mets only (CAF test)
    #   (2) food_mets + intracellular cofactors
    #   (3) food_mets + cofactors + 1 trace derivative intermediate pep_c (RAF bootstrap test)
    cofactors = {
        met_idx[m]
        for m in ["atp_c", "adp_c", "amp_c", "nad_c", "nadh_c", "nadp_c", "nadph_c", "coa_c", "pi_c", "h2o_c", "h_c"]
        if m in met_idx
    }
    pep_seed = {met_idx["pep_c"]}
    boot_seed = food_mets | cofactors | pep_seed
    wt_food_ok, wt_food_reached = qual_reach_from(food_mets, set())
    wt_cof_ok, wt_cof_reached = qual_reach_from(food_mets | cofactors, set())
    wt_boot_ok, wt_boot_reached = qual_reach_from(boot_seed, set())

    def qual_reach_all_bio(blocked: Set[int]) -> Tuple[bool, int]:
        return qual_reach_from(boot_seed, blocked)

    # Producers of every metabolite (respecting bounds)
    producers_of: Dict[int, Set[int]] = defaultdict(set)
    for j, r in enumerate(rxns):
        if j == bio_j:
            continue
        for m, v in r["metabolites"].items():
            mi = met_idx[m]
            if (v > 0 and ub[j] > 0) or (v < 0 and lb[j] < 0):
                producers_of[mi].add(j)

    # Metabolite degrees
    met_deg = np.sum(S != 0, axis=1)

    # Benchmark 1A: Single-gene knockouts
    single_growth: Dict[str, float] = {}
    single_essential: Dict[str, bool] = {}
    blocked_by_gene: Dict[str, Set[int]] = {}
    for g in genes:
        active = all_genes - {g}
        blk = {j for j in gene_to_rxns[g] if rxn_gprs[j] and not eval_gpr(rxn_gprs[j], active)}
        blocked_by_gene[g] = blk
        gr = solve_fba(blk)
        single_growth[g] = gr
        single_essential[g] = (gr < thresh)

    ess_genes = [g for g in genes if single_essential[g]]
    non_ess_genes = [g for g in genes if not single_essential[g]]
    n_ess = len(ess_genes)

    # Predictors for 1A
    tp_q = fp_q = fn_q = 0
    tp_p = fp_p = fn_p = 0
    deg_scores = []
    metdeg_scores = []
    qual_missed = []
    siphon_caught = []

    for g in genes:
        blk = blocked_by_gene[g]
        truth = single_essential[g]
        # Pure qualitative reachability (CE46)
        q_ok, _ = qual_reach_all_bio(blk)
        pred_q = not q_ok
        if pred_q and truth: tp_q += 1
        elif pred_q and not truth: fp_q += 1
        elif not pred_q and truth:
            fn_q += 1
            qual_missed.append(g)

        # Sole-producer enabling cut on ANY biomass reactant or internal metabolite
        pred_p = any(
            (len(producers_of[mi]) > 0 and producers_of[mi].issubset(blk))
            for mi in range(n_met)
        )
        if pred_p and truth:
            tp_p += 1
            siphon_caught.append(g)
        elif pred_p and not truth: fp_p += 1
        elif not pred_p and truth: fn_p += 1

        deg_scores.append((float(len(gene_to_rxns[g])), truth))
        mdeg = max((float(met_deg[met_idx[m]]) for j in gene_to_rxns[g] for m in rxns[j]["metabolites"]), default=0.0)
        metdeg_scores.append((mdeg, truth))

    # Benchmark 1B: Pairwise synthetic lethality across ALL non-essential gene pairs
    # First cache reaction-pair FBA for unique blocked reaction sets to run fast!
    fba_cache: Dict[Tuple[int, ...], float] = {tuple(): wt_growth}
    true_sl_pairs: List[Tuple[str, str]] = []
    total_pairs = 0
    # Predictors:
    # (i) GPR shared-reaction 2-cut: knocking out {g1, g2} jointly disables a reaction that neither disables alone
    # (ii) Shared-metabolite sole-producer 2-cut: {g1, g2} jointly eliminates all producers of some metabolite
    # (iii) Degree-sum and degree-product substance baselines (at matched k)
    sl_gpr_tp = sl_gpr_fp = sl_gpr_fn = 0
    sl_met_tp = sl_met_fp = sl_met_fn = 0
    sl_qual_tp = sl_qual_fp = sl_qual_fn = 0
    degsum_scores = []
    degprod_scores = []

    for g1, g2 in itertools.combinations(non_ess_genes, 2):
        total_pairs += 1
        # Only need to re-evaluate reactions mentioning g1 or g2
        cand_rxns = gene_to_rxns[g1] | gene_to_rxns[g2]
        active = all_genes - {g1, g2}
        blk = {j for j in cand_rxns if rxn_gprs[j] and not eval_gpr(rxn_gprs[j], active)}
        key = tuple(sorted(blk))
        if key not in fba_cache:
            fba_cache[key] = solve_fba(blk)
        gr = fba_cache[key]
        is_sl = gr < thresh
        if is_sl:
            true_sl_pairs.append((g1, g2))

        b1, b2 = blocked_by_gene[g1], blocked_by_gene[g2]
        pred_gpr = len(blk - (b1 | b2)) > 0
        pred_met = any(
            (len(producers_of[mi]) > 0 and producers_of[mi].issubset(blk)
             and not producers_of[mi].issubset(b1) and not producers_of[mi].issubset(b2))
            for mi in range(n_met)
        )
        # Only evaluate qualitative reachability if either predictor fires or pair is SL? No, fast enough if cached!
        if pred_gpr and is_sl: sl_gpr_tp += 1
        elif pred_gpr and not is_sl: sl_gpr_fp += 1
        elif not pred_gpr and is_sl: sl_gpr_fn += 1

        if pred_met and is_sl: sl_met_tp += 1
        elif pred_met and not is_sl: sl_met_fp += 1
        elif not pred_met and is_sl: sl_met_fn += 1

        d1, d2 = len(gene_to_rxns[g1]), len(gene_to_rxns[g2])
        degsum_scores.append((float(d1 + d2), is_sl))
        degprod_scores.append((float(d1 * d2), is_sl))

    # Run exact qualitative reachability 2-cut on true SL + predicted metab/GPR candidates
    # Actually run across ALL pairs? Wait: 7,381 pairs is small with cached blocked sets!
    qual_cache: Dict[Tuple[int, ...], bool] = {tuple(): wt_boot_ok}
    for g1, g2 in itertools.combinations(non_ess_genes, 2):
        cand_rxns = gene_to_rxns[g1] | gene_to_rxns[g2]
        active = all_genes - {g1, g2}
        blk = {j for j in cand_rxns if rxn_gprs[j] and not eval_gpr(rxn_gprs[j], active)}
        key = tuple(sorted(blk))
        if key not in qual_cache:
            qual_cache[key] = qual_reach_all_bio(blk)[0]
        pred_q = not qual_cache[key]
        is_sl = fba_cache[key] < thresh
        if pred_q and is_sl: sl_qual_tp += 1
        elif pred_q and not is_sl: sl_qual_fp += 1
        elif not pred_q and is_sl: sl_qual_fn += 1

    n_sl = len(true_sl_pairs)
    k_gpr = sl_gpr_tp + sl_gpr_fp
    k_met = sl_met_tp + sl_met_fp
    k_union_gpr_met = sl_gpr_tp + sl_met_tp  # reference only

    # Also compute exact union predictor (GPR 2-cut OR shared-metabolite 2-cut)
    u_tp = u_fp = u_fn = 0
    for g1, g2 in itertools.combinations(non_ess_genes, 2):
        cand_rxns = gene_to_rxns[g1] | gene_to_rxns[g2]
        active = all_genes - {g1, g2}
        blk = {j for j in cand_rxns if rxn_gprs[j] and not eval_gpr(rxn_gprs[j], active)}
        key = tuple(sorted(blk))
        is_sl = fba_cache[key] < thresh
        b1, b2 = blocked_by_gene[g1], blocked_by_gene[g2]
        p_gpr = len(blk - (b1 | b2)) > 0
        p_met = any(
            (len(producers_of[mi]) > 0 and producers_of[mi].issubset(blk)
             and not producers_of[mi].issubset(b1) and not producers_of[mi].issubset(b2))
            for mi in range(n_met)
        )
        pu = p_gpr or p_met
        if pu and is_sl: u_tp += 1
        elif pu and not is_sl: u_fp += 1
        elif not pu and is_sl: u_fn += 1

    # Check how many true SL pairs are pure stoichiometry (neither GPR nor sole-producer nor qualitative 2-cut)
    unexplained_sl = []
    for g1, g2 in true_sl_pairs:
        cand_rxns = gene_to_rxns[g1] | gene_to_rxns[g2]
        active = all_genes - {g1, g2}
        blk = {j for j in cand_rxns if rxn_gprs[j] and not eval_gpr(rxn_gprs[j], active)}
        b1, b2 = blocked_by_gene[g1], blocked_by_gene[g2]
        p_gpr = len(blk - (b1 | b2)) > 0
        p_met = any(
            (len(producers_of[mi]) > 0 and producers_of[mi].issubset(blk)
             and not producers_of[mi].issubset(b1) and not producers_of[mi].issubset(b2))
            for mi in range(n_met)
        )
        if not p_gpr and not p_met:
            unexplained_sl.append((g1, g2))

    return {
        "model": "BiGG e_coli_core (Orth et al. 2010)",
        "url": "https://bigg.ucsd.edu/static/models/e_coli_core.json",
        "sha256": sha256_file(model_path),
        "n_metabolites": n_met,
        "n_reactions": n_rxn,
        "n_genes": len(genes),
        "wt_biomass_flux": round(wt_growth, 6),
        "bootstrap_ladder_a2_rpcs": {
            "food_only_caf_test": f"{wt_food_reached}/{len(bio_reactants)}",
            "food_plus_cofactors": f"{wt_cof_reached}/{len(bio_reactants)}",
            "food_plus_cofactors_plus_pep_c_raf_test": f"{wt_boot_reached}/{len(bio_reactants)}",
        },
        "wt_qual_biomass_reactants_reached": f"{wt_boot_reached}/{len(bio_reactants)}",
        "benchmark_1a_single_gene_essentiality": {
            "n_essential_fba": n_ess,
            "essential_genes": ess_genes,
            "grf_qualitative_reachability_ce46": prf1(tp_q, fp_q, fn_q, len(genes), n_ess),
            "grf_sole_producer_cut_ce47_proxy": prf1(tp_p, fp_p, fn_p, len(genes), n_ess),
            "substance_gene_degree_at_k": precision_at_k(deg_scores, n_ess),
            "substance_max_metabolite_degree_at_k": precision_at_k(metdeg_scores, n_ess),
            "qualitative_missed_essential_genes": qual_missed,
        },
        "benchmark_1b_pairwise_synthetic_lethality": {
            "n_non_essential_genes": len(non_ess_genes),
            "n_pairs_tested": total_pairs,
            "n_unique_blocked_rxn_sets": len(fba_cache),
            "n_true_synthetic_lethal_pairs": n_sl,
            "grf_gpr_2cut": prf1(sl_gpr_tp, sl_gpr_fp, sl_gpr_fn, total_pairs, n_sl),
            "grf_sole_producer_2cut": prf1(sl_met_tp, sl_met_fp, sl_met_fn, total_pairs, n_sl),
            "grf_union_gpr_or_producer_2cut": prf1(u_tp, u_fp, u_fn, total_pairs, n_sl),
            "grf_qualitative_reachability_2cut": prf1(sl_qual_tp, sl_qual_fp, sl_qual_fn, total_pairs, n_sl),
            "substance_degree_sum_at_n_sl": precision_at_k(degsum_scores, n_sl),
            "substance_degree_prod_at_n_sl": precision_at_k(degprod_scores, n_sl),
            "substance_degree_prod_at_k_union": precision_at_k(degprod_scores, u_tp + u_fp),
            "n_sl_unexplained_by_local_2cut_flux_conservation": len(unexplained_sl),
            "sample_true_sl_pairs": true_sl_pairs[:15],
            "sample_flux_conservation_sl_pairs": unexplained_sl[:10],
        },
    }


# ---------------------------------------------------------------------------
# Dataset 2: Web of Life plant-pollinator mutualistic networks
# ---------------------------------------------------------------------------

def run_ecol_web(path: Path, name: str, url: str) -> Dict[str, object]:
    rows = json.loads(path.read_text())
    plants: Dict[str, Set[str]] = defaultdict(set)
    pols: Dict[str, Set[str]] = defaultdict(set)
    weights: Dict[Tuple[str, str], float] = {}
    for r in rows:
        p = r["species1"]
        a = r["species2"]
        w = float(r["connection_strength"])
        if w > 0:
            plants[p].add(a)
            pols[a].add(p)
            weights[(p, a)] = w

    # Run on pollinator removal triggering plant secondary extinctions (and vice versa)
    pol_list = sorted(pols.keys())
    plant_list = sorted(plants.keys())

    def secondary_extinctions_on_pol_removal(removed: Set[str]) -> List[str]:
        return [pl for pl, nbrs in plants.items() if len(nbrs - removed) == 0]

    # Benchmark 2A: Single-pollinator keystone (triggers >= 1 plant extinction)
    single_ext = {a: secondary_extinctions_on_pol_removal({a}) for a in pol_list}
    keystone = [a for a in pol_list if len(single_ext[a]) > 0]
    non_keystone = [a for a in pol_list if len(single_ext[a]) == 0]

    deg_scores_2a = [(float(len(pols[a])), len(single_ext[a]) > 0) for a in pol_list]
    wt_scores_2a = [(sum(weights[(pl, a)] for pl in pols[a]), len(single_ext[a]) > 0) for a in pol_list]

    # GRF 1-cut enabling condition: pollinator has at least one specialist plant (deg == 1)
    tp_1 = fp_1 = fn_1 = 0
    for a in pol_list:
        pred = any(len(plants[pl]) == 1 for pl in pols[a])
        truth = len(single_ext[a]) > 0
        if pred and truth: tp_1 += 1
        elif pred and not truth: fp_1 += 1
        elif not pred and truth: fn_1 += 1

    # Benchmark 2B: Pairwise synthetic extinction (2 non-keystone pollinators whose joint removal
    # causes >= 1 plant to lose ALL pollinators — exact 2-element minimal enabling cut, CE46)
    total_pairs = 0
    true_syn = []
    tp_2 = fp_2 = fn_2 = 0
    degsum_2b = []
    degprod_2b = []
    wtsum_2b = []

    for a1, a2 in itertools.combinations(non_keystone, 2):
        total_pairs += 1
        ext = secondary_extinctions_on_pol_removal({a1, a2})
        truth = len(ext) > 0
        if truth:
            true_syn.append((a1, a2, len(ext)))
        # GRF minimal 2-cut: some plant has neighborhood EXACTLY {a1, a2}
        shared_plants = pols[a1] & pols[a2]
        pred = any(len(plants[pl]) == 2 for pl in shared_plants)
        if pred and truth: tp_2 += 1
        elif pred and not truth: fp_2 += 1
        elif not pred and truth: fn_2 += 1

        d1, d2 = len(pols[a1]), len(pols[a2])
        w1 = sum(weights[(pl, a1)] for pl in pols[a1])
        w2 = sum(weights[(pl, a2)] for pl in pols[a2])
        degsum_2b.append((float(d1 + d2), truth))
        degprod_2b.append((float(d1 * d2), truth))
        wtsum_2b.append((w1 + w2, truth))

    n_syn = len(true_syn)
    return {
        "network_name": name,
        "url": url,
        "sha256": sha256_file(path),
        "n_plants": len(plant_list),
        "n_pollinators": len(pol_list),
        "n_links": len(weights),
        "benchmark_2a_single_keystone": {
            "n_keystone_pollinators": len(keystone),
            "grf_minimal_1cut_exact": prf1(tp_1, fp_1, fn_1, len(pol_list), len(keystone)),
            "substance_degree_at_k": precision_at_k(deg_scores_2a, len(keystone)),
            "substance_weight_sum_at_k": precision_at_k(wt_scores_2a, len(keystone)),
        },
        "benchmark_2b_pairwise_synthetic_extinction": {
            "n_non_keystone_pollinators": len(non_keystone),
            "n_pairs_tested": total_pairs,
            "n_true_synthetic_extinction_pairs": n_syn,
            "grf_minimal_2cut_exact": prf1(tp_2, fp_2, fn_2, total_pairs, n_syn),
            "substance_degree_sum_at_n_syn": precision_at_k(degsum_2b, n_syn),
            "substance_degree_prod_at_n_syn": precision_at_k(degprod_2b, n_syn),
            "substance_weight_sum_at_n_syn": precision_at_k(wtsum_2b, n_syn),
            "sample_synthetic_pairs": [{"a": a, "b": b, "n_plants_extinct": c} for a, b, c in true_syn[:10]],
        },
    }


def main() -> None:
    base = Path("/home/got2bjoe/grf_empirical")
    results = {
        "description": "GRF First Real-World Empirical Tests Across Two Independently Established Natural Systems",
        "ecoli_core": run_ecoli(base / "e_coli_core.json"),
        "ecological_M_PL_001": run_ecol_web(
            base / "wol_m_pl_001.json",
            "M_PL_001",
            "https://www.web-of-life.es/get_networks.php?network_name=M_PL_001",
        ),
        "ecological_M_PL_044": run_ecol_web(
            base / "mpl044.json",
            "M_PL_044",
            "https://www.web-of-life.es/get_networks.php?network_name=M_PL_044",
        ),
    }
    out = base / "grf_empirical_results.json"
    out.write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
