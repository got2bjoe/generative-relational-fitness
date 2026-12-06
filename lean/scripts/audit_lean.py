#!/usr/bin/env python3
"""
Lean 4 Formalization Audit Script (Pure Stdlib)

Copyright (c) 2026 Joseph Michael Garrity
Licensed under the MIT License (see lean/LICENSE).

Inspired by Google DeepMind Formal Papers (`lake exe axioms`, zero-sorry CI),
PaperFormalizer (explicit assumption tracking), and OptPaper (automated theorem
status & forbidden-token auditing):

  1. Strips Lean line comments (`-- ...`) and nested block comments (`/- ... -/`)
     from every `.lean` file in `lean/` (excluding `.lake/`) and fails non-zero
     if `sorry`, `admit`, `axiom`, `opaque`, or `constant` appears outside string literals.
  2. Runs `lake build` (with `warningAsError = true` in `lakefile.toml`).
  3. Runs `lake env lean GRF/AxiomAudit.lean` and parses every `#print axioms` line.
  4. Rejects any non-standard axiom (including `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  5. Classifies every theorem's minimal logical footprint:
       - `pure_constructive_0_axioms`: []
       - `intuitionistic_quotient_no_choice`: subset of {propext, Quot.sound}
       - `classical_choice`: uses Classical.choice
  6. Exports `lean/axiom_audit.json`.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path
from typing import Dict, List, Set


LEAN_ROOT = Path(__file__).resolve().parent.parent
AUDIT_OUT = LEAN_ROOT / "axiom_audit.json"
STANDARD_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_PATTERN = re.compile(r"\b(sorry|admit|axiom|opaque|constant)\b")


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def scan_forbidden_tokens() -> List[Dict[str, object]]:
    """Scan all `.lean` source files under `lean/` (excluding `.lake/`) for forbidden tokens."""
    lean_files = sorted(
        p for p in LEAN_ROOT.rglob("*.lean") if ".lake" not in p.parts
    )
    assert lean_files, "No .lean files found under lean/"
    violations: List[Dict[str, object]] = []
    checked_files: List[str] = []
    for path in lean_files:
        rel = str(path.relative_to(LEAN_ROOT))
        checked_files.append(rel)
        stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            for m in FORBIDDEN_PATTERN.finditer(line):
                violations.append(
                    {"file": rel, "line": lineno, "token": m.group(1), "context": line.strip()}
                )
    if violations:
        raise RuntimeError(f"Forbidden Lean tokens detected: {violations}")
    return [{"files_checked": len(checked_files), "files": checked_files}]


def classify_axioms(axioms: List[str]) -> str:
    ax_set = set(axioms)
    unknown = ax_set - STANDARD_AXIOMS
    if unknown:
        raise RuntimeError(f"Non-standard or forbidden axioms detected: {sorted(unknown)}")
    if not ax_set:
        return "pure_constructive_0_axioms"
    if "Classical.choice" not in ax_set:
        return "intuitionistic_quotient_no_choice"
    return "classical_choice"


def run_cmd(cmd: List[str]) -> str:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    proc = subprocess.run(
        cmd,
        cwd=LEAN_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command {' '.join(cmd)} failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout + "\n" + proc.stderr


def parse_axiom_output(output: str) -> List[Dict[str, object]]:
    records: List[Dict[str, object]] = []
    re_no_ax = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
    re_with_ax = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$")

    for raw in output.splitlines():
        line = raw.strip()
        m0 = re_no_ax.match(line)
        if m0:
            name = m0.group(1)
            records.append(
                {
                    "theorem": name,
                    "axioms": [],
                    "category": classify_axioms([]),
                }
            )
            continue
        m1 = re_with_ax.match(line)
        if m1:
            name = m1.group(1)
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            records.append(
                {
                    "theorem": name,
                    "axioms": axs,
                    "category": classify_axioms(axs),
                }
            )
    if not records:
        raise RuntimeError(f"No `#print axioms` lines parsed from AxiomAudit output:\n{output}")
    return records


def main() -> None:
    scan_meta = scan_forbidden_tokens()[0]
    run_cmd(["lake", "build"])
    audit_output = run_cmd(["lake", "env", "lean", "GRF/AxiomAudit.lean"])
    theorems = parse_axiom_output(audit_output)

    counts: Dict[str, int] = {
        "pure_constructive_0_axioms": 0,
        "intuitionistic_quotient_no_choice": 0,
        "classical_choice": 0,
    }
    for rec in theorems:
        cat = str(rec["category"])
        counts[cat] += 1

    payload = {
        "lean_toolchain": (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "forbidden_tokens_checked": ["sorry", "admit", "axiom", "opaque", "constant"],
        "forbidden_token_violations": 0,
        "files_checked": scan_meta["files_checked"],
        "files": scan_meta["files"],
        "theorem_count": len(theorems),
        "category_counts": counts,
        "theorems": theorems,
    }
    AUDIT_OUT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Lean 4 audit PASSED -> {AUDIT_OUT.name}")
    print(
        f"  {scan_meta['files_checked']} files clean (0 sorry/admit/axiom/opaque/constant); "
        f"{len(theorems)} theorems audited: {counts}"
    )


if __name__ == "__main__":
    main()
