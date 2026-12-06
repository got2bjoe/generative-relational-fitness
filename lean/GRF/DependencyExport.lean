/-
  GRF/DependencyExport.lean

  Kernel-level theorem & dependency graph exporter using Lean 4's metaprogramming API.
  Extracts exact declared GRF constants (`ConstantInfo.getUsedConstantsAsSet`,
  expanding through compiler-generated `isInternalDetail` helpers), declaration kinds,
  and exact kernel axioms (`Lean.collectAxioms`) as machine-readable `DEP_JSON:` lines.

  Copyright (c) 2026 Joseph Michael Garrity
  Licensed under the MIT License (see lean/LICENSE).
-/

import Lean
import GRF

namespace GRF.DependencyExport

open Lean

def isExportedGRFDecl (env : Environment) (n : Name) : Bool :=
  if n.getRoot != `GRF then false
  else if n.isInternalDetail then false
  else
    let s := n.toString
    if s.startsWith "GRF.DependencyExport" then false
    else if s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" ||
            s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" ||
            s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".brecOn" ||
            s.endsWith ".binductionOn" || s.endsWith ".sizeOf_spec" ||
            s.endsWith ".ctorIdx" || s.endsWith ".elim" then false
    else
      match env.find? n with
      | some (.thmInfo _)    => true
      | some (.defnInfo _)   => true
      | some (.inductInfo _) => true
      | some (.opaqueInfo _) => true
      | some (.axiomInfo _)  => true
      | _ => false

def declKindString (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "definition"
  | .inductInfo _ => "structure_or_inductive"
  | .ctorInfo _   => "constructor"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | _             => "other"

partial def collectDirectGRFDepsAux (env : Environment) (root : Name)
    (visited : NameSet) (acc : NameSet) (queue : List Name) : NameSet :=
  match queue with
  | [] => acc
  | cur :: rest =>
    if visited.contains cur then
      collectDirectGRFDepsAux env root visited acc rest
    else
      let visited' := visited.insert cur
      if cur != root && isExportedGRFDecl env cur then
        collectDirectGRFDepsAux env root visited' (acc.insert cur) rest
      else
        match env.find? cur with
        | none => collectDirectGRFDepsAux env root visited' acc rest
        | some ci =>
          let nexts := (ci.getUsedConstantsAsSet.toList : List Name).filter fun d =>
            d.getRoot == `GRF && !visited'.contains d
          collectDirectGRFDepsAux env root visited' acc (nexts ++ rest)

def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (fun a b => a < b)).toList

def collectDirectGRFDeps (env : Environment) (n : Name) : List String :=
  match env.find? n with
  | none => []
  | some ci =>
    let seeds := (ci.getUsedConstantsAsSet.toList : List Name).filter fun d =>
      d.getRoot == `GRF && d != n
    let deps := collectDirectGRFDepsAux env n (NameSet.empty.insert n) NameSet.empty seeds
    let strs := (deps.toList : List Name).map Name.toString
    sortStrings strs

def jsonEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

def formatJsonStringList (xs : List String) : String :=
  let quoted := xs.map fun s => "\"" ++ jsonEscape s ++ "\""
  "[" ++ String.intercalate ", " quoted ++ "]"

#eval show CoreM Unit from do
  let env ← getEnv
  let mut decls : List (String × Name × ConstantInfo) := []
  for (n, ci) in env.constants.toList do
    if isExportedGRFDecl env n then
      decls := (n.toString, n, ci) :: decls
  let sorted := decls.toArray.qsort (fun a b => a.1 < b.1)
  for (nameStr, n, ci) in sorted do
    let kind := declKindString ci
    let deps := collectDirectGRFDeps env n
    let axsArr ← collectAxioms n
    let axs := sortStrings (axsArr.toList.map Name.toString)
    let line :=
      "DEP_JSON: {\"name\": \"" ++ jsonEscape nameStr ++
      "\", \"decl_kind\": \"" ++ kind ++
      "\", \"direct_grf_deps\": " ++ formatJsonStringList deps ++
      ", \"axioms\": " ++ formatJsonStringList axs ++ "}"
    IO.println line

end GRF.DependencyExport
