import Lean
import Abalone.EBDefense
import Abalone.StructuralEDirect
open Lean

/-- Every constant reachable from `start` through types and values. -/
partial def reachable (env : Environment) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty
  let mut todo := [start]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      let mut deps := info.type.getUsedConstants.toList
      if let some v := info.value? (allowOpaque := true) then
        deps := deps ++ v.getUsedConstants.toList
      if let .inductInfo v := info then
        deps := deps ++ v.ctors
      todo := deps ++ todo
  return seen

def modulesOf (env : Environment) (names : NameSet) : List String :=
  let found := names.foldl (init := NameSet.empty) fun acc n =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let name := env.header.moduleNames[idx.toNat]!
      if (`Abalone).isPrefixOf name then acc.insert name else acc
    | none => acc
  (found.toList.map toString).mergeSort

def theoremsOf (env : Environment) (module : Name) : List Name :=
  env.constants.fold (init := []) fun acc n info =>
    match env.getModuleIdxFor? n, info with
    | some idx, .thmInfo _ => if env.header.moduleNames[idx.toNat]! == module then n :: acc else acc
    | _, _ => acc

/-- Names the unit must not reach (the last field of each report lists the constants of `RSource` it
reaches, which the checker compares with an allowed list): R's starts and R's non-loss, the strong solution, the level tables,
the old E and B proofs. -/
def forbiddenNames : List Name :=
  [`Abalone.RSource.admitted, `Abalone.RSource.Source, `Abalone.RSource.protectedSource,
   `Abalone.RColorNonloss.protected_nonloss, `Abalone.RWhole.nonloss, `Abalone.RStartOuter.nonloss,
   `Abalone.RStartCentral.nonloss, `Abalone.RFoundation.nonloss,
   `Abalone.StrongSolution.strong_solution, `Abalone.StructuralWin.W, `Abalone.StructuralWin.L,
   `Abalone.LevelCheck.wlev, `Abalone.LevelCheck.llev,
   `Abalone.StructuralEDirect.kE, `Abalone.StructuralEDirect.e_exit, `Abalone.StructuralDNB.drawsB,
   `Abalone.StructuralDNB.dn_b, `Abalone.StructuralDNB.candidatesB]

run_cmd do
  let env ← getEnv
  -- The controls: the old E and B proofs must be flagged.
  for t in theoremsOf env `Abalone.EBDefense ++ [`Abalone.StructuralDNB.dn_b, `Abalone.StructuralEDirect.e_exit] do
    let used := reachable env t
    let axioms ← collectAxioms t
    let rsource := used.toList.filter fun n =>
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]! == `Abalone.RSource
      | none => false
    logInfo m!"REPORT {t} | {forbiddenNames.filter used.contains} | {modulesOf env used} | {axioms.toList} | {(rsource.map toString).mergeSort}"
