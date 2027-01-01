import Lean
import Abalone.LowerHuman
import Abalone.LowerPrincipal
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

/-- Names the unit must not reach: R's starts, the strong solution, the level tables, the dodge rule
and the 4,200-board computations, the old lower-bound proofs. -/
def forbiddenNames : List Name :=
  [`Abalone.RSource.admitted, `Abalone.RSource.Source, `Abalone.RSource.protectedSource,
   `Abalone.StrongSolution.strong_solution, `Abalone.StructuralWin.W, `Abalone.StructuralWin.L,
   `Abalone.LevelCheck.wlev, `Abalone.LevelCheck.llev, `Abalone.RFoundation.nonloss, `Abalone.RWhole.nonloss,
   `Abalone.LowerDodge.dodge, `Abalone.LowerDodge.dodge_iff, `Abalone.LowerDodge.all_rows,
   `Abalone.CenterLowerLines.noExit_iff, `Abalone.DistanceLowerMap.NoWin, `Abalone.LowerPrincipal.replies,
   `Abalone.LowerPrincipal.h01_no_eleven]

run_cmd do
  let env ← getEnv
  -- The control: the old proof of the roots' bound must be flagged.
  for t in theoremsOf env `Abalone.LowerHuman ++ [`Abalone.LowerPrincipal.h01_no_eleven] do
    let used := reachable env t
    let axioms ← collectAxioms t
    logInfo m!"REPORT {t} | {forbiddenNames.filter used.contains} | {modulesOf env used} | {axioms.toList}"
