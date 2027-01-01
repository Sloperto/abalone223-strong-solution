import Lean
import Abalone.StrongHuman
import Abalone.StrongSolution
import Abalone.StructuralSDefense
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
reaches, which the checker compares with an allowed list): R's starts and R's non-loss, the old strong
solution and its counts, the level tables, the old structural decisions and the old S proof. -/
def forbiddenNames : List Name :=
  [`Abalone.RSource.admitted, `Abalone.RSource.Source, `Abalone.RSource.protectedSource,
   `Abalone.RColorNonloss.protected_nonloss, `Abalone.RWhole.nonloss, `Abalone.RStartOuter.nonloss,
   `Abalone.RStartCentral.nonloss, `Abalone.RFoundation.nonloss,
   `Abalone.StrongSolution.strong_solution, `Abalone.StrongSolution.counts,
   `Abalone.LevelCheck.wlev, `Abalone.LevelCheck.llev, `Abalone.StructuralWin.W, `Abalone.StructuralWin.L,
   `Abalone.StructuralClasses.sWin, `Abalone.StructuralClasses.sLoss,
   `Abalone.StructuralSDefense.draw_prose, `Abalone.StructuralSDefense.current_nonloss,
   `Abalone.StructuralEDirect.kE, `Abalone.StructuralDNB.dn_b]

run_cmd do
  let env ← getEnv
  -- The controls: the old strong solution and the old S proof must be flagged.
  for t in theoremsOf env `Abalone.SDefense ++ theoremsOf env `Abalone.StrongHuman ++
      [`Abalone.StrongSolution.strong_solution, `Abalone.StructuralSDefense.draw_prose] do
    let used := reachable env t
    let axioms ← collectAxioms t
    let rsource := used.toList.filter fun n =>
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]! == `Abalone.RSource
      | none => false
    logInfo m!"REPORT {t} | {forbiddenNames.filter used.contains} | {modulesOf env used} | {axioms.toList} | {(rsource.map toString).mergeSort}"
