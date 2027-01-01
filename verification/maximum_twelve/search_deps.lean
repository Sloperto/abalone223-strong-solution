import Lean
import Abalone.MaximumTwelve
import Abalone.SearchSolution
import Abalone.StructuralDistanceMap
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

/-- The `Abalone` modules that define the reached constants. -/
def modulesOf (env : Environment) (names : NameSet) : List String :=
  let found := names.foldl (init := NameSet.empty) fun acc n =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let name := env.header.moduleNames[idx.toNat]!
      if (`Abalone).isPrefixOf name then acc.insert name else acc
    | none => acc
  (found.toList.map toString).mergeSort

/-- Constants that must not be reached. -/
def named : List Name :=
  [`Abalone.StrongSolution.strong_solution, `Abalone.StructuralWin.W, `Abalone.StructuralWin.L,
   `Abalone.StructuralDistanceMap.claims, `Abalone.LevelCheck.wlev, `Abalone.LevelCheck.llev]

run_cmd do
  let env ← getEnv
  for n in named do
    unless env.contains n do logInfo m!"MISSING {n}"
  for t in [`Abalone.MaximumTwelve.all_wins_within_twelve, `Abalone.MaximumTwelve.root_exact,
            `Abalone.MaximumTwelve.twelve_needed, `Abalone.MaximumTwelve.maximum_twelve,
            -- the solution read off the search
            `Abalone.SearchSolution.win_eleven, `Abalone.SearchSolution.classify,
            `Abalone.SearchSolution.classify_exclusive,
            `Abalone.SearchSolution.no_eleven, `Abalone.SearchSolution.maximum_twelve_search,
            `Abalone.SearchSolution.exactly_twelve, `Abalone.SearchSolution.exactly_twelve_any,
            -- the comparison with the strong solution must reach it
            `Abalone.SearchSolution.W_iff, `Abalone.SearchSolution.L_iff,
            -- controls: the machine-found claims of the DB-G map, and the generated DL-row proof
            `Abalone.StructuralDistanceMap.upper_W, `Abalone.DistanceLowerMap.h01_no_eleven] do
    let used := reachable env t
    let hit := named.filter used.contains
    let hitText := if hit.isEmpty then "NONE" else ",".intercalate (hit.map toString)
    logInfo m!"NAMED {t} | {hitText}"
    logInfo m!"MODULES {t} | {",".intercalate (modulesOf env used)}"
