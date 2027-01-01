import Lean
import Abalone.MaximumTwelve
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

/-- The DL rows, the reply tables of appendix C and their proofs. -/
def tableNames : List Name :=
  [`Abalone.CenterLowerMap.subTables, `Abalone.CenterLowerMap.covered, `Abalone.CenterLowerMap.bef_covered,
   `Abalone.CenterLowerMap.efg_covered, `Abalone.DistanceLowerMap.subTables, `Abalone.DistanceLowerMap.covered,
   `Abalone.DistanceLowerMap.bef_covered, `Abalone.DistanceLowerMap.efg_covered, `Abalone.DistanceLowerMap.dlRows,
   `Abalone.DistanceLowerMap.rows_ok, `Abalone.DistanceLowerMap.NoWin.not_lost]

/-- A table of one of the two generated maps: a constant `t_...` of their namespaces. -/
def isTable (n : Name) : Bool :=
  ((`Abalone.CenterLowerMap).isPrefixOf n || (`Abalone.DistanceLowerMap).isPrefixOf n) &&
    (match n with
     | .str _ s => s.startsWith "t_"
     | _ => false)

run_cmd do
  let env ← getEnv
  for n in tableNames do
    unless env.contains n do logInfo m!"MISSING {n}"
  for t in [`Abalone.MaximumTwelve.root_exact, `Abalone.MaximumTwelve.twelve_needed,
            `Abalone.MaximumTwelve.maximum_twelve,
            -- control: the generated proof of the DL rows must be caught
            `Abalone.DistanceLowerMap.h01_no_eleven] do
    let used := reachable env t
    let hit := tableNames.filter used.contains ++ (used.toList.filter isTable)
    let hitText := if hit.isEmpty then "NONE" else ",".intercalate (hit.map toString)
    logInfo m!"DEPS {t} | {hitText}"
