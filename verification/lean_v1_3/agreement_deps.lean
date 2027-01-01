import Lean
import Abalone.MaximumTwelve
import Abalone.SearchSolution
open Lean

/-! What the agreement of the search with the rules rests on (`Abalone.UpperSearch`).
`agreeB` must name the rules' successors, the rows must follow from `agree`, and the results must
rest on `agree` and not on the Boolean rows. -/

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

def watched : List Name :=
  [`Abalone.Rules.successors, `Abalone.UpperSearch.fsucc, `Abalone.UpperSearch.agree,
   `Abalone.UpperSearch.agreeB, `Abalone.UpperSearch.agree_rows]

run_cmd do
  let env ← getEnv
  for n in watched do
    unless env.contains n do logInfo m!"MISSING {n}"
  for t in [`Abalone.UpperSearch.agreeB, `Abalone.UpperSearch.agree_abc, `Abalone.UpperSearch.agree_hij,
            `Abalone.UpperSearch.agree_rows, `Abalone.UpperSearch.agree, `Abalone.UpperSearch.twelve,
            `Abalone.SearchSolution.classify, `Abalone.MaximumTwelve.maximum_twelve] do
    let used := reachable env t
    let hit := watched.filter fun n => n != t && used.contains n
    logInfo m!"AGREE {t} | {",".intercalate (hit.map toString)}"
