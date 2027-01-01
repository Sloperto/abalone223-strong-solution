import Lean
import Abalone.StructuralArgument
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

/-- `word`, the claim scan and the one-step check are named too: they sit in modules allowed for definitions. -/
def scanNames : List Name :=
  [`Abalone.StructuralChapter.word, `Abalone.StructuralChapter.scan_ok,
   `Abalone.StructuralChapter.claims_ok, `Abalone.StructuralChapter.step_all,
   `Abalone.StructuralChapter.q_ab, `Abalone.StructuralChapter.claim_at,
   `Abalone.StrongSolution.allBoards, `Abalone.StrongSolution.allBoards_cover]

run_cmd do
  let env ← getEnv
  for t in [`Abalone.StructuralArgument.slow_c1, `Abalone.StructuralArgument.q8,
      `Abalone.StructuralArgument.w9, `Abalone.StructuralArgument.q_a, `Abalone.StructuralArgument.q_b,
      `Abalone.StructuralArgument.rows_are_moves,
      `Abalone.StructuralArgument.qstar_pre, `Abalone.StructuralArgument.n_deep_pre,
      `Abalone.StructuralArgument.n_xstar_pre, `Abalone.StructuralArgument.e_long_pre,
      `Abalone.StructuralArgument.q_le_ten, `Abalone.StructuralArgument.entry_le_eleven,
      `Abalone.StructuralArgument.shallow_ok, `Abalone.StructuralArgument.bypass_ok,
      `Abalone.StructuralArgument.six_concessions, `Abalone.StructuralArgument.np_evidence,
      `Abalone.StructuralArgument.base_won, `Abalone.StructuralArgument.q_won,
      `Abalone.StructuralArgument.entry_won, `Abalone.StructuralArgument.q8_won,
      `Abalone.StructuralArgument.w9_won, `Abalone.StructuralArgument.qp1_within,
      `Abalone.StructuralArgument.np_won,
      `Abalone.StructuralArgument.sq_ok, `Abalone.StructuralArgument.deep_rows_real,
      `Abalone.StructuralArgument.deep_rest, `Abalone.StructuralArgument.deep_copies,
      `Abalone.StructuralArgument.deep_win_moves, `Abalone.StructuralArgument.x_star_entries,
      `Abalone.StructuralArgument.long_copies,
      `Abalone.StructuralArgument.deep_loss_within, `Abalone.StructuralArgument.deep_win_within,
      `Abalone.StructuralArgument.x_star_within, `Abalone.StructuralArgument.long_loss_within,
      -- The control: the scanning proof must be flagged by this same report.
      `Abalone.StructuralChapter.slow_c1] do
    let used := reachable env t
    let hits := scanNames.filter used.contains
    logInfo m!"REPORT {t} | {hits} | {modulesOf env used}"
