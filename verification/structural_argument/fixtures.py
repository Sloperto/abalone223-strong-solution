"""Concrete fixtures for the DB-G chapter's arguments.

Each entry is (expected exit code, complete Lean source, diagnostic substring).
Negative entries are genuinely false claims: a `decide` rejection must be the
verdict "proved that the proposition ... is false".
"""

PREFIX = """import Abalone.StructuralArgument
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralArgument
set_option maxRecDepth 100000
"""

REVERSE = """
def reversedOrigins (r : CellSet) : List CellSet :=
  (catalogue.filter fun m => fits m r && RMemory.oneCenter (origin m r)).map fun m => origin m r
"""

PROSE_LIST = """
def proseList : List CellSet :=
  [set [a, d, f], set [c, e, g], set [d, f, h], set [e, g, j], set [d, e, g], set [d, f, g],
   set [b, d, f], set [b, e, g], set [d, f, i], set [e, g, i],
   set [b, f, g], set [b, d, e], set [f, g, i], set [d, e, i],
   set [a, f, g], set [c, d, e], set [f, g, h], set [d, e, j]]
def missed : List CellSet :=
  ((reversedOrigins (set [d, e, f]) ++ reversedOrigins (set [e, f, g])).filter
    fun o => !proseList.contains o)
"""

POSITIVES = {
    'same_statements_as_the_scanning_proofs': (0, PREFIX + """
example : @StructuralArgument.slow_c1 = @StructuralChapter.slow_c1 := rfl
example : @StructuralArgument.q8 = @StructuralChapter.q8 := rfl
example : @StructuralArgument.w9 = @StructuralChapter.w9 := rfl
example : @StructuralArgument.qstar_pre = @StructuralChapter.qstar_pre := rfl
example : @StructuralArgument.n_deep_pre = @StructuralChapter.n_deep_pre := rfl
example : @StructuralArgument.n_xstar_pre = @StructuralChapter.n_xstar_pre := rfl
example : @StructuralArgument.e_long_pre = @StructuralChapter.e_long_pre := rfl
example : @StructuralArgument.base_won = @StructuralChapter.base_won := rfl
example : @StructuralArgument.q_won = @StructuralChapter.q_won := rfl
example : @StructuralArgument.entry_won = @StructuralChapter.entry_won := rfl
example : @StructuralArgument.w9_won = @StructuralChapter.w9_won := rfl
example : @StructuralArgument.q_le_ten = @StructuralChapter.q_le_ten := rfl
example : @StructuralArgument.entry_le_eleven = @StructuralChapter.entry_le_eleven := rfl
example : @StructuralArgument.six_concessions = @StructuralChapter.six_concessions := rfl
example : @StructuralArgument.qp1_within = @StructuralChapter.qp1_within := rfl
example : @StructuralArgument.deep_loss_within = @StructuralChapter.deep_loss_within := rfl
example : @StructuralArgument.deep_win_within = @StructuralChapter.deep_win_within := rfl
example : @StructuralArgument.x_star_within = @StructuralChapter.x_star_within := rfl
example : @StructuralArgument.long_loss_within = @StructuralChapter.long_loss_within := rfl
""", None),
    'the_sideways_pair_is_a_real_move': (0, PREFIX + """
def abf : Board := board [a, b, f] [c, h, j] .first
example : (if h : Rules.liveBoard abf = true then
    (Rules.successors (StrongSolution.posOf abf h)).any fun t =>
      RMemory.other t.val == set [d, e, f]
  else false) = true := by decide +kernel
example : fits (mv [a, b] sw) (set [d, e, f]) = true := by decide +kernel
example : origin (mv [a, b] sw) (set [d, e, f]) = set [a, b, f] := by decide +kernel
""", None),
    'exactly_four_shapes_are_missed': (0, PREFIX + REVERSE + PROSE_LIST + """
def four : List CellSet := [set [a, b, f], set [f, h, i], set [b, c, e], set [e, i, j]]
example : missed.all four.contains = true := by decide +kernel
example : four.all missed.contains = true := by decide +kernel
""", None),
    'every_row_is_needed': (0, PREFIX + """
example : (qpRows.all fun r => !preCheck (qpRows.erase r) qStar RMemory.oneCenter) = true := by decide +kernel
example : (nxRows.all fun r => !preCheck (nxRows.erase r) xStar noCenterSet) = true := by decide +kernel
example : (npRows.all fun r => !((deepWinsB ++ [deepWinS]).all fun x =>
    preCheck (npRows.erase r) x noCenterSet)) = true := by decide +kernel
example : (ebRows.all fun r => !(longLosses.all fun x =>
    preCheck (ebRows.erase r) x noCenterSet)) = true := by decide +kernel
""", None),
    'the_chapter_rows_are_the_reversal': (0, PREFIX + REVERSE + """
example : (reversedOrigins (RMemory.other qStar)).contains (set [b, f, g]) = true := by decide +kernel
example : (reversedOrigins (RMemory.other qStar)).contains (set [d, f, g]) = true := by decide +kernel
example : preCheck qpRows qStar RMemory.oneCenter = true := qp_check
""", None),
}

NEGATIVES = {
    'the_prose_list_is_complete': (1, PREFIX + REVERSE + PROSE_LIST + """
example : missed.isEmpty = true := by decide +kernel
""", 'proved that the proposition'),
    'bce_is_not_needed': (1, PREFIX + """
example : (XFoundation.triples.all fun after =>
    !(after.has b && after.has c && noCenter after && disjointSets (set [a, f, g]) after) ||
      catalogue.all fun m =>
        let D := origin m after
        !fits m after || !D.has e || !disjointSets (set [a, f, g]) D ||
          [set [c, d, e], set [c, e, h], set [c, e, i], set [c, e, j]].contains D) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'qp_row_removed': (1, PREFIX + """
example : preCheck [(board [b, f, g] [c, e, j] .first, qStar)] qStar RMemory.oneCenter = true := by
  decide +kernel
""", 'proved that the proposition'),
    'np_row_removed': (1, PREFIX + """
example : ((deepWinsB ++ [deepWinS]).all fun x => preCheck npRows.tail x noCenterSet) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'nx_row_removed': (1, PREFIX + """
example : preCheck nxRows.tail xStar noCenterSet = true := by decide +kernel
""", 'proved that the proposition'),
    'eb_row_removed': (1, PREFIX + """
example : (longLosses.all fun x => preCheck ebRows.tail x noCenterSet) = true := by decide +kernel
""", 'proved that the proposition'),
    'qstar_claimed_fast': (1, PREFIX + """
example : (if h : Rules.liveBoard qStar = true then qLe 8 (StrongSolution.posOf qStar h) else false) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'xstar_claimed_fast': (1, PREFIX + """
example : (if h : Rules.liveBoard xStar = true then entryLe 9 (StrongSolution.posOf xStar h) else false) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'bef_claimed_exposed': (1, PREFIX + """
example : (unguarded (set [b, e, f])).isEmpty = false := by decide +kernel
""", 'proved that the proposition'),
    'corner_claimed_never_exposed': (1, PREFIX + """
example : (unguarded (set [a, e, f])).isEmpty = true := by decide +kernel
""", 'proved that the proposition'),
    'sd_row_removed': (1, PREFIX + """
example : (deepLosses.all fun x => onLive (fun y => (Rules.successors y).all fun t =>
    conceded t != deepRows.tail.any fun r => r.1 == x && r.2.1 == t.val) x) = true := by decide +kernel
""", 'proved that the proposition'),
    'sq0_claimed_within_five': (1, PREFIX + """
example : onLive (qLe 5) (board [a,f,h] [c,g,j] .second) = true := by decide +kernel
""", 'proved that the proposition'),
    'every_deep_move_claimed_conceding': (1, PREFIX + """
example : (deepLosses.all fun x => onLive (fun y => (Rules.successors y).all conceded) x) = true := by decide +kernel
""", 'proved that the proposition'),
    'long_loss_claimed_without_xstar': (1, PREFIX + """
example : (longLosses.all fun x => onLive (fun y => (Rules.successors y).all fun t =>
    conceded t || baseLe 9 t || entryLe 9 t) x) = true := by decide +kernel
""", 'proved that the proposition'),
    'shallow_claimed_within_five': (1, PREFIX + """
example : entryRowsFree 5 shallowRows = true := by decide +kernel
""", 'proved that the proposition'),
    'np_evidence_without_the_six': (1, PREFIX + """
example : (npBoards.all fun x => RMemory.immediate x) = true := by decide +kernel
""", 'proved that the proposition'),
    'only_de_pushes_stay_on_board': (1, PREFIX + """
example : (catalogue.all fun m =>
    !(decide (2 ≤ m.sel.length) && match m.entries with
      | [front] => (Rules.neighbor front m.dir).isSome
      | _ => false) || m.sel == [d, e]) = true := by decide +kernel
""", 'proved that the proposition'),
}

FIXTURES = {**POSITIVES, **NEGATIVES}
