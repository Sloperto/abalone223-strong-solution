import Abalone.CenterLowerLines
import Abalone.DistanceLowerMap
open AbstractGame Abalone Abalone.Cell10

/-! The floor of the distance lower map is the edge-line pattern (2026-11-11).

The 4-ply and 6-ply tables of `DistanceLowerMap` (V3 and V5) have the same rows as
the 3-ply and 5-ply tables of `CenterLowerMap` (`same_rows`); only their floor is
one ply deeper: Black has no immediate exit, and after each Black move Gray has a
move that does not lose (`DistanceLowerMap.noExit`). The second half holds whenever
the first does: a Black move that is not an exit leaves a live board, where Gray
has a move, and Gray's move never makes Black win (an ejection is won by the
mover). So on every live board with Black to move the two floors agree without a
scan (`noExit_eq`), and both say that no edge line of `CenterLowerLines` has Black
on its two back cells and Gray on its end (`noExit_iff`, `no_two`). Each no-exit row of the nine distance tables is a check of that pattern
on the row's board (`rows_clear`, `row_good`). -/

namespace Abalone.DistanceLowerLines
open Abalone.CenterLowerLines (lineThreat)
open Abalone.DistanceLowerMap (Row Boundary NoWin good2 t_bef_aci t_efg_abj t_def_abi t_deg_afj t_dfg_bej
  t_egi_bdj t_fgh_bcj t_fgi_bej t_ghi_abf)

/-- The distance floor adds nothing on a board with Black to move. -/
theorem noExit_eq (u : Rules.Position) (turn : u.val.turn = .first) :
    DistanceLowerMap.noExit u = CenterLowerMap.noExit u := by
  unfold DistanceLowerMap.noExit CenterLowerMap.noExit
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨live, all⟩
    refine ⟨live, fun v mem won => ?_⟩
    rw [(all v mem).1] at won
    cases won
  · rintro ⟨live, all⟩
    refine ⟨live, fun v mem => ?_⟩
    have legal : Rules.game.Move u v := ⟨live, mem⟩
    have vturn : v.val.turn = .second := by
      rw [StructuralWin.move_turn u v legal, turn]; rfl
    by_cases vlive : Rules.winner v = none
    · refine ⟨vlive, ?_⟩
      obtain ⟨w, wlegal⟩ := Rules.game.live_move v vlive
      refine ⟨w, wlegal.2, fun won => ?_⟩
      have mover := Rules.ejection_winner_is_mover wlegal (by rw [won]; exact Option.some_ne_none _)
      rw [won, Rules.game_turn, vturn] at mover
      cases mover
    · have mover := Rules.ejection_winner_is_mover legal vlive
      rw [Rules.game_turn, turn] at mover
      exact absurd mover (all v mem)

/-- So the distance floor says that Black holds the back cells of no edge line ending on Gray. -/
theorem noExit_iff (u : Rules.Position) (turn : u.val.turn = .first) (live : Rules.winner u = none) :
    DistanceLowerMap.noExit u = !lineThreat u.val.black u.val.gray := by
  rw [noExit_eq u turn]
  exact CenterLowerLines.noExit_iff u turn live

/-- Without such a line, Black cannot force a win within two plies. -/
theorem no_two (u : Rules.Position) (turn : u.val.turn = .first) (live : Rules.winner u = none)
    (clear : lineThreat u.val.black u.val.gray = false) : NoWin .first u 2 :=
  DistanceLowerMap.not_two (by rw [noExit_iff u turn live, clear]; rfl) turn

def boundaryKey : Boundary → Nat
  | .noExit => 0 | .ejected => 1 | .subTable => 2
def centerKey : CenterLowerMap.Boundary → Nat
  | .noExit => 0 | .ejected => 1 | .subTable => 2

def tables : List (List Row) :=
  [t_bef_aci, t_efg_abj, t_def_abi, t_deg_afj, t_dfg_bej, t_egi_bdj, t_fgh_bcj, t_fgi_bej, t_ghi_abf]
def centerTables : List (List CenterLowerMap.Row) :=
  [CenterLowerMap.t_bef_aci, CenterLowerMap.t_efg_abj, CenterLowerMap.t_def_abi, CenterLowerMap.t_deg_afj,
   CenterLowerMap.t_dfg_bej, CenterLowerMap.t_egi_bdj, CenterLowerMap.t_fgh_bcj, CenterLowerMap.t_fgi_bej,
   CenterLowerMap.t_ghi_abf]

/-- The distance tables are the center tables, row for row. -/
theorem same_rows : tables.map (·.map fun r => (r.moved, r.black, r.gray, boundaryKey r.boundary)) =
    centerTables.map (·.map fun r => (r.moved, r.black, r.gray, centerKey r.boundary)) := by decide +kernel

/-- Every row with the boundary "no immediate exit" is a live board without a line. -/
theorem rows_clear : tables.all (fun t => t.all fun r => !decide (r.boundary = .noExit) ||
    (Rules.liveBoard ⟨r.black, r.gray, .first⟩ && !lineThreat r.black r.gray)) = true := by
  decide +kernel

/-- So the row's floor holds on its board by the pattern alone. -/
theorem row_good (t : List Row) (mt : t ∈ tables) (r : Row) (mr : r ∈ t) (nb : r.boundary = .noExit)
    (u : Rules.Position) (hb : u.val.black = r.black) (hg : u.val.gray = r.gray)
    (turn : u.val.turn = .first) : good2 r u = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp rows_clear t mt) r mr
  simp only [nb, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at row
  have live : Rules.winner u = none := by
    rcases u with ⟨⟨bl, gr, tn⟩, hv⟩
    simp only at hb hg turn
    subst hb hg turn
    exact Rules.live_board_no_winner _ row.1
  unfold good2
  rw [nb, noExit_iff u turn live, hb, hg, row.2]
  rfl

end Abalone.DistanceLowerLines
