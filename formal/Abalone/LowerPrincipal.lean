import Abalone.LowerDodge
open AbstractGame Abalone Abalone.Cell10

/-! The deep replies of the lower bound as a principal line (2026-11-18).

`LowerDodge` lets the kernel search Gray's replies above the dodge rule. Here the same bounds
are proved again with thirteen listed replies, read in the four frames. After each move of
Black, Gray stands on an R source of its own (so it never loses, `RColorNonloss`), or ejects,
or plays a listed reply; the floor is the dodge rule of `LowerDodge` as before (`lineWith`,
`line_sound`). The check is sound for any list of replies, so the rows need not be trusted.
V5, H05, H04 and the three roots follow (`efg_no_six`, `h05_no_ten`, `h04_no_ten`,
`h01_no_eleven`–`h03_no_eleven`). Unlike `LowerDodge`, these proofs use the non-loss of R.
`LowerDodge` and `MaximumTwelve` are unchanged. -/

namespace Abalone.LowerPrincipal
open Abalone.CenterLowerLines (lineThreat)
open Abalone.DistanceLowerMap (NoWin blackEnded efgPos)
open Abalone.LowerDodge (dodge h05 h04)

set_option linter.constructorNameAsVariable false

/-- Black's formation, Gray's formation with Gray to move, Gray's formation after its reply. -/
def rows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([d,e,g], [a,b,h], [a,f,h]),
   ([a,f,g], [c,e,j], [b,c,j]),
   ([a,d,e], [f,h,j], [f,g,h]),
   ([d,e,f], [a,b,h], [b,c,h]),
   ([d,e,f], [a,g,i], [a,i,j]),
   ([b,d,e], [a,f,g], [a,g,i]),
   ([b,d,f], [a,i,j], [a,g,i]),
   ([a,f,g], [c,d,i], [c,h,i]),
   ([a,f,g], [c,h,i], [b,h,i]),
   ([b,e,f], [a,g,i], [a,c,i]),
   ([d,e,f], [a,b,j], [a,b,i]),
   ([a,e,g], [c,d,i], [c,d,j]),
   ([a,b,g], [c,h,i], [f,h,i])]

/-- Rows in the four frames: the board with Gray to move and the board after the reply. -/
def repliesOf (rs : List (List Cell10 × List Cell10 × List Cell10)) : List (Board × Board) :=
  rs.flatMap fun (bl, gr, to) => Frame4.all.map fun f =>
    (transform f ⟨CellSet.ofList bl, CellSet.ofList gr, .second⟩,
     transform f ⟨CellSet.ofList bl, CellSet.ofList to, .first⟩)

def replies : List (Board × Board) := repliesOf rows

/-- Black, to move, cannot force a win within `2n + 2` plies. The floor and the round above it
are those of `LowerDodge.safeB`. From the third round on, after each move of Black, Gray stands
on an R source of its own, or ejects, or a reply of `rs` is legal and keeps the claim. -/
def lineWith (rs : List (Board × Board)) : Nat → Rules.Position → Bool
  | 0, u => !lineThreat u.val.black u.val.gray
  | 1, u => !lineThreat u.val.black u.val.gray &&
      (Rules.successors u).all fun t => dodge t.val.black t.val.gray
  | n + 2, u => !lineThreat u.val.black u.val.gray &&
      (Rules.successors u).all fun t => RSource.protectedSource .second t.val ||
        (Rules.successors t).any fun v =>
          blackEnded v || (rs.contains (t.val, v.val) && lineWith rs (n + 1) v)

/-- A side that never loses gives the other side no win. -/
theorem nonloss_no_win {t : Rules.Position} (safe : Nonloss Rules.game .second t) (n : Nat) :
    NoWin .first t n := by
  rintro ⟨σ, win⟩
  exact FiniteWin.not_nonloss_other (p := .first) ⟨σ, win.winFrom⟩ safe

theorem line_sound (rs : List (Board × Board)) : ∀ (n : Nat) (u : Rules.Position),
    u.val.turn = .first → Rules.winner u = none → lineWith rs n u = true → NoWin .first u (2 * n + 2)
  | 0, u, turn, live, ok => LowerDodge.safeB_sound 0 u turn live ok
  | 1, u, turn, live, ok => LowerDodge.safeB_sound 1 u turn live ok
  | n + 2, u, turn, live, ok => by
    unfold lineWith at ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true] at ok
    have two : 2 * (n + 2) + 2 = (2 * (n + 1) + 2 + 1) + 1 := by omega
    rw [two]
    refine NoWin.winner live turn fun t mem => ?_
    obtain ⟨tlive, tturn⟩ := LowerDodge.black_move turn live ok.1 mem
    rcases ok.2 t mem with source | ⟨v, vmem, good⟩
    · exact nonloss_no_win (RColorNonloss.protected_nonloss .second t source) _
    · have legal : Rules.game.Move t v := ⟨tlive, vmem⟩
      have vturn : v.val.turn = .first := by
        rw [StructuralWin.move_turn t v legal, tturn]; rfl
      refine NoWin.loser tlive (by rw [tturn]; exact Player.other_ne .first) vmem ?_
      rcases good with ended | ⟨_, safe⟩
      · exact DistanceLowerMap.not_won_of_ended ended _
      · rcases LowerDodge.gray_reply tturn legal with vlive | ended
        · exact line_sound rs (n + 1) v vturn vlive safe
        · exact DistanceLowerMap.not_won_of_ended ended _

set_option maxRecDepth 100000 in
theorem efg_line : lineWith replies 2 efgPos = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h05_line : lineWith replies 4 h05 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_line : lineWith replies 4 h04 = true := by decide +kernel

/-- V5: Black cannot force a win from `efg/abj;B` within 6 plies. -/
theorem efg_no_six : NoWin .first efgPos 6 := line_sound replies 2 efgPos rfl (by decide) efg_line

/-- Black, to move at H05 or H04, cannot force a win within 10 plies. -/
theorem h05_no_ten : NoWin .first h05 10 := line_sound replies 4 h05 rfl (by decide) h05_line
theorem h04_no_ten : NoWin .first h04 10 := line_sound replies 4 h04 rfl (by decide) h04_line

/-- The three roots: the winner has no win within 11 plies. -/
theorem h01_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide)) 11 :=
  LowerDodge.root_of (StructuralNamed.pos [d,e,g] [a,b,h] .second (by decide)) h05 10 rfl (by decide)
    (by decide +kernel) h05_no_ten

theorem h02_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide)) 11 :=
  LowerDodge.root_of (StructuralNamed.pos [d,e,g] [a,c,h] .second (by decide)) h05 10 rfl (by decide)
    (by decide +kernel) h05_no_ten

theorem h03_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide)) 11 :=
  LowerDodge.root_of (StructuralNamed.pos [a,b,d] [c,h,j] .second (by decide)) h04 10 rfl (by decide)
    (by decide +kernel) h04_no_ten

end Abalone.LowerPrincipal
