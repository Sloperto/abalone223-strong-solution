import Abalone.ImmediateCertificate
import Abalone.RColorNonloss
import AbstractGame.OneMoveWin

/-!
# One-ply wins of the actual game

For every live position of `Rules.game` and either player p:

  p has a strategy winning within one ply
    ⇔ p is to move and one of Lemma 1's fourteen ejection patterns holds.

The mover's direction is `AbstractGame.oneMove_winWithin` plus the kernel
certificate that the fourteen patterns are exactly the moves into the mover's
own winning terminal. The side not to move never wins within one ply: the
mover always has a legal move, and an ejection is won by the mover.
Both colors are covered directly, without a color transfer. This is a finite-time win of length one, not a
classification of the other W positions.
-/

namespace Abalone.ImmediateWin
open AbstractGame

theorem checked_board (s : Board) (live : Rules.liveBoard s = true) : checkBoard s = true := by
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have black := XFoundation.triple_cover s.black counts.1.2
  have gray := XFoundation.triple_cover s.gray counts.2
  have member : s ∈ candidates s.black := by
    refine List.mem_flatMap.mpr ⟨s.gray, gray, ?_⟩
    cases turn : s.turn with
    | first => exact List.mem_cons.mpr (Or.inl (by cases s; simp_all))
    | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by cases s; simp_all)))
  exact List.all_eq_true.mp (checked_family s.black black) s member

/-- The move search and the fourteen occupancy patterns agree on live positions. -/
theorem winsInOne_eq (s : Rules.Position) (live : Rules.winner s = none) :
    winsInOne s = RMemory.immediate s.val := by
  have board := Rules.live_of_no_winner s live
  have checked := checked_board s.val board
  unfold checkBoard at checked
  split at checked
  next => exact beq_iff_eq.mp checked
  next h => exact absurd board h

theorem winning_move_iff (s : Rules.Position) (live : Rules.winner s = none) :
    (∃ t, Rules.game.Move s t ∧ Rules.game.winner t = some (Rules.game.turn s)) ↔
      RMemory.immediate s.val = true := by
  rw [← winsInOne_eq s live]
  unfold winsInOne
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ⟨_, member⟩, won⟩
    exact ⟨t, member, beq_iff_eq.mpr won⟩
  · rintro ⟨t, member, won⟩
    exact ⟨t, ⟨live, member⟩, beq_iff_eq.mp won⟩

/-- An immediate ejection is a win within one ply, for either color to move. -/
theorem immediate_winWithin_one (s : Rules.Position) (live : Rules.winner s = none)
    (immediate : RMemory.immediate s.val = true) :
    WinWithin (oneMoveStrategy Rules.game s.val.turn) s 1 :=
  oneMove_winWithin rfl ((winning_move_iff s live).mpr immediate)

theorem immediate_finiteWin (s : Rules.Position) (live : Rules.winner s = none)
    (immediate : RMemory.immediate s.val = true) : FiniteWin Rules.game s.val.turn s :=
  ⟨oneMoveStrategy Rules.game s.val.turn, (immediate_winWithin_one s live immediate).winFrom⟩

theorem mover_winWithin_one_iff (s : Rules.Position) (live : Rules.winner s = none) :
    (∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 1) ↔ RMemory.immediate s.val = true :=
  (winWithin_one_iff live rfl).trans (winning_move_iff s live)

/-- The player not to move cannot win within one ply: the mover's reply is
either still live after one ply or an ejection won by the mover. -/
theorem other_not_winWithin_one (s : Rules.Position) (live : Rules.winner s = none)
    (σ : Strategy Rules.game s.val.turn.other) : ¬ WinWithin σ s 1 := by
  intro win
  obtain ⟨t, legal⟩ := Rules.game.live_move s live
  have reach : Reach σ s 1 (σ.update σ.init s t) t :=
    Reach.step Reach.root legal (fun turn => absurd turn.symm (Player.other_ne _))
  by_cases won : Rules.winner t = none
  · exact Nat.lt_irrefl 1 (win.2 1 _ t reach won)
  · apply win.1 1 _ t reach
    rw [Player.other_other]
    exact Rules.ejection_winner_is_mover legal won

/-- The exact one-ply characterization for a named player. -/
theorem winWithin_one_iff_player (p : Player) (s : Rules.Position) (live : Rules.winner s = none) :
    (∃ σ : Strategy Rules.game p, WinWithin σ s 1) ↔
      s.val.turn = p ∧ RMemory.immediate s.val = true := by
  constructor
  · rintro ⟨σ, win⟩
    by_cases turn : s.val.turn = p
    · subst turn
      exact ⟨rfl, (mover_winWithin_one_iff s live).mp ⟨σ, win⟩⟩
    · have other : p = s.val.turn.other := by
        cases p <;> cases h : s.val.turn <;> simp_all [Player.other]
      subst other
      exact absurd win (other_not_winWithin_one s live σ)
  · rintro ⟨rfl, immediate⟩
    exact (mover_winWithin_one_iff s live).mpr immediate

theorem swap_live (s : Rules.Position) (live : Rules.winner s = none) :
    Rules.winner (ColorSwap.swap s) = none := by
  have h := ColorSwap.swap_winner s
  rw [Rules.game_winner, Rules.game_winner, live] at h
  exact h

/-- Exchanging colors together with the turn leaves the pattern test unchanged.
This is already immediate from the definitions (`own`/`other` follow the turn);
the proof below derives it instead from the actual rule symmetry and the
one-ply characterization, as a consistency check of the two. -/
theorem immediate_swap (s : Rules.Position) (live : Rules.winner s = none) :
    RMemory.immediate (ColorSwap.swap s).val = RMemory.immediate s.val := by
  have live' := swap_live s live
  have back : RColorNonloss.colors.swap (ColorSwap.swap s) = s := ColorSwap.swap_involution s
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro immediate
    obtain ⟨σ, win⟩ := (winWithin_one_iff_player _ _ live').mpr ⟨rfl, immediate⟩
    have moved := (RColorNonloss.colors.winWithin_transfer_iff σ (ColorSwap.swap s) 1).mpr win
    rw [back] at moved
    exact ((winWithin_one_iff_player _ s live).mp ⟨_, moved⟩).2
  · intro immediate
    obtain ⟨σ, win⟩ := (winWithin_one_iff_player _ _ live).mpr ⟨rfl, immediate⟩
    have moved := (RColorNonloss.colors.winWithin_transfer_iff σ s 1).mpr win
    exact ((winWithin_one_iff_player _ (ColorSwap.swap s) live').mp ⟨_, moved⟩).2

end Abalone.ImmediateWin
