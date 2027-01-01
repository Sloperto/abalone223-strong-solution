import AbstractGame.Core

/-!
# Player-preserving symmetry of one actual game

An involution of states that keeps the player to move and the winner, and maps
legal moves to legal moves. Unlike `ColorRelabel`, no player label changes.
A strategy is carried across with the same memory; every finite or infinite
play keeps its ply indices, so nonloss, wins within a bound and finite wins are
all preserved.
-/

universe u

namespace AbstractGame

structure Symmetry {State : Type u} (G : Game State) where
  map : State → State
  involution : ∀ s, map (map s) = s
  turn_map : ∀ s, G.turn (map s) = G.turn s
  winner_map : ∀ s, G.winner (map s) = G.winner s
  move_iff : ∀ s t, G.Move (map s) (map t) ↔ G.Move s t

namespace Symmetry

variable {State : Type u} {G : Game State} {p : Player}

@[simp] theorem map_map (S : Symmetry G) (s : State) : S.map (S.map s) = s := S.involution s

/-- Same memory and initial value; board inputs and the chosen board are mapped. -/
def transfer (S : Symmetry G) (σ : Strategy G p) : Strategy G p where
  Memory := σ.Memory
  init := σ.init
  choose m s := S.map (σ.choose m (S.map s))
  update m s t := σ.update m (S.map s) (S.map t)
  legal m s live turn := by
    have legal := σ.legal m (S.map s) (by rw [S.winner_map]; exact live)
      (by rw [S.turn_map]; exact turn)
    have mapped := (S.move_iff (S.map s) (σ.choose m (S.map s))).mpr legal
    simpa only [S.map_map] using mapped

theorem reach_transfer (S : Symmetry G) (σ : Strategy G p) {start s : State}
    {n : Nat} {m : σ.Memory} (reach : Reach σ start n m s) :
    Reach (S.transfer σ) (S.map start) n m (S.map s) := by
  induction reach with
  | root => exact Reach.root
  | @step n m s t prior legal follows ih =>
      have hfollow : G.turn (S.map s) = p →
          (S.transfer σ).choose m (S.map s) = S.map t := by
        intro turn
        rw [S.turn_map] at turn
        simpa only [transfer, S.map_map] using congrArg S.map (follows turn)
      simpa only [transfer, S.map_map] using
        (Reach.step ih ((S.move_iff s t).mpr legal) hfollow)

theorem reach_untransfer (S : Symmetry G) (σ : Strategy G p)
    {start t : State} {n : Nat} {m : σ.Memory}
    (reach : Reach (S.transfer σ) (S.map start) n m t) :
    Reach σ start n m (S.map t) := by
  refine Reach.rec (σ := S.transfer σ) (start := S.map start)
    (motive := fun n m t _ => Reach σ start n m (S.map t)) ?_ ?_ reach
  · simpa only [transfer, S.map_map] using (Reach.root (σ := σ) (start := start))
  · intro n m s t _ legal follows ih
    have hfollow : G.turn (S.map s) = p → σ.choose m (S.map s) = S.map t := by
      intro turn
      rw [S.turn_map] at turn
      simpa only [transfer, S.map_map] using congrArg S.map (follows turn)
    exact Reach.step ih ((S.move_iff s t).mpr legal) hfollow

theorem safeFrom_transfer_iff (S : Symmetry G) (σ : Strategy G p)
    (start : State) : SafeFrom (S.transfer σ) (S.map start) ↔ SafeFrom σ start := by
  constructor
  · intro safe n m s reach lost
    apply safe n m (S.map s) (S.reach_transfer σ reach)
    rw [S.winner_map]; exact lost
  · intro safe n m t reach lost
    apply safe n m (S.map t) (S.reach_untransfer σ reach)
    rw [S.winner_map]; exact lost

theorem nonloss_iff (S : Symmetry G) (p : Player) (start : State) :
    Nonloss G p (S.map start) ↔ Nonloss G p start := by
  constructor
  · rintro ⟨σ, safe⟩
    refine ⟨S.transfer σ, ?_⟩
    have h := (S.safeFrom_transfer_iff σ (S.map start)).mpr safe
    simpa only [S.map_map] using h
  · rintro ⟨σ, safe⟩
    exact ⟨S.transfer σ, (S.safeFrom_transfer_iff σ start).mpr safe⟩

theorem winWithin_transfer_iff (S : Symmetry G) (σ : Strategy G p)
    (start : State) (bound : Nat) :
    WinWithin (S.transfer σ) (S.map start) bound ↔ WinWithin σ start bound := by
  constructor
  · intro win
    refine ⟨(S.safeFrom_transfer_iff σ start).mp win.1, ?_⟩
    intro n m s reach live
    exact win.2 n m (S.map s) (S.reach_transfer σ reach) (by rw [S.winner_map]; exact live)
  · intro win
    refine ⟨(S.safeFrom_transfer_iff σ start).mpr win.1, ?_⟩
    intro n m t reach live
    exact win.2 n m (S.map t) (S.reach_untransfer σ reach) (by rw [S.winner_map]; exact live)

theorem exists_winWithin_iff (S : Symmetry G) (p : Player) (start : State) (bound : Nat) :
    (∃ σ : Strategy G p, WinWithin σ (S.map start) bound) ↔
      ∃ σ : Strategy G p, WinWithin σ start bound := by
  constructor
  · rintro ⟨σ, win⟩
    refine ⟨S.transfer σ, ?_⟩
    have h := (S.winWithin_transfer_iff σ (S.map start) bound).mpr win
    simpa only [S.map_map] using h
  · rintro ⟨σ, win⟩
    exact ⟨S.transfer σ, (S.winWithin_transfer_iff σ start bound).mpr win⟩

def transferPlay (S : Symmetry G) (σ : Strategy G p) {start : State}
    (play : InfinitePlay σ start) : InfinitePlay (S.transfer σ) (S.map start) where
  state n := S.map (play.state n)
  memory := play.memory
  state_zero := congrArg S.map play.state_zero
  memory_zero := play.memory_zero
  legal n := (S.move_iff _ _).mpr (play.legal n)
  follows n turn := by
    rw [S.turn_map] at turn
    simpa only [transfer, S.map_map] using congrArg S.map (play.follows n turn)
  updates n := by
    simpa only [transfer, S.map_map] using play.updates n

def untransferPlay (S : Symmetry G) (σ : Strategy G p) {start : State}
    (play : InfinitePlay (S.transfer σ) (S.map start)) : InfinitePlay σ start where
  state n := S.map (play.state n)
  memory := play.memory
  state_zero := by simpa only [S.map_map] using congrArg S.map play.state_zero
  memory_zero := play.memory_zero
  legal n := (S.move_iff _ _).mpr (play.legal n)
  follows n turn := by
    have original : G.turn (play.state n) = p := by
      rw [← S.turn_map]; exact turn
    simpa only [transfer, S.map_map] using congrArg S.map (play.follows n original)
  updates n := play.updates n

theorem winFrom_transfer_iff (S : Symmetry G) (σ : Strategy G p)
    (start : State) : WinFrom (S.transfer σ) (S.map start) ↔ WinFrom σ start := by
  constructor
  · intro win
    exact ⟨(S.safeFrom_transfer_iff σ start).mp win.1,
      fun ⟨play⟩ => win.2 ⟨S.transferPlay σ play⟩⟩
  · intro win
    exact ⟨(S.safeFrom_transfer_iff σ start).mpr win.1,
      fun ⟨play⟩ => win.2 ⟨S.untransferPlay σ play⟩⟩

theorem finiteWin_iff (S : Symmetry G) (p : Player) (start : State) :
    FiniteWin G p (S.map start) ↔ FiniteWin G p start := by
  constructor
  · rintro ⟨σ, win⟩
    refine ⟨S.transfer σ, ?_⟩
    have : WinFrom (S.transfer σ) (S.map (S.map start)) := by
      exact (S.winFrom_transfer_iff σ (S.map start)).mpr win
    simpa only [S.map_map] using this
  · rintro ⟨σ, win⟩
    exact ⟨S.transfer σ, (S.winFrom_transfer_iff σ start).mpr win⟩

end Symmetry
end AbstractGame
