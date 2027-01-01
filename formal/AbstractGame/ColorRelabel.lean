import AbstractGame.Core

/-!
# Color relabeling on one actual game

The state involution changes both player labels. Strategy memory and its initial
value are unchanged; only observed and chosen boards are relabeled. Every
finite or infinite play retains its actual ply indices.
-/

universe u

namespace AbstractGame

/-- A color symmetry of one game, including terminal winners and every legal
move. No alternating-turn hypothesis or second game is introduced. -/
structure ColorRelabel {State : Type u} (G : Game State) where
  swap : State → State
  involution : ∀ s, swap (swap s) = s
  turn_swap : ∀ s, G.turn (swap s) = (G.turn s).other
  winner_swap : ∀ s, G.winner (swap s) = (G.winner s).map Player.other
  move_iff : ∀ s t, G.Move (swap s) (swap t) ↔ G.Move s t

namespace ColorRelabel

variable {State : Type u} {G : Game State} {p : Player}

@[simp] theorem swap_swap (C : ColorRelabel G) (s : State) :
    C.swap (C.swap s) = s := C.involution s

theorem turn_eq_iff (C : ColorRelabel G) (s : State) (q : Player) :
    G.turn (C.swap s) = q.other ↔ G.turn s = q := by
  rw [C.turn_swap]
  constructor
  · intro h
    simpa only [Player.other_other] using congrArg Player.other h
  · intro h
    exact congrArg Player.other h

@[simp] theorem winner_none_iff (C : ColorRelabel G) (s : State) :
    G.winner (C.swap s) = none ↔ G.winner s = none := by
  rw [C.winner_swap]
  cases G.winner s <;> simp

theorem winner_some_iff (C : ColorRelabel G) (s : State) (q : Player) :
    G.winner (C.swap s) = some q.other ↔ G.winner s = some q := by
  rw [C.winner_swap]
  cases G.winner s with
  | none => simp
  | some r => cases q <;> cases r <;> simp [Player.other]

/-- Keep exactly the same memory and initial value; relabel board inputs and
the chosen board output. The opponent still chooses every legal response. -/
def transfer (C : ColorRelabel G) (σ : Strategy G p) : Strategy G p.other where
  Memory := σ.Memory
  init := σ.init
  choose m s := C.swap (σ.choose m (C.swap s))
  update m s t := σ.update m (C.swap s) (C.swap t)
  legal m s live turn := by
    have legal := σ.legal m (C.swap s)
      ((C.winner_none_iff s).mpr live) (by
        simp only [C.turn_swap, turn, Player.other_other])
    have swapped := (C.move_iff (C.swap s) (σ.choose m (C.swap s))).mpr legal
    simpa only [C.swap_swap] using swapped

/-- The forward correspondence preserves both actual ply count and memory. -/
theorem reach_transfer (C : ColorRelabel G) (σ : Strategy G p) {start s : State}
    {n : Nat} {m : σ.Memory} (reach : Reach σ start n m s) :
    Reach (C.transfer σ) (C.swap start) n m (C.swap s) := by
  induction reach with
  | root => exact Reach.root
  | @step n m s t prior legal follows ih =>
      have hfollow : G.turn (C.swap s) = p.other →
          (C.transfer σ).choose m (C.swap s) = C.swap t := by
        intro turn
        simpa only [transfer, C.swap_swap] using
          congrArg C.swap (follows ((C.turn_eq_iff s p).mp turn))
      simpa only [transfer, C.swap_swap] using
        (Reach.step ih ((C.move_iff s t).mpr legal) hfollow)

/-- The converse uses the same stored memory, with no reinitialization. -/
theorem reach_untransfer (C : ColorRelabel G) (σ : Strategy G p)
    {start t : State} {n : Nat} {m : σ.Memory}
    (reach : Reach (C.transfer σ) (C.swap start) n m t) :
    Reach σ start n m (C.swap t) := by
  refine Reach.rec (σ := C.transfer σ) (start := C.swap start)
    (motive := fun n m t _ => Reach σ start n m (C.swap t)) ?_ ?_ reach
  · simpa only [transfer, C.swap_swap] using (Reach.root (σ := σ) (start := start))
  · intro n m s t _ legal follows ih
    have hfollow : G.turn (C.swap s) = p → σ.choose m (C.swap s) = C.swap t := by
      intro turn
      have original : G.turn s = p.other := by
        have h := congrArg Player.other turn
        simpa only [C.turn_swap, Player.other_other] using h
      simpa only [transfer, C.swap_swap] using congrArg C.swap (follows original)
    exact Reach.step ih ((C.move_iff s t).mpr legal) hfollow

theorem reach_transfer_iff (C : ColorRelabel G) (σ : Strategy G p)
    (start s : State) (n : Nat) (m : σ.Memory) :
    Reach (C.transfer σ) (C.swap start) n m (C.swap s) ↔ Reach σ start n m s := by
  constructor
  · intro reach
    simpa only [C.swap_swap] using C.reach_untransfer σ reach
  · exact C.reach_transfer σ

theorem safeFrom_transfer_iff (C : ColorRelabel G) (σ : Strategy G p)
    (start : State) : SafeFrom (C.transfer σ) (C.swap start) ↔ SafeFrom σ start := by
  constructor
  · intro safe n m s reach lost
    apply safe n m (C.swap s) (C.reach_transfer σ reach)
    simpa only [Player.other_other] using (C.winner_some_iff s p.other).mpr lost
  · intro safe n m t reach lost
    apply safe n m (C.swap t) (C.reach_untransfer σ reach)
    apply (C.winner_some_iff t p).mpr
    simpa only [Player.other_other] using lost

/-- This exchanges the starting state too; it does not assert both players'
nonloss at one unchanged start. -/
theorem nonloss_iff (C : ColorRelabel G) (p : Player) (start : State) :
    Nonloss G p start ↔ Nonloss G p.other (C.swap start) := by
  constructor
  · rintro ⟨σ, safe⟩
    exact ⟨C.transfer σ, (C.safeFrom_transfer_iff σ start).mpr safe⟩
  · rintro ⟨σ, safe⟩
    have h : SafeFrom (C.transfer σ) start := by
      simpa only [C.swap_swap] using
        ((C.safeFrom_transfer_iff σ (C.swap start)).mpr safe)
    simpa only [Player.other_other] using (show Nonloss G p.other.other start from
      ⟨C.transfer σ, h⟩)

theorem winWithin_transfer_iff (C : ColorRelabel G) (σ : Strategy G p)
    (start : State) (bound : Nat) :
    WinWithin (C.transfer σ) (C.swap start) bound ↔ WinWithin σ start bound := by
  constructor
  · intro win
    refine ⟨(C.safeFrom_transfer_iff σ start).mp win.1, ?_⟩
    intro n m s reach live
    exact win.2 n m (C.swap s) (C.reach_transfer σ reach)
      ((C.winner_none_iff s).mpr live)
  · intro win
    refine ⟨(C.safeFrom_transfer_iff σ start).mpr win.1, ?_⟩
    intro n m t reach live
    exact win.2 n m (C.swap t) (C.reach_untransfer σ reach)
      ((C.winner_none_iff t).mpr live)

/-- Relabel an entire infinite play with the identical memory stream. -/
def transferPlay (C : ColorRelabel G) (σ : Strategy G p) {start : State}
    (play : InfinitePlay σ start) : InfinitePlay (C.transfer σ) (C.swap start) where
  state n := C.swap (play.state n)
  memory := play.memory
  state_zero := congrArg C.swap play.state_zero
  memory_zero := play.memory_zero
  legal n := (C.move_iff _ _).mpr (play.legal n)
  follows n turn := by
    simpa only [transfer, C.swap_swap] using
      congrArg C.swap (play.follows n ((C.turn_eq_iff _ p).mp turn))
  updates n := by
    simpa only [transfer, C.swap_swap] using play.updates n

def untransferPlay (C : ColorRelabel G) (σ : Strategy G p) {start : State}
    (play : InfinitePlay (C.transfer σ) (C.swap start)) : InfinitePlay σ start where
  state n := C.swap (play.state n)
  memory := play.memory
  state_zero := by simpa only [C.swap_swap] using congrArg C.swap play.state_zero
  memory_zero := play.memory_zero
  legal n := (C.move_iff _ _).mpr (play.legal n)
  follows n turn := by
    have original : G.turn (play.state n) = p.other := by
      have h := congrArg Player.other turn
      simpa only [C.turn_swap, Player.other_other] using h
    simpa only [transfer, C.swap_swap] using congrArg C.swap (play.follows n original)
  updates n := play.updates n

theorem infinitePlay_transfer_iff (C : ColorRelabel G) (σ : Strategy G p)
    (start : State) :
    Nonempty (InfinitePlay (C.transfer σ) (C.swap start)) ↔
      Nonempty (InfinitePlay σ start) :=
  ⟨fun ⟨play⟩ => ⟨C.untransferPlay σ play⟩,
    fun ⟨play⟩ => ⟨C.transferPlay σ play⟩⟩

theorem winFrom_transfer_iff (C : ColorRelabel G) (σ : Strategy G p)
    (start : State) : WinFrom (C.transfer σ) (C.swap start) ↔ WinFrom σ start := by
  constructor
  · intro win
    exact ⟨(C.safeFrom_transfer_iff σ start).mp win.1,
      fun play => win.2 ((C.infinitePlay_transfer_iff σ start).mpr play)⟩
  · intro win
    exact ⟨(C.safeFrom_transfer_iff σ start).mpr win.1,
      fun play => win.2 ((C.infinitePlay_transfer_iff σ start).mp play)⟩

end ColorRelabel
end AbstractGame
