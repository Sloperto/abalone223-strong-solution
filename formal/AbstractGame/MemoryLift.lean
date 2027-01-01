import AbstractGame.MemoryExtension

/-! A board strategy implements on the deterministic extension at every
initial auxiliary value. This direction supplies actual foundation strategies;
it does not change the earlier projection/adequacy modules. -/
universe u
namespace AbstractGame.MemoryExtension
variable {State Aux : Type u} {G : Game State} {p : Player}

def lift (E : MemoryExtension G Aux) (σ : Strategy G p) : Strategy E.game p where
  Memory := σ.Memory
  init := σ.init
  choose memory x := (σ.choose memory x.1, E.update x.2 x.1 (σ.choose memory x.1))
  update memory x y := σ.update memory x.1 y.1
  legal memory x live turn := ⟨σ.legal memory x.1 live turn, rfl⟩

theorem reach_of_lift (E : MemoryExtension G Aux) (σ : Strategy G p)
    {start : State} {aux : Aux} {n : Nat} {memory : σ.Memory} {x : State × Aux}
    (reach : Reach (E.lift σ) (start, aux) n memory x) : Reach σ start n memory x.1 := by
  refine Reach.rec (σ := E.lift σ) (start := (start, aux))
    (motive := fun n memory x _ => Reach σ start n memory x.1) ?_ ?_ reach
  · exact Reach.root
  · intro n memory x y _ legal follows ih
    exact Reach.step ih legal.1 (fun turn => congrArg Prod.fst (follows turn))

theorem safeFrom_lift (E : MemoryExtension G Aux) {σ : Strategy G p} {start : State}
    (safe : SafeFrom σ start) (aux : Aux) : SafeFrom (E.lift σ) (start, aux) := by
  intro n memory x reach
  exact safe n memory x.1 (E.reach_of_lift σ reach)

theorem nonloss_lift (E : MemoryExtension G Aux) {start : State}
    (safe : Nonloss G p start) (aux : Aux) : Nonloss E.game p (start, aux) := by
  obtain ⟨σ, safe⟩ := safe
  exact ⟨E.lift σ, E.safeFrom_lift safe aux⟩

end AbstractGame.MemoryExtension
