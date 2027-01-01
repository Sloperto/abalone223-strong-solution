import Abalone.RWholeHandoff

/-! Whole original Black R: actual initialization, real first ply, named gate
responses and independent foundations. No nonterminal base nonloss premise.
The bound is entry into a fixed foundation strategy, not game termination. -/
namespace Abalone.RWhole
open AbstractGame

def start (s : Rules.Position) : State := (s,RGame.initialMemory s)

noncomputable def strategy (s : Rules.Position) : Strategy RGame.extension.game .first :=
  handoffStrategy region RGate.bases (start s)

theorem start_memory (s : Rules.Position) : (start s).2 = RMemory.initialMemory s.val := rfl

/-- If initialized at a base, all later prefixes follow that same indexed
strategy. Its entry board need not equal the later current board. -/
theorem reach_from_base {s : Rules.Position} (base : Base (start s))
    {n : Nat} {memory : HandoffMemory Base RGate.bases} {x : State}
    (reach : Reach (strategy s) (start s) n memory x) :
    ∃ m, memory = HandoffMemory.base ⟨start s,base⟩ m ∧
      Reach (RGate.bases ⟨start s,base⟩) (start s) n m x := by
  classical
  refine Reach.rec (σ := strategy s) (start := start s)
    (motive := fun n memory x _ => ∃ m,
      memory = HandoffMemory.base ⟨start s,base⟩ m ∧
        Reach (RGate.bases ⟨start s,base⟩) (start s) n m x) ?_ ?_ reach
  · refine ⟨(RGate.bases ⟨start s,base⟩).init,?_,Reach.root⟩
    simp only [strategy,handoffStrategy,enterBase,dite_eq_left base]
  · intro n memory x y _ legal follows ih
    obtain ⟨m,eq,prior⟩ := ih
    subst memory
    exact ⟨_,rfl,Reach.step prior legal follows⟩

theorem strategy_safe (s : Rules.Position) (source : RSource.Source s) :
    SafeFrom (strategy s) (start s) := by
  rcases source_initial_cases source with initial | base
  · exact handoff_safe region RGate.bases RGate.bases_safe (Or.inr initial)
  · intro n memory x reach
    obtain ⟨m,_,prior⟩ := reach_from_base base reach
    exact RGate.bases_safe ⟨start s,base⟩ n m x prior

noncomputable def boardStrategy (s : Rules.Position) : Strategy Rules.game .first :=
  RGame.boardStrategy (strategy s) s

theorem boardStrategy_safe (s : Rules.Position) (source : RSource.Source s) :
    SafeFrom (boardStrategy s) s :=
  (RGame.extension.safeFrom_lower_iff _ _ _).mpr (strategy_safe s source)

/-- The only source premise is the original R₀ ∪ C occupancy/threat domain.
Neither controller success nor missing foundation safety is an input. -/
theorem nonloss (s : Rules.Position) (source : RSource.Source s) :
    Nonloss Rules.game .first s := ⟨boardStrategy s,boardStrategy_safe s source⟩

theorem handoff_by_seven (s : Rules.Position) (source : RSource.Source s)
    {n : Nat} {memory : HandoffMemory Base RGate.bases} {x : State}
    (reach : Reach (strategy s) (start s) n memory x) (elapsed : 7 ≤ n) :
    ∃ b m, memory = HandoffMemory.base b m := by
  rcases source_initial_cases source with initial | base
  · apply fr_handoff_by_rank region ranked RGate.bases (Or.inr initial) reach
    simpa only [rank_initial initial] using elapsed
  · obtain ⟨m,eq,_⟩ := reach_from_base base reach
    exact ⟨⟨start s,base⟩,m,eq⟩

theorem exists_entry_by_seven (s : Rules.Position) (source : RSource.Source s) :
    ∃ j, j ≤ 7 ∧ ∃ b : {x // Base x},
      Reach (strategy s) (start s) j (HandoffMemory.base b (RGate.bases b).init) b.val := by
  rcases source_initial_cases source with initial | base
  · have entry := fr_exists_target_entry region ranked RGate.bases (Or.inr initial)
    simpa only [strategy,start,rank_initial initial] using entry
  · exact ⟨0,by decide,⟨start s,base⟩,ho_base_entry region RGate.bases base⟩

theorem pending_choice (s : Rules.Position) (x : State) :
    (strategy s).choose HandoffMemory.pending x = region.move x := rfl

theorem named_gate_choice {x : State} (inside : RGate.Local x)
    (turn : RGame.extension.game.turn x = .first) : RGate.NamedResponse x (region.move x) :=
  ((selected_spec (Or.inl inside) turn).2.2).resolve_left (disjoint inside)

theorem bases_keep_handed (b : {x // Base x}) (memory : (RGate.bases b).Memory)
    (s : Rules.Position) (reason : RMemory.HandoffReason) (entry : Board) :
    ((RGate.bases b).choose memory (s,.handed reason entry)).2 = .handed reason entry := rfl

end Abalone.RWhole
