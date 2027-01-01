import Abalone.MoveSpecGeometry

namespace Abalone.RuleEquivalence

theorem moving_eq (s : Board) : MoveSpec.moving s = Rules.own s := by
  cases s with | mk black gray turn => cases turn <;> rfl

theorem opposing_eq (s : Board) : MoveSpec.opposing s = Rules.opponent s := by
  cases s with | mk black gray turn => cases turn <;> rfl

theorem live_iff (s : Board) : MoveSpec.Live s ↔ Rules.liveBoard s = true := by
  have sep : (∀ cell, ¬ (s.black.has cell = true ∧ s.gray.has cell = true)) ↔
      Rules.disjoint s = true := by
    have boolSep (first second : Bool) :
        (¬ (first = true ∧ second = true)) ↔ !(first && second) = true := by
      cases first <;> cases second <;> decide
    simp only [Rules.disjoint,List.all_eq_true,all_cells,forall_const]
    exact forall_congr' (fun cell => boolSep (s.black.has cell) (s.gray.has cell))
  simp only [MoveSpec.Live,Rules.liveBoard,Bool.and_eq_true,beq_iff_eq,Rules.count]
  rw [←sep]
  simp only [and_assoc]

theorem entries_eq (selected landed : List Cell10) :
    MoveSpec.entries selected landed = landed.filter (fun cell => !selected.contains cell) := by
  simp [MoveSpec.entries,List.contains_eq_mem]

theorem allOwn_iff (own : CellSet) (selected : List Cell10) :
    MoveSpec.AllOwn own selected ↔ selected.all own.has = true := by
  simp [MoveSpec.AllOwn,List.all_eq_true]

theorem vacant_iff (set : CellSet) (cells : List Cell10) :
    MoveSpec.Vacant set cells ↔ cells.any set.has = false := by
  rw [List.any_eq_false]
  simp only [MoveSpec.Vacant,Bool.eq_false_iff]

theorem endpointFree_iff (own : CellSet) (last : Option Cell10) :
    MoveSpec.EndpointFree own last ↔ last.any own.has = false := by
  cases last <;> simp [MoveSpec.EndpointFree]

private theorem set_ext {first second : CellSet}
    (eq : ∀ cell, first.has cell = second.has cell) : first = second := by
  cases first
  cases second
  simp only [CellSet.mk.injEq]
  exact ⟨eq .a,eq .b,eq .c,eq .d,eq .e,eq .f,eq .g,eq .h,eq .i,eq .j⟩

theorem rearrange_iff (old : CellSet) (removed added : List Cell10) (result : CellSet) :
    MoveSpec.Rearrange old removed added result ↔ result = Rules.replace old removed added := by
  constructor
  · intro rearranged
    apply set_ext
    intro cell
    apply Bool.eq_iff_iff.mpr
    rw [rearranged cell]
    simp [Rules.replace,List.contains_eq_mem]
  · intro eq
    subst result
    intro cell
    simp [Rules.replace,List.contains_eq_mem]

/-- Fuel has an exact logical meaning: it is strictly larger than the number
of opposing stones scanned. In a legal push that number is at most two. -/
theorem scan_iff (other : CellSet) (dir : MoveSpec.Vector) (fuel : Nat)
    (first : Option Cell10) (pushed : List Cell10) (last : Option Cell10) :
    Rules.scan other dir fuel first = some (pushed,last) ↔
      MoveSpec.Run other dir first pushed last ∧ pushed.length < fuel := by
  induction fuel generalizing first pushed last with
  | zero => simp [Rules.scan]
  | succ fuel ih =>
    cases first with
    | none =>
      constructor
      · intro computed
        have eq := Option.some.inj computed
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨MoveSpec.Run.outside,by simp⟩
      · rintro ⟨run,_⟩
        cases run
        rfl
    | some cell =>
      by_cases occupied : other.has cell = true
      · constructor
        · intro computed
          simp only [Rules.scan,occupied,reduceIte] at computed
          obtain ⟨pair,tail,eq⟩ := Option.map_eq_some_iff.mp computed
          rcases pair with ⟨rest,endpoint⟩
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          obtain ⟨run,small⟩ := (ih _ _ _).mp tail
          exact ⟨MoveSpec.Run.stone cell occupied (Rules.neighbor cell dir)
            ((advance_iff cell dir _).mpr rfl) run,by simp; omega⟩
        · rintro ⟨run,small⟩
          cases run with
          | empty _ vacant => simp [occupied] at vacant
          | stone _ _ next advance tail =>
            have nextEq := (advance_iff cell dir next).mp advance
            have tailComputed := (ih _ _ _).mpr ⟨tail,by
              simpa only [List.length_cons,Nat.succ_lt_succ_iff] using small⟩
            simp [Rules.scan,occupied,nextEq,tailComputed]
      · have vacant : other.has cell = false := by simpa using occupied
        constructor
        · intro computed
          simp only [Rules.scan,vacant,Bool.false_eq_true,reduceIte,Option.some.injEq] at computed
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj computed
          exact ⟨MoveSpec.Run.empty cell vacant,by simp⟩
        · rintro ⟨run,_⟩
          cases run with
          | empty => simp [Rules.scan,vacant]
          | stone _ yes _ _ _ => exact False.elim (occupied yes)

theorem run_nonempty_contact {other : CellSet} {dir : MoveSpec.Vector} {front : Cell10}
    {pushed : List Cell10} {last : Option Cell10}
    (run : MoveSpec.Run other dir (some front) pushed last) (nonempty : pushed ≠ []) :
    other.has front = true := by
  cases run with
  | empty => exact False.elim (nonempty rfl)
  | stone _ occupied _ _ _ => exact occupied

end Abalone.RuleEquivalence
