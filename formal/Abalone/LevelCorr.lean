import Abalone.LevelCheck

/-!
# From the per-position level check to the stage-1 levels

Assuming the level check at every live position (supplied by `LevelRep`),
the decoded table equals the stage-1 Bool levels at every k:
`wle k s = le? (wlev s) k` and `lle k s = le? (llev s) k`. The proof is an
induction on k; the only facts used are the check and the fold lemmas below.
-/

namespace Abalone.LevelCheck
open AbstractGame Abalone.StructuralWin

theorem le?_none (k : Nat) : le? none k = false := rfl

theorem le?_map_succ (m : Option Nat) (k : Nat) : le? (m.map (· + 1)) (k + 1) = le? m k := by
  cases m <;> simp [le?]

theorem le?_map_succ_or (m : Option Nat) (k : Nat) :
    (le? (m.map (· + 1)) k || le? m k) = le? m k := by
  cases m with
  | none => rfl
  | some j =>
    simp only [Option.map_some, le?, Bool.or_eq_right_iff_imp, decide_eq_true_eq]
    omega

theorem le?_optMin (x y : Option Nat) (k : Nat) : le? (optMin x y) k = (le? x k || le? y k) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => simp [optMin, le?]
    | some b =>
      simp only [optMin, le?]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

theorem le?_optMaxAll (x y : Option Nat) (k : Nat) :
    le? (optMaxAll x y) k = (le? x k && le? y k) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => simp [optMaxAll, le?]
    | some b =>
      simp only [optMaxAll, le?]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega

theorem foldl_step (ts : List Rules.Position) (m M : Option Nat) :
    ts.foldl step (m, M) =
      (ts.foldl (fun acc t => optMin (llev t) acc) m, ts.foldl (fun acc t => optMaxAll (wlev t) acc) M) := by
  induction ts generalizing m M with
  | nil => rfl
  | cons t ts ih => exact ih _ _

theorem le?_foldl_min (ts : List Rules.Position) (acc : Option Nat) (k : Nat) :
    le? (ts.foldl (fun acc t => optMin (llev t) acc) acc) k =
      (le? acc k || ts.any fun t => le? (llev t) k) := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, le?_optMin]
    cases le? (llev t) k <;> cases le? acc k <;> simp

theorem le?_foldl_max (ts : List Rules.Position) (acc : Option Nat) (k : Nat) :
    le? (ts.foldl (fun acc t => optMaxAll (wlev t) acc) acc) k =
      (le? acc k && ts.all fun t => le? (wlev t) k) := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.all_cons]
    rw [ih, le?_optMaxAll]
    cases le? (wlev t) k <;> cases le? acc k <;> simp

theorem wlev_dead {s : Rules.Position} (dead : Rules.winner s ≠ none) : wlev s = none := by
  simp [wlev, dead]

theorem llev_dead {s : Rules.Position} (dead : Rules.winner s ≠ none) : llev s = none := by
  simp [llev, dead]

theorem levels_dead {s : Rules.Position} (dead : Rules.winner s ≠ none) :
    ∀ k, wle k s = false ∧ lle k s = false
  | 0 => by simp [wle, lle, dead]
  | k + 1 => by
    have ih := levels_dead dead k
    simp [wle, lle, ih.1, ih.2, dead]

/-- What the check says at a live position. -/
theorem check_facts {s : Rules.Position} (checked : checkPos s = true) :
    wlev s = expectedW s ((Rules.successors s).foldl (fun acc t => optMin (llev t) acc) none) ∧
    llev s = expectedL s ((Rules.successors s).foldl (fun acc t => optMaxAll (wlev t) acc) (some 0)) := by
  unfold checkPos agg at checked
  rw [foldl_step] at checked
  simpa only [Bool.and_eq_true, beq_iff_eq] using checked

theorem corr (cert : ∀ s : Rules.Position, Rules.winner s = none → checkPos s = true) :
    ∀ k (s : Rules.Position), wle k s = le? (wlev s) k ∧ lle k s = le? (llev s) k := by
  intro k
  induction k with
  | zero =>
    intro s
    by_cases live : Rules.winner s = none
    · obtain ⟨hw, hl⟩ := check_facts (cert s live)
      constructor
      · rw [hw]
        unfold expectedW
        cases h : wle 0 s
        · cases (Rules.successors s).foldl (fun acc t => optMin (llev t) acc) none <;> simp [le?]
        · simp [le?]
      · rw [hl]
        unfold expectedL
        cases h : lle 0 s
        · cases (Rules.successors s).foldl (fun acc t => optMaxAll (wlev t) acc) (some 0) <;> simp [le?]
        · simp [le?]
    · rw [(levels_dead live 0).1, (levels_dead live 0).2, wlev_dead live, llev_dead live]
      exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s
    by_cases live : Rules.winner s = none
    · obtain ⟨hw, hl⟩ := check_facts (cert s live)
      have any_eq : (Rules.successors s).any (lle k) = (Rules.successors s).any fun t => le? (llev t) k := by
        congr 1
        funext t
        exact (ih t).2
      have all_eq : (Rules.successors s).all (wle k) = (Rules.successors s).all fun t => le? (wlev t) k := by
        congr 1
        funext t
        exact (ih t).1
      have liveB : (Rules.winner s == none) = true := by simp [live]
      constructor
      · have unfoldW : wle (k + 1) s = (wle k s || (Rules.successors s).any (lle k)) := by
          simp only [wle, liveB, Bool.true_and]
        rw [unfoldW, (ih s).1, any_eq]
        have min_eq := le?_foldl_min (Rules.successors s) none k
        rw [le?_none, Bool.false_or] at min_eq
        rw [← min_eq, hw]
        unfold expectedW
        cases wle 0 s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [le?_map_succ, le?_map_succ_or]
        · simp [le?]
      · have unfoldL : lle (k + 1) s = (lle k s || (Rules.successors s).all (wle k)) := by
          simp only [lle, liveB, Bool.true_and]
        rw [unfoldL, (ih s).2, all_eq]
        have max_eq := le?_foldl_max (Rules.successors s) (some 0) k
        rw [show le? (some 0) k = true by simp [le?], Bool.true_and] at max_eq
        rw [← max_eq, hl]
        unfold expectedL
        cases lle 0 s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [le?_map_succ, le?_map_succ_or]
        · simp [le?]
    · rw [(levels_dead live (k + 1)).1, (levels_dead live (k + 1)).2, wlev_dead live, llev_dead live]
      exact ⟨rfl, rfl⟩

end Abalone.LevelCheck
