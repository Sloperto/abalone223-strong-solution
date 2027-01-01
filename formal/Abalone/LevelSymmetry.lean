import Abalone.BoardImages

/-!
# The level check is symmetric

The one-step level check `LevelCheck.checkPos` folds the successors' levels
into a minimum of L levels and a maximum of W levels (`agg`), and compares the
table at the position with the result and with the base levels `wle 0`, `lle 0`.
The two folds depend only on the set of values they see (`minFold_congr`,
`maxFold_congr`), and the successors of an image are the images of the
successors (`BoardImages`). So if the level table and the base predicates are
invariant under the eight images (`KeyInv`, obtained from orbit checks at
representatives), the check has the same value at a position and at each image
(`checkPos_pos`, `checkPos_swap`). No family theorem of the level or distance
certificate is used here.
-/

namespace Abalone.LevelSymmetry
open AbstractGame Abalone.LevelCheck Abalone.BoardImages Abalone.StructuralWin

/-! ## What the representative certificate checks -/

/-- The occupancy part of `wle 0` and `lle 0`; no successors are generated. -/
def base0 (b : Board) : Bool := RMemory.immediate b || CenterWin.Owns b.turn b

def baseL0 (b : Board) : Bool := CenterWin.Owns b.turn.other b && !RMemory.immediate b

def keyL (b : Board) : Nat × Bool × Bool := (code b, base0 b, baseL0 b)

def repCheckL (b : Board) : Bool :=
  !Rules.liveBoard b || (!canonical8 b || (orbitConst keyL b && LevelCheck.checkBoard b))

def repFamilyL (black : CellSet) : Bool := (candidates black).all repCheckL

def KeyInv : Prop :=
  ∀ b : Board, Rules.liveBoard b = true → ∀ (f : Frame4) (c : Bool), keyL (img f c b) = keyL b

theorem img_false (f : Frame4) (b : Board) : img f false b = transform f b := rfl

theorem img_swap (b : Board) : img .I true b = b.swapColors := by simp [img]

theorem codeSym_of (k : KeyInv) : CodeSym := fun b live f => by
  have h := k b live f false
  rw [img_false] at h
  exact congrArg Prod.fst h

theorem codeSwap_of (k : KeyInv) : CodeSwap := fun b live => by
  have h := k b live .I true
  rw [img_swap] at h
  exact congrArg Prod.fst h

/-! ## Base levels -/

theorem wle_zero (s : Rules.Position) : wle 0 s = ((Rules.winner s == none) && base0 s.val) := by
  simp only [wle, base0]

theorem lle_zero (s : Rules.Position) : lle 0 s = ((Rules.winner s == none) && baseL0 s.val) := by
  simp only [lle, baseL0, Bool.and_assoc]

theorem wle0_pos (k : KeyInv) (f : Frame4) (s : Rules.Position) :
    wle 0 (BoardSymmetry.pos f s) = wle 0 s := by
  rw [wle_zero, wle_zero, winner_pos]
  by_cases hw : Rules.winner s = none
  · have h := k s.val (Rules.live_of_no_winner s hw) f false
    rw [img_false] at h
    have : base0 (BoardSymmetry.pos f s).val = base0 s.val := congrArg (fun p => p.2.1) h
    rw [this]
  · have e1 : (Rules.winner s == none) = false := by
      cases h : Rules.winner s with
      | none => exact absurd h hw
      | some _ => rfl
    rw [e1]; rfl

theorem lle0_pos (k : KeyInv) (f : Frame4) (s : Rules.Position) :
    lle 0 (BoardSymmetry.pos f s) = lle 0 s := by
  rw [lle_zero, lle_zero, winner_pos]
  by_cases hw : Rules.winner s = none
  · have h := k s.val (Rules.live_of_no_winner s hw) f false
    rw [img_false] at h
    have : baseL0 (BoardSymmetry.pos f s).val = baseL0 s.val := congrArg (fun p => p.2.2) h
    rw [this]
  · have e1 : (Rules.winner s == none) = false := by
      cases h : Rules.winner s with
      | none => exact absurd h hw
      | some _ => rfl
    rw [e1]; rfl

theorem wle0_swap (k : KeyInv) (s : Rules.Position) : wle 0 (ColorSwap.swap s) = wle 0 s := by
  rw [wle_zero, wle_zero]
  by_cases hw : Rules.winner s = none
  · have h := k s.val (Rules.live_of_no_winner s hw) .I true
    rw [img_swap] at h
    have : base0 (ColorSwap.swap s).val = base0 s.val := congrArg (fun p => p.2.1) h
    rw [this, (winner_swap_none s).mpr hw, hw]
  · have hw' : ¬ Rules.winner (ColorSwap.swap s) = none := fun h => hw ((winner_swap_none s).mp h)
    have e1 : (Rules.winner s == none) = false := by
      cases h : Rules.winner s with
      | none => exact absurd h hw
      | some _ => rfl
    have e2 : (Rules.winner (ColorSwap.swap s) == none) = false := by
      cases h : Rules.winner (ColorSwap.swap s) with
      | none => exact absurd h hw'
      | some _ => rfl
    rw [e1, e2]; rfl

theorem lle0_swap (k : KeyInv) (s : Rules.Position) : lle 0 (ColorSwap.swap s) = lle 0 s := by
  rw [lle_zero, lle_zero]
  by_cases hw : Rules.winner s = none
  · have h := k s.val (Rules.live_of_no_winner s hw) .I true
    rw [img_swap] at h
    have : baseL0 (ColorSwap.swap s).val = baseL0 s.val := congrArg (fun p => p.2.2) h
    rw [this, (winner_swap_none s).mpr hw, hw]
  · have hw' : ¬ Rules.winner (ColorSwap.swap s) = none := fun h => hw ((winner_swap_none s).mp h)
    have e1 : (Rules.winner s == none) = false := by
      cases h : Rules.winner s with
      | none => exact absurd h hw
      | some _ => rfl
    have e2 : (Rules.winner (ColorSwap.swap s) == none) = false := by
      cases h : Rules.winner (ColorSwap.swap s) with
      | none => exact absurd h hw'
      | some _ => rfl
    rw [e1, e2]; rfl

/-! ## The folds depend only on the set of values -/

theorem minFold_spec {α : Type} (g : α → Option Nat) : ∀ (L : List α) (acc : Option Nat),
    ((L.foldl (fun m t => optMin (g t) m) acc = none ↔ acc = none ∧ ∀ t ∈ L, g t = none) ∧
     ∀ k, L.foldl (fun m t => optMin (g t) m) acc = some k →
       (acc = some k ∨ ∃ t ∈ L, g t = some k) ∧
       (∀ j, acc = some j → k ≤ j) ∧ ∀ t ∈ L, ∀ j, g t = some j → k ≤ j)
  | [], acc => by
      refine ⟨by simp, fun k h => ?_⟩
      simp only [List.foldl_nil] at h
      subst h
      simp
  | t :: L, acc => by
      obtain ⟨hnone, hsome⟩ := minFold_spec g L (optMin (g t) acc)
      simp only [List.foldl_cons]
      refine ⟨?_, fun k h => ?_⟩
      · rw [hnone]
        cases hg : g t <;> cases acc <;> simp [optMin, hg]
      · obtain ⟨attain, lower_acc, lower⟩ := hsome k h
        cases hg : g t with
        | none =>
          cases acc with
          | none =>
            simp only [optMin, hg] at attain lower_acc
            rcases attain with h' | ⟨u, hu, gu⟩
            · cases h'
            · exact ⟨Or.inr ⟨u, List.mem_cons_of_mem _ hu, gu⟩, by simp,
                fun u hu j gu => by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · rw [hg] at gu; cases gu
                  · exact lower u hu j gu⟩
          | some a =>
            simp only [optMin, hg] at attain lower_acc
            refine ⟨?_, lower_acc, fun u hu j gu => ?_⟩
            · rcases attain with h' | ⟨u, hu, gu⟩
              · exact Or.inl h'
              · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, gu⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · rw [hg] at gu; cases gu
              · exact lower u hu j gu
        | some x =>
          cases acc with
          | none =>
            simp only [optMin, hg] at attain lower_acc
            refine ⟨?_, by simp, fun u hu j gu => ?_⟩
            · rcases attain with h' | ⟨u, hu, gu⟩
              · exact Or.inr ⟨t, List.mem_cons_self .., by rw [hg, h']⟩
              · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, gu⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · rw [hg] at gu; cases gu; exact lower_acc _ rfl
              · exact lower u hu j gu
          | some a =>
            simp only [optMin, hg] at attain lower_acc
            have hmin := lower_acc _ rfl
            refine ⟨?_, fun j hj => ?_, fun u hu j gu => ?_⟩
            · rcases attain with h' | ⟨u, hu, gu⟩
              · cases h'
                by_cases hxa : x ≤ a
                · exact Or.inr ⟨t, List.mem_cons_self .., by rw [hg, Nat.min_eq_left hxa]⟩
                · exact Or.inl (by rw [Nat.min_eq_right (by omega)])
              · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, gu⟩
            · cases hj; omega
            · rcases List.mem_cons.mp hu with rfl | hu
              · rw [hg] at gu; cases gu; omega
              · exact lower u hu j gu

theorem minFold_congr {α β : Type} (g1 : α → Option Nat) (g2 : β → Option Nat)
    (L1 : List α) (L2 : List β) (V : ∀ o, (∃ t ∈ L1, g1 t = o) ↔ (∃ u ∈ L2, g2 u = o)) :
    L1.foldl (fun m t => optMin (g1 t) m) none = L2.foldl (fun m t => optMin (g2 t) m) none := by
  obtain ⟨n1, s1⟩ := minFold_spec g1 L1 none
  obtain ⟨n2, s2⟩ := minFold_spec g2 L2 none
  cases r1 : L1.foldl (fun m t => optMin (g1 t) m) none with
  | none =>
    have all1 := (n1.mp r1).2
    symm
    apply n2.mpr
    refine ⟨rfl, fun u hu => ?_⟩
    obtain ⟨t, ht, gt⟩ := (V (g2 u)).mpr ⟨u, hu, rfl⟩
    rw [← gt]; exact all1 t ht
  | some k1 =>
    obtain ⟨att1, _, low1⟩ := s1 k1 r1
    obtain ⟨t1, ht1, gt1⟩ := att1.resolve_left (by simp)
    obtain ⟨u1, hu1, gu1⟩ := (V (some k1)).mp ⟨t1, ht1, gt1⟩
    cases r2 : L2.foldl (fun m t => optMin (g2 t) m) none with
    | none =>
      have := (n2.mp r2).2 u1 hu1
      rw [gu1] at this; cases this
    | some k2 =>
      obtain ⟨att2, _, low2⟩ := s2 k2 r2
      obtain ⟨u2, hu2, gu2⟩ := att2.resolve_left (by simp)
      obtain ⟨t2, ht2, gt2⟩ := (V (some k2)).mpr ⟨u2, hu2, gu2⟩
      have a := low2 u1 hu1 k1 gu1
      have b := low1 t2 ht2 k2 gt2
      rw [Nat.le_antisymm b a]

theorem maxFold_spec {α : Type} (g : α → Option Nat) : ∀ (L : List α) (acc : Option Nat),
    ((L.foldl (fun M t => optMaxAll (g t) M) acc = none ↔ acc = none ∨ ∃ t ∈ L, g t = none) ∧
     ∀ k, L.foldl (fun M t => optMaxAll (g t) M) acc = some k →
       ∃ a, acc = some a ∧ a ≤ k ∧ (∀ t ∈ L, ∀ j, g t = some j → j ≤ k) ∧
         (k = a ∨ ∃ t ∈ L, g t = some k))
  | [], acc => by
      refine ⟨by simp, fun k h => ?_⟩
      simp only [List.foldl_nil] at h
      subst h
      exact ⟨k, rfl, Nat.le_refl k, by simp, Or.inl rfl⟩
  | t :: L, acc => by
      obtain ⟨hnone, hsome⟩ := maxFold_spec g L (optMaxAll (g t) acc)
      simp only [List.foldl_cons]
      refine ⟨?_, fun k h => ?_⟩
      · rw [hnone]
        cases hg : g t <;> cases acc <;> simp [optMaxAll, hg]
      · obtain ⟨a', hacc, ha, upper, attain⟩ := hsome k h
        cases hg : g t with
        | none => simp [optMaxAll, hg] at hacc
        | some x =>
          cases acc with
          | none => simp [optMaxAll, hg] at hacc
          | some a =>
            simp only [optMaxAll, hg, Option.some.injEq] at hacc
            subst hacc
            refine ⟨a, rfl, by omega, fun u hu j gu => ?_, ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · rw [hg] at gu; cases gu; omega
              · exact upper u hu j gu
            · rcases attain with h' | ⟨u, hu, gu⟩
              · by_cases hxa : x ≤ a
                · exact Or.inl (by rw [h', Nat.max_eq_right hxa])
                · exact Or.inr ⟨t, List.mem_cons_self .., by rw [hg, h', Nat.max_eq_left (by omega)]⟩
              · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, gu⟩

theorem maxFold_congr {α β : Type} (g1 : α → Option Nat) (g2 : β → Option Nat)
    (L1 : List α) (L2 : List β) (V : ∀ o, (∃ t ∈ L1, g1 t = o) ↔ (∃ u ∈ L2, g2 u = o)) :
    L1.foldl (fun M t => optMaxAll (g1 t) M) (some 0) =
      L2.foldl (fun M t => optMaxAll (g2 t) M) (some 0) := by
  obtain ⟨n1, s1⟩ := maxFold_spec g1 L1 (some 0)
  obtain ⟨n2, s2⟩ := maxFold_spec g2 L2 (some 0)
  cases r1 : L1.foldl (fun M t => optMaxAll (g1 t) M) (some 0) with
  | none =>
    obtain ⟨t, ht, gt⟩ := (n1.mp r1).resolve_left (by simp)
    obtain ⟨u, hu, gu⟩ := (V none).mp ⟨t, ht, gt⟩
    symm; exact n2.mpr (Or.inr ⟨u, hu, gu⟩)
  | some k1 =>
    cases r2 : L2.foldl (fun M t => optMaxAll (g2 t) M) (some 0) with
    | none =>
      obtain ⟨u, hu, gu⟩ := (n2.mp r2).resolve_left (by simp)
      obtain ⟨t, ht, gt⟩ := (V none).mpr ⟨u, hu, gu⟩
      have := n1.mpr (Or.inr ⟨t, ht, gt⟩)
      rw [r1] at this; cases this
    | some k2 =>
      obtain ⟨a1, ha1, _, up1, att1⟩ := s1 k1 r1
      obtain ⟨a2, ha2, _, up2, att2⟩ := s2 k2 r2
      cases ha1; cases ha2
      have le12 : k1 ≤ k2 := by
        rcases att1 with h | ⟨t, ht, gt⟩
        · omega
        · obtain ⟨u, hu, gu⟩ := (V (some k1)).mp ⟨t, ht, gt⟩
          exact up2 u hu k1 gu
      have le21 : k2 ≤ k1 := by
        rcases att2 with h | ⟨u, hu, gu⟩
        · omega
        · obtain ⟨t, ht, gt⟩ := (V (some k2)).mpr ⟨u, hu, gu⟩
          exact up1 t ht k2 gt
      rw [Nat.le_antisymm le12 le21]

theorem agg_split : ∀ (L : List Rules.Position) (m M : Option Nat),
    L.foldl step (m, M) =
      (L.foldl (fun m t => optMin (llev t) m) m, L.foldl (fun M t => optMaxAll (wlev t) M) M)
  | [], m, M => rfl
  | t :: L, m, M => by
      simp only [List.foldl_cons, step]
      exact agg_split L _ _

theorem agg_eq (L : List Rules.Position) :
    agg L = (L.foldl (fun m t => optMin (llev t) m) none, L.foldl (fun M t => optMaxAll (wlev t) M) (some 0)) :=
  agg_split L none (some 0)

/-! ## The check at an image -/

theorem values_pos {g : Rules.Position → Option Nat} (f : Frame4)
    (inv : ∀ t, g (BoardSymmetry.pos f t) = g t) {s : Rules.Position} (live : Rules.winner s = none) :
    ∀ o, (∃ t ∈ Rules.successors (BoardSymmetry.pos f s), g t = o) ↔
      (∃ u ∈ Rules.successors s, g u = o) := by
  intro o
  constructor
  · rintro ⟨t, ht, gt⟩
    exact ⟨BoardSymmetry.pos f t, (mem_successors_pos f live t).mp ht, by rw [inv]; exact gt⟩
  · rintro ⟨u, hu, gu⟩
    refine ⟨BoardSymmetry.pos f u, (mem_successors_pos f live _).mpr (by rw [pos_pos]; exact hu), ?_⟩
    rw [inv]; exact gu

theorem values_swap {g : Rules.Position → Option Nat}
    (inv : ∀ t, g (ColorSwap.swap t) = g t) {s : Rules.Position} (live : Rules.winner s = none) :
    ∀ o, (∃ t ∈ Rules.successors (ColorSwap.swap s), g t = o) ↔
      (∃ u ∈ Rules.successors s, g u = o) := by
  intro o
  constructor
  · rintro ⟨t, ht, gt⟩
    exact ⟨ColorSwap.swap t, (mem_successors_swap live t).mp ht, by rw [inv]; exact gt⟩
  · rintro ⟨u, hu, gu⟩
    refine ⟨ColorSwap.swap u, (mem_successors_swap live _).mpr
      (by rw [ColorSwap.swap_involution]; exact hu), ?_⟩
    rw [inv]; exact gu

/-- The one-step level check has the same value at a live position and its board image. -/
theorem checkPos_pos (k : KeyInv) (f : Frame4) (s : Rules.Position) (live : Rules.winner s = none) :
    LevelCheck.checkPos (BoardSymmetry.pos f s) = LevelCheck.checkPos s := by
  have sym := codeSym_of k
  have hagg : agg (Rules.successors (BoardSymmetry.pos f s)) = agg (Rules.successors s) := by
    rw [agg_eq, agg_eq,
      minFold_congr _ _ _ _ (values_pos f (llev_pos sym f) live),
      maxFold_congr _ _ _ _ (values_pos f (wlev_pos sym f) live)]
  unfold LevelCheck.checkPos
  rw [hagg]
  generalize agg (Rules.successors s) = p
  rcases p with ⟨m, M⟩
  simp only [expectedW, expectedL, wlev_pos sym, llev_pos sym, wle0_pos k, lle0_pos k]

/-- The one-step level check has the same value at a live position and its color swap. -/
theorem checkPos_swap (k : KeyInv) (s : Rules.Position) (live : Rules.winner s = none) :
    LevelCheck.checkPos (ColorSwap.swap s) = LevelCheck.checkPos s := by
  have tsw := codeSwap_of k
  have hagg : agg (Rules.successors (ColorSwap.swap s)) = agg (Rules.successors s) := by
    rw [agg_eq, agg_eq,
      minFold_congr _ _ _ _ (values_swap (llev_swap tsw) live),
      maxFold_congr _ _ _ _ (values_swap (wlev_swap tsw) live)]
  unfold LevelCheck.checkPos
  rw [hagg]
  generalize agg (Rules.successors s) = p
  rcases p with ⟨m, M⟩
  simp only [expectedW, expectedL, wlev_swap tsw, llev_swap tsw, wle0_swap k, lle0_swap k]

end Abalone.LevelSymmetry
