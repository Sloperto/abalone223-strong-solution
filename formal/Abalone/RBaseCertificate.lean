import Abalone.RBaseGeometry

/-! One-step safety certificates only. The 120 Black triples and 120 Gray
triples (both turns) cover every live board syntactically. Invalid overlaps
and nonadmitted boards are rejected before local move checking. No outcome
labels, fixed-point computation, or R nonloss theorem are imported. -/
namespace Abalone.RFoundation
open AbstractGame Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

private def braceBlack10 (bm gm : Nat) : Bool :=
  (bm == 25 && gm != 38) || (bm == 28 && gm != 98) ||
  (bm == 41 && !(gm &&& 16 != 0 && (gm &&& 130 != 0)))

private theorem braceBlack_eq (s : Board) :
    braceBlack s = braceBlack10 s.black.encode s.gray.encode := by
  unfold braceBlack braceBlack10 RMemory.hasAny
  simp only [XFoundation.Fast10.exactCells_eq, ← XFoundation.Fast10.and_mask_ne_zero]
  have h1 : XFoundation.Fast10.cellsMask [a,d,e] = 25 := by decide
  have h2 : XFoundation.Fast10.cellsMask [b,c,f] = 38 := by decide
  have h3 : XFoundation.Fast10.cellsMask [c,d,e] = 28 := by decide
  have h4 : XFoundation.Fast10.cellsMask [b,f,g] = 98 := by decide
  have h5 : XFoundation.Fast10.cellsMask [a,d,f] = 41 := by decide
  have h6 : XFoundation.Fast10.cellsMask [b,h] = 130 := by decide
  have he : s.gray.has e = (s.gray.encode &&& 16 != 0) := by
    simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq s.gray e
  rw [h1, h2, h3, h4, h5, h6, he]
  rfl

private def cycleBlack10 (bm gm : Nat) : Bool :=
  (bm == 97 && gm == 152) || (bm == 769 && gm == 26) ||
  (bm == 21 && (gm == 104 || gm == 42 || gm == 672)) ||
  (bm == 19 && gm == 552)

private theorem cycleBlack_eq (s : Board) :
    cycleBlack s = cycleBlack10 s.black.encode s.gray.encode := by
  unfold cycleBlack cycleBlack10
  simp only [XFoundation.Fast10.exactCells_eq]
  have h1 : XFoundation.Fast10.cellsMask [a,f,g] = 97 := by decide
  have h2 : XFoundation.Fast10.cellsMask [d,e,h] = 152 := by decide
  have h3 : XFoundation.Fast10.cellsMask [a,i,j] = 769 := by decide
  have h4 : XFoundation.Fast10.cellsMask [b,d,e] = 26 := by decide
  have h5 : XFoundation.Fast10.cellsMask [a,c,e] = 21 := by decide
  have h6 : XFoundation.Fast10.cellsMask [d,f,g] = 104 := by decide
  have h7 : XFoundation.Fast10.cellsMask [b,d,f] = 42 := by decide
  have h8 : XFoundation.Fast10.cellsMask [f,h,j] = 672 := by decide
  have h9 : XFoundation.Fast10.cellsMask [a,b,e] = 19 := by decide
  have h10 : XFoundation.Fast10.cellsMask [d,f,j] = 552 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private def anchor10 (bm gm : Nat) : Bool :=
  (bm == 769 && gm == 152) || (bm == 97 && gm == 26) ||
  (bm == 769 && gm == 146) || (bm == 21 && gm == 552) ||
  (bm == 19 && gm == 104)

private theorem anchor_eq (s : Board) :
    RMemory.anchor s = anchor10 s.black.encode s.gray.encode := by
  unfold RMemory.anchor anchor10
  simp only [XFoundation.Fast10.exactCells_eq]
  have h1 : XFoundation.Fast10.cellsMask [a,i,j] = 769 := by decide
  have h2 : XFoundation.Fast10.cellsMask [d,e,h] = 152 := by decide
  have h3 : XFoundation.Fast10.cellsMask [a,f,g] = 97 := by decide
  have h4 : XFoundation.Fast10.cellsMask [b,d,e] = 26 := by decide
  have h5 : XFoundation.Fast10.cellsMask [b,e,h] = 146 := by decide
  have h6 : XFoundation.Fast10.cellsMask [a,c,e] = 21 := by decide
  have h7 : XFoundation.Fast10.cellsMask [d,f,j] = 552 := by decide
  have h8 : XFoundation.Fast10.cellsMask [a,b,e] = 19 := by decide
  have h9 : XFoundation.Fast10.cellsMask [d,f,g] = 104 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private def localFrame10 (bm gm : Nat) (tu : Player) : Bool :=
  if tu == .first then braceBlack10 bm gm || cycleBlack10 bm gm else anchor10 bm gm

private theorem localFrame_eq (s : Board) :
    localFrame s = localFrame10 s.black.encode s.gray.encode s.turn := by
  unfold localFrame localFrame10
  rw [braceBlack_eq, cycleBlack_eq, anchor_eq]

private def cornerTarget10 (bm gm : Nat) : Bool :=
  Frame4.all.any fun sym =>
    let ub := XFoundation.Fast10.transform10 sym bm
    let ug := XFoundation.Fast10.transform10 sym gm
    ub == 41 && ((ug &&& 576 == 576) || ((ug &&& 4 != 0) && !(ug &&& 16 != 0) && !(ug &&& 384 == 384)))

private theorem cornerTarget_eq (s : Board) :
    RMemory.cornerTarget s = cornerTarget10 s.black.encode s.gray.encode := by
  unfold RMemory.cornerTarget cornerTarget10 RMemory.hasAll
  apply List.any_congr rfl
  intro sym
  dsimp only [transform]
  rw [XFoundation.Fast10.exactCells_eq, ← XFoundation.Fast10.and_mask_eq_mask, ← XFoundation.Fast10.and_mask_eq_mask, XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode]
  have h1 : XFoundation.Fast10.cellsMask [a,d,f] = 41 := by decide
  have h2 : XFoundation.Fast10.cellsMask [g,j] = 576 := by decide
  have h3 : XFoundation.Fast10.cellsMask [h,i] = 384 := by decide
  have hc : (s.gray.transform sym).has c = ((XFoundation.Fast10.transform10 sym s.gray.encode) &&& 4 != 0) := by
    rw [← XFoundation.Fast10.transform_encode]; simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (s.gray.transform sym) c
  have he : (s.gray.transform sym).has e = ((XFoundation.Fast10.transform10 sym s.gray.encode) &&& 16 != 0) := by
    rw [← XFoundation.Fast10.transform_encode]; simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (s.gray.transform sym) e
  rw [h1, h2, h3, hc, he]

private def braceFrame10 (bm gm : Nat) : Option (Nat × Nat) :=
  Frame4.all.findSome? fun sym =>
    let ub := XFoundation.Fast10.transform10 sym bm
    let ug := XFoundation.Fast10.transform10 sym gm
    if ub == 25 || ub == 28 || ub == 41 then some (ub, ug) else none

private theorem braceFrame_eq (s : Board) :
    (RMemory.braceFrame s).map (fun u => (u.black.encode, u.gray.encode)) =
      braceFrame10 s.black.encode s.gray.encode := by
  unfold RMemory.braceFrame braceFrame10
  suffices ∀ (frs : List Frame4),
      (frs.findSome? fun sym =>
        let u := transform sym s
        if RMemory.exactCells u.black [a,d,e] || RMemory.exactCells u.black [c,d,e] ||
            RMemory.exactCells u.black [a,d,f] then some u else none).map
        (fun u => (u.black.encode, u.gray.encode)) =
      frs.findSome? fun sym =>
        let ub := XFoundation.Fast10.transform10 sym s.black.encode
        let ug := XFoundation.Fast10.transform10 sym s.gray.encode
        if ub == 25 || ub == 28 || ub == 41 then some (ub, ug) else none from this Frame4.all
  intro frs
  induction frs with
  | nil => rfl
  | cons fr rest ih =>
    simp only [List.findSome?_cons]
    have hc : (RMemory.exactCells (s.black.transform fr) [a,d,e] ||
        RMemory.exactCells (s.black.transform fr) [c,d,e] ||
        RMemory.exactCells (s.black.transform fr) [a,d,f]) =
        (XFoundation.Fast10.transform10 fr s.black.encode == 25 ||
         XFoundation.Fast10.transform10 fr s.black.encode == 28 ||
         XFoundation.Fast10.transform10 fr s.black.encode == 41) := by
      simp only [XFoundation.Fast10.exactCells_eq, XFoundation.Fast10.transform_encode]
      have h1 : XFoundation.Fast10.cellsMask [a,d,e] = 25 := by decide
      have h2 : XFoundation.Fast10.cellsMask [c,d,e] = 28 := by decide
      have h3 : XFoundation.Fast10.cellsMask [a,d,f] = 41 := by decide
      rw [h1, h2, h3]
    dsimp only [transform]
    by_cases hct : (RMemory.exactCells (s.black.transform fr) [a,d,e] ||
        RMemory.exactCells (s.black.transform fr) [c,d,e] ||
        RMemory.exactCells (s.black.transform fr) [a,d,f]) = true
    · have hcf : (XFoundation.Fast10.transform10 fr s.black.encode == 25 ||
          XFoundation.Fast10.transform10 fr s.black.encode == 28 ||
          XFoundation.Fast10.transform10 fr s.black.encode == 41) = true := by rw [← hc, hct]
      simp only [hct, hcf, ↓reduceIte, Option.map_some, XFoundation.Fast10.transform_encode]
    · have hcf1 : (RMemory.exactCells (s.black.transform fr) [a,d,e] ||
          RMemory.exactCells (s.black.transform fr) [c,d,e] ||
          RMemory.exactCells (s.black.transform fr) [a,d,f]) = false := by
        cases h : (RMemory.exactCells (s.black.transform fr) [a,d,e] ||
          RMemory.exactCells (s.black.transform fr) [c,d,e] ||
          RMemory.exactCells (s.black.transform fr) [a,d,f]) <;> simp_all
      have hcf2 : (XFoundation.Fast10.transform10 fr s.black.encode == 25 ||
          XFoundation.Fast10.transform10 fr s.black.encode == 28 ||
          XFoundation.Fast10.transform10 fr s.black.encode == 41) = false := by rw [← hc, hcf1]
      simp only [hcf1, hcf2, Bool.false_eq_true, ↓reduceIte]
      exact ih

private def supportedTarget10 (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.robust10 bm then true else
  match braceFrame10 bm gm with
  | none => false
  | some (ub, ug) =>
    if ub == 25 then !(ug == 98 || ug == 290 || ug == 578 || ug == 548)
    else if ub == 28 then !(ug == 97 || ug == 546 || ug == 322 || ug == 578 || ug == 770 || ug == 608)
    else cornerTarget10 ub ug

private theorem supportedTarget_eq (s : Board) :
    RMemory.supportedTarget s = supportedTarget10 s.black.encode s.gray.encode := by
  unfold RMemory.supportedTarget supportedTarget10
  rw [XFoundation.Fast10.robust_eq]
  cases XFoundation.Fast10.robust10 s.black.encode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbf := braceFrame_eq s
    cases h : RMemory.braceFrame s with
    | none =>
      rw [h] at hbf; rw [← hbf]; rfl
    | some u =>
      rw [h] at hbf
      rw [← hbf]
      simp only [Option.map_some, XFoundation.Fast10.exactCells_eq, cornerTarget_eq]
      have h1 : XFoundation.Fast10.cellsMask [a,d,e] = 25 := by decide
      have h2 : XFoundation.Fast10.cellsMask [b,f,g] = 98 := by decide
      have h3 : XFoundation.Fast10.cellsMask [b,f,i] = 290 := by decide
      have h4 : XFoundation.Fast10.cellsMask [b,g,j] = 578 := by decide
      have h5 : XFoundation.Fast10.cellsMask [c,f,j] = 548 := by decide
      have h6 : XFoundation.Fast10.cellsMask [c,d,e] = 28 := by decide
      have h7 : XFoundation.Fast10.cellsMask [a,f,g] = 97 := by decide
      have h8 : XFoundation.Fast10.cellsMask [b,f,j] = 546 := by decide
      have h9 : XFoundation.Fast10.cellsMask [b,g,i] = 322 := by decide
      have h10 : XFoundation.Fast10.cellsMask [b,i,j] = 770 := by decide
      have h11 : XFoundation.Fast10.cellsMask [f,g,j] = 608 := by decide
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · rfl

private def outerAttacks10 : List (Nat × Nat) :=
  [(3, 4), (6, 1), (384, 512), (768, 128)]

private def outerThreatMask10 (att def_ : Nat) : Nat :=
  outerAttacks10.foldl (fun acc pr =>
    if (att &&& pr.1 == pr.1) && (def_ &&& pr.2 != 0) then acc ||| pr.2 else acc) 0

private def hasCompletion10 (own opp : Nat) : Bool :=
  if XFoundation.Fast10.bothCenters10 own then false else
  let p := if own &&& 32 != 0 then XFoundation.Fast10.transform10 .L own else own
  let w := if own &&& 32 != 0 then XFoundation.Fast10.transform10 .L opp else opp
  let tm := outerThreatMask10 w p
  if !(p &&& 48 != 0) then
    !(w &&& 48 != 0) && outerAttacks10.any (fun pr => (p &&& pr.1 == pr.1) && (tm &&& (1023 ^^^ pr.1) == 0))
  else if !(w &&& 32 != 0) then
    [1, 2, 3, 6, 8, 9].any (fun idx =>
      let b := 1 <<< idx
      (p &&& b != 0) && (tm &&& (1023 ^^^ b) == 0))
  else if (p &&& 8 != 0) && !((p &&& 64 != 0) || (w &&& 64 != 0)) then
    let b' := (p &&& (1023 ^^^ 8)) ||| 32
    let w' := (w &&& (1023 ^^^ 32)) ||| 64
    outerThreatMask10 w' b' == 0
  else false

private theorem testBit_shiftLeft_one (j k : Nat) : (1 <<< j).testBit k = (j == k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : j ≤ k
  · by_cases heq : j = k
    · subst heq; simp
    · have hlt : 1 < 2 ^ (k - j) := by
        cases hsub : k - j with
        | zero => omega
        | succ m =>
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
      simp [hle, beq_false_of_ne heq, Nat.testBit_lt_two_pow hlt]
  · have hne : j ≠ k := by omega
    simp [hle, beq_false_of_ne hne]

private theorem outerThreatMask10_testBit (att def_ : CellSet) (k : Nat) :
    (outerThreatMask10 att.encode def_.encode).testBit k =
      (RMemory.outerThreats att def_).any (fun v => v.index == k) := by
  have aux : ∀ (raw : List (List Cell10 × Cell10)) (acc : Nat),
      ((raw.map fun pr => (XFoundation.Fast10.cellsMask pr.1, 1 <<< pr.2.index)).foldl (fun a pr =>
        if (att.encode &&& pr.1 == pr.1) && (def_.encode &&& pr.2 != 0) then a ||| pr.2 else a) acc).testBit k =
      (acc.testBit k || ((raw.filter fun pr => RMemory.hasAll att pr.1 && def_.has pr.2).map Prod.snd).any
        (fun v => v.index == k)) := by
    intro raw
    induction raw with
    | nil => intro acc; simp
    | cons pr rest ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, List.filter_cons]
      have hcond : ((att.encode &&& XFoundation.Fast10.cellsMask pr.1 == XFoundation.Fast10.cellsMask pr.1) &&
          (def_.encode &&& (1 <<< pr.2.index) != 0)) =
          (RMemory.hasAll att pr.1 && def_.has pr.2) := by
        unfold RMemory.hasAll
        rw [XFoundation.Fast10.and_mask_eq_mask, XFoundation.Fast10.hasCell10_eq]; rfl
      rw [hcond]
      cases hc : (RMemory.hasAll att pr.1 && def_.has pr.2) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc
      | true =>
        simp only [↓reduceIte, List.map_cons, List.any_cons]
        rw [ih, Nat.testBit_or, testBit_shiftLeft_one, Bool.or_assoc]
  have heq : outerAttacks10 = RMemory.outerAttacks.map (fun pr => (XFoundation.Fast10.cellsMask pr.1, 1 <<< pr.2.index)) := by decide
  unfold outerThreatMask10 RMemory.outerThreats
  rw [heq]
  simpa using aux RMemory.outerAttacks 0

private theorem testBit_ge_ten {n k : Nat} (hn : n < 1024) (hk : 10 ≤ k) : n.testBit k = false := by
  have hlt : n < 2 ^ k := Nat.lt_of_lt_of_le hn (by
    have h10 : 1024 = 2 ^ 10 := by decide
    rw [h10]; exact Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

private theorem testBit_1023 (k : Nat) : (1023 : Nat).testBit k = decide (k < 10) := by
  have h : (1023 : Nat) = 2 ^ 10 - 1 := by decide
  rw [h]; exact Nat.testBit_two_pow_sub_one 10 k

private theorem cell_idx_lt (x : Cell10) : x.index < 10 := by cases x <;> decide

private theorem cellsMask_testBit_contains (pair : List Cell10) (v : Cell10) :
    (XFoundation.Fast10.cellsMask pair).testBit v.index = pair.contains v := by
  have aux : ∀ (l : List Cell10) (acc : Nat),
      (l.foldl (fun a x => a ||| (1 <<< x.index)) acc).testBit v.index =
        (acc.testBit v.index || l.contains v) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons, ih, List.contains_cons, Nat.testBit_or, testBit_shiftLeft_one, Bool.or_assoc]
      congr 1
      cases y <;> cases v <;> rfl
  simpa [XFoundation.Fast10.cellsMask] using aux pair 0

private theorem outerThreatMask10_subset (att def_ : CellSet) (pair : List Cell10) :
    (outerThreatMask10 att.encode def_.encode &&& (1023 ^^^ XFoundation.Fast10.cellsMask pair) == 0) =
      (RMemory.outerThreats att def_).all (fun v => pair.contains v) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.all_eq_true]
  constructor
  · intro hz v hv
    have hb := congrArg (fun n => n.testBit v.index) hz
    rw [Nat.testBit_and, outerThreatMask10_testBit, Nat.testBit_xor, testBit_1023,
        cellsMask_testBit_contains, Nat.zero_testBit] at hb
    have hany : (RMemory.outerThreats att def_).any (fun y => y.index == v.index) = true :=
      List.any_eq_true.mpr ⟨v, hv, beq_self_eq_true _⟩
    rw [hany] at hb
    simpa [cell_idx_lt v] using hb
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, outerThreatMask10_testBit, Nat.testBit_xor, testBit_1023, Nat.zero_testBit]
    cases ha : (RMemory.outerThreats att def_).any (fun y => y.index == k)
    · simp
    · obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp ha
      rw [beq_iff_eq] at hyk
      subst hyk
      rw [cellsMask_testBit_contains, hall y hy]
      simp [cell_idx_lt y]

private theorem outerThreatMask10_eq_zero (att def_ : CellSet) :
    (outerThreatMask10 att.encode def_.encode == 0) = (RMemory.outerThreats att def_).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro hz
    cases ht : RMemory.outerThreats att def_ with
    | nil => rfl
    | cons v vs =>
      have hb := congrArg (fun n => n.testBit v.index) hz
      rw [outerThreatMask10_testBit, ht, Nat.zero_testBit] at hb
      simp [List.any_cons] at hb
  · intro he
    have hnil : RMemory.outerThreats att def_ = [] := by
      cases ht : RMemory.outerThreats att def_ <;> simp [ht] at he ⊢
    apply Nat.eq_of_testBit_eq
    intro k
    rw [outerThreatMask10_testBit, hnil, Nat.zero_testBit]
    rfl

private theorem filter_cell_encode (cs : CellSet) (rm add : Cell10) :
    (CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => cs.has v && v != rm) ++ [add])).encode =
      (cs.encode &&& (1023 ^^^ (1 <<< rm.index))) ||| (1 <<< add.index) := by
  have hrep : CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => cs.has v && v != rm) ++ [add]) =
      Rules.replace cs [rm] [add] := by
    apply CellSet.encode_injective
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 10
    · have : ∃ x : Cell10, x.index = k := by
        match k, hk with
        | 0, _ => exact ⟨a, rfl⟩ | 1, _ => exact ⟨b, rfl⟩ | 2, _ => exact ⟨c, rfl⟩
        | 3, _ => exact ⟨d, rfl⟩ | 4, _ => exact ⟨e, rfl⟩ | 5, _ => exact ⟨f, rfl⟩
        | 6, _ => exact ⟨g, rfl⟩ | 7, _ => exact ⟨h, rfl⟩ | 8, _ => exact ⟨i, rfl⟩
        | 9, _ => exact ⟨j, rfl⟩
      obtain ⟨x, rfl⟩ := this
      rw [XFoundation.Fast10.testBit_encode, XFoundation.Fast10.testBit_encode, CellSet.ofList, CellSet.has_ofFunction, Rules.replace, CellSet.has_ofFunction]
      cases x <;> cases rm <;> cases add <;> simp
    · rw [testBit_ge_ten (CellSet.encode_lt _) (by omega), testBit_ge_ten (CellSet.encode_lt _) (by omega)]
  rw [hrep, XFoundation.Fast10.replace_encode]
  unfold XFoundation.Fast10.replace10
  have h1 : XFoundation.Fast10.cellsMask [rm] = 1 <<< rm.index := by simp [XFoundation.Fast10.cellsMask]
  have h2 : XFoundation.Fast10.cellsMask [add] = 1 <<< add.index := by simp [XFoundation.Fast10.cellsMask]
  rw [h1, h2]

private theorem hasCompletion_eq (s : Board) :
    RMemory.hasCompletion s = hasCompletion10 (RMemory.own s).encode (RMemory.other s).encode := by
  unfold RMemory.hasCompletion hasCompletion10
  rw [XFoundation.Fast10.bothCenters_eq]
  cases XFoundation.Fast10.bothCenters10 (RMemory.own s).encode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hf : (RMemory.own s).has f = ((RMemory.own s).encode &&& 32 != 0) := by
      simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (RMemory.own s) f
    rw [hf]
    let u := if (RMemory.own s).encode &&& 32 != 0 then transform .L s else s
    have hpu : (RMemory.own u).encode =
        if (RMemory.own s).encode &&& 32 != 0 then XFoundation.Fast10.transform10 .L (RMemory.own s).encode else (RMemory.own s).encode := by
      dsimp only [u]; cases ((RMemory.own s).encode &&& 32 != 0) with
      | false => rfl
      | true => rcases s with ⟨bl, gr, tu⟩; cases tu <;> simp [RMemory.own, transform, XFoundation.Fast10.transform_encode]
    have hwu : (RMemory.other u).encode =
        if (RMemory.own s).encode &&& 32 != 0 then XFoundation.Fast10.transform10 .L (RMemory.other s).encode else (RMemory.other s).encode := by
      dsimp only [u]; cases ((RMemory.own s).encode &&& 32 != 0) with
      | false => rfl
      | true => rcases s with ⟨bl, gr, tu⟩; cases tu <;> simp [RMemory.other, transform, XFoundation.Fast10.transform_encode]
    change (if !RMemory.hasAny (RMemory.own u) [e,f] then _ else _) = _
    rw [← hpu, ← hwu]
    unfold RMemory.hasAny
    rw [← XFoundation.Fast10.and_mask_ne_zero (RMemory.own u) [e,f], ← XFoundation.Fast10.and_mask_ne_zero (RMemory.other u) [e,f]]
    have hef : XFoundation.Fast10.cellsMask [e,f] = 48 := by decide
    rw [hef]
    have hwf : (RMemory.other u).has f = ((RMemory.other u).encode &&& 32 != 0) := by
      simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (RMemory.other u) f
    have hpd : (RMemory.own u).has d = ((RMemory.own u).encode &&& 8 != 0) := by
      simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (RMemory.own u) d
    have hpg : (RMemory.own u).has g = ((RMemory.own u).encode &&& 64 != 0) := by
      simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (RMemory.own u) g
    have hwg : (RMemory.other u).has g = ((RMemory.other u).encode &&& 64 != 0) := by
      simpa [XFoundation.Fast10.hasCell10, Cell10.index] using XFoundation.Fast10.hasCell10_eq (RMemory.other u) g
    rw [hwf, hpd, hpg, hwg]
    have hsub_gen (u : Board) :
        ([b,c,d,g,i,j].any fun refill => (RMemory.own u).has refill && (RMemory.outerThreats (RMemory.other u) (RMemory.own u)).all (fun v => v == refill)) =
        ([1, 2, 3, 6, 8, 9].any fun idx =>
          (RMemory.own u).encode &&& (1 <<< idx) != 0 &&
          outerThreatMask10 (RMemory.other u).encode (RMemory.own u).encode &&& (1023 ^^^ (1 <<< idx)) == 0) := by
      have hidx : ([1, 2, 3, 6, 8, 9] : List Nat) = ([b,c,d,g,i,j] : List Cell10).map Cell10.index := by decide
      rw [hidx, List.any_map]
      apply List.any_congr rfl
      intro r
      have hsub := outerThreatMask10_subset (RMemory.other u) (RMemory.own u) [r]
      have hcm : XFoundation.Fast10.cellsMask [r] = 1 <<< r.index := by simp [XFoundation.Fast10.cellsMask]
      rw [hcm] at hsub
      change ((RMemory.own u).has r && _) = ((RMemory.own u).encode &&& (1 <<< r.index) != 0 && _)
      rw [hsub, XFoundation.Fast10.hasCell10_eq]
      congr 1
      apply List.all_congr rfl
      intro v
      change (v == r) = [r].contains v
      cases v <;> cases r <;> rfl
    cases ((RMemory.own u).encode &&& 48 != 0) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      congr 1
      have hoa : outerAttacks10 = RMemory.outerAttacks.map (fun pr => (XFoundation.Fast10.cellsMask pr.1, 1 <<< pr.2.index)) := by decide
      rw [hoa, List.any_map]
      apply List.any_congr rfl
      intro pr
      change (RMemory.hasAll (RMemory.own u) pr.1 && (RMemory.outerThreats (RMemory.other u) (RMemory.own u)).all (fun v => pr.1.contains v)) =
        (((RMemory.own u).encode &&& XFoundation.Fast10.cellsMask pr.1 == XFoundation.Fast10.cellsMask pr.1) &&
          (outerThreatMask10 (RMemory.other u).encode (RMemory.own u).encode &&& (1023 ^^^ XFoundation.Fast10.cellsMask pr.1) == 0))
      unfold RMemory.hasAll
      rw [XFoundation.Fast10.and_mask_eq_mask, outerThreatMask10_subset]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases ((RMemory.other u).encode &&& 32 != 0) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact hsub_gen u
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases ((RMemory.own u).encode &&& 8 != 0 && !((RMemory.own u).encode &&& 64 != 0 || (RMemory.other u).encode &&& 64 != 0)) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [← outerThreatMask10_eq_zero]
          have hb' := filter_cell_encode (RMemory.own u) d f
          have hw' := filter_cell_encode (RMemory.other u) f g
          change (outerThreatMask10 _ _ == 0) = _
          rw [hb', hw']
          rfl
  · rfl

private def admitted10 (bm gm : Nat) (tu : Player) : Bool :=
  XFoundation.Fast10.live10 bm gm &&
    ((tu == .first && (XFoundation.Fast10.imm10 bm gm || hasCompletion10 bm gm)) ||
      (XFoundation.Fast10.robust10 bm && (tu == .first || !XFoundation.Fast10.imm10 gm bm)) ||
      (tu == .second && !XFoundation.Fast10.imm10 gm bm && !XFoundation.Fast10.bothCenters10 gm &&
        !hasCompletion10 gm bm && XFoundation.Fast10.oneCenter10 bm &&
        XFoundation.Fast10.supported10 bm && supportedTarget10 bm gm) ||
      Frame4.all.any (fun sym => localFrame10 (XFoundation.Fast10.transform10 sym bm) (XFoundation.Fast10.transform10 sym gm) tu))

private theorem admitted_eq (s : Board) :
    admitted s = admitted10 s.black.encode s.gray.encode s.turn := by
  unfold admitted admitted10
  rw [XFoundation.Fast10.liveBoard_eq, XFoundation.Fast10.immediate_eq, XFoundation.Fast10.robust_eq, XFoundation.Fast10.bothCenters_eq, XFoundation.Fast10.oneCenter_eq,
      XFoundation.Fast10.supported_eq, supportedTarget_eq, hasCompletion_eq]
  have hfr : Frame4.all.any (fun sym => localFrame (transform sym s)) =
      Frame4.all.any (fun sym => localFrame10 (XFoundation.Fast10.transform10 sym s.black.encode) (XFoundation.Fast10.transform10 sym s.gray.encode) s.turn) := by
    apply List.any_congr rfl
    intro sym
    rw [localFrame_eq]
    dsimp only [transform]
    rw [XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode]
  rw [hfr]
  rcases s with ⟨bl, gr, tu⟩
  cases tu
  · simp only [RMemory.own, RMemory.other, beq_self_eq_true, Bool.true_and,
      show (Player.first == Player.second) = false from rfl, Bool.false_and, Bool.or_false,
      ↓reduceIte, Bool.true_or, Bool.and_true]
  · simp only [RMemory.own, RMemory.other, beq_self_eq_true, Bool.true_and,
      show (Player.second == Player.first) = false from rfl, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]

private def checkBoard10 (bm gm : Nat) (tu : Player) : Bool :=
  if admitted10 bm gm tu then
    let own := match tu with | .first => bm | .second => gm
    let opp := match tu with | .first => gm | .second => bm
    if tu == .first then
      if XFoundation.Fast10.imm10 own opp then XFoundation.Fast10.winsInOne10 own opp
      else (XFoundation.Fast10.succs10 own opp).any fun p => !p.2.2 || admitted10 p.1 p.2.1 .second
    else
      (XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && admitted10 p.2.1 p.1 .first
  else true

private theorem checkBoard_eq (s : Board) :
    checkBoard s = checkBoard10 s.black.encode s.gray.encode s.turn := by
  unfold checkBoard checkBoard10
  by_cases ha : admitted10 s.black.encode s.gray.encode s.turn = true
  · have hadm : admitted s = true := by rw [admitted_eq]; exact ha
    have hlive : Rules.liveBoard s = true := admitted_live hadm
    simp only [dite_eq_left hadm, ite_eq_left ha]
    rcases s with ⟨bl, gr, tu⟩
    cases tu with
    | first =>
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hi : XFoundation.Fast10.imm10 bl.encode gr.encode with
      | true =>
        simp only [↓reduceIte]
        have hp : preferred ⟨bl, gr, .first⟩ = (fun t => Rules.winner t == some .first) := by
          funext t; unfold preferred; rw [XFoundation.Fast10.immediate_first_eq, hi]; rfl
        rw [hp]
        have h := XFoundation.Fast10.winsInOne_eq_winsInOne10 ⟨⟨bl, gr, .first⟩, admitted_valid hadm⟩ hlive
        simpa [Rules.own, Rules.opponent] using h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply XFoundation.Fast10.any_successors_eq ⟨⟨bl, gr, .first⟩, admitted_valid hadm⟩ hlive
        intro t p hp heq
        have hp' : p ∈ XFoundation.Fast10.succs10 bl.encode gr.encode := by
          simpa [Rules.own, Rules.opponent] using hp
        have hl10 : XFoundation.Fast10.live10 bl.encode gr.encode = true := by
          simpa [XFoundation.Fast10.liveBoard_eq] using hlive
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 .first hp'
        unfold preferred
        rw [XFoundation.Fast10.immediate_first_eq, hi]
        change (Rules.boardWinner t.val == some .first || admitted t.val) = _
        rw [← heq, hb.2.2.1, admitted_eq, hb.2.2.2.1]
        simp only [Player.other, beq_self_eq_true, ↓reduceIte] at hb ⊢
        rw [hb.2.2.2.2.1, hb.2.2.2.2.2]
        cases p.2.2 <;> simp
    | second =>
      simp only [show (Player.second == Player.first) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      apply XFoundation.Fast10.all_successors_eq ⟨⟨bl, gr, .second⟩, admitted_valid hadm⟩ hlive
      intro t p hp heq
      have hlive10 : XFoundation.Fast10.live10 gr.encode bl.encode = true := by
        have h := hlive; rw [XFoundation.Fast10.liveBoard_eq] at h
        simp only [XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨⟨by rw [Nat.and_comm]; exact h.1.1, h.2⟩, h.1.2⟩
      have hp' : p ∈ XFoundation.Fast10.succs10 gr.encode bl.encode := by
        simpa [Rules.own, Rules.opponent] using hp
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hlive10 .second hp'
      change (Rules.boardWinner t.val == some .first || admitted t.val) = _
      rw [← heq, hb.2.2.1, admitted_eq, hb.2.2.2.1]
      have hsf : (Player.second == Player.first) = false := rfl
      simp only [Player.other, hsf, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      rw [hb.2.2.2.2.1, hb.2.2.2.2.2]
      cases hp22 : p.2.2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, show (some Player.second == some Player.first) = false from rfl, Bool.false_or]
        simp [admitted10, XFoundation.Fast10.live10]
        intro _ hpc2 _
        have hbad := (XFoundation.Fast10.succs10_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hlive10 hp').2.2.2.2
        simp only [hp22, Bool.false_eq_true, ↓reduceIte] at hbad
        rw [hbad] at hpc2; cases hpc2
      | true => simp
  · have hna : admitted s ≠ true := by rw [admitted_eq]; exact ha
    have hnaf : admitted10 s.black.encode s.gray.encode s.turn = false := by
      cases h : admitted10 s.black.encode s.gray.encode s.turn <;> simp_all
    simp only [dite_eq_right hna, hnaf, Bool.false_eq_true, ↓reduceIte]

private def checkFamily10 (bm : Nat) : Bool :=
  let msteps := XFoundation.Fast10.moverStepsOf bm
  XFoundation.Fast10.tripleMasks.all fun gm =>
    if bm &&& gm != 0 then true
    else
      (if admitted10 bm gm .first then
        if XFoundation.Fast10.imm10 bm gm then (XFoundation.Fast10.rawSuccsFrom msteps bm gm).any fun p => !p.2.2
        else (XFoundation.Fast10.succsFrom msteps bm gm).any fun p => !p.2.2 || admitted10 p.1 p.2.1 .second
       else true) &&
      (if admitted10 bm gm .second then
        (XFoundation.Fast10.succs10 gm bm).all fun p => p.2.2 && admitted10 p.2.1 p.1 .first
       else true)

private theorem checkFamily10_eq (black : CellSet) :
    checkFamily black = checkFamily10 black.encode := by
  unfold checkFamily candidates checkFamily10
  rw [XFoundation.Fast10.triples_eq_decode, List.flatMap_map, List.all_flatMap]
  suffices ∀ (l : List Nat), (∀ gm ∈ l, gm ∈ XFoundation.Fast10.tripleMasks) →
      (l.all fun gm => ([candidate black (CellSet.decode gm) .first, candidate black (CellSet.decode gm) .second]).all checkBoard) =
      (l.all fun gm =>
        if black.encode &&& gm != 0 then true
        else
          (if admitted10 black.encode gm .first then
            if XFoundation.Fast10.imm10 black.encode gm then (XFoundation.Fast10.rawSuccsFrom (XFoundation.Fast10.moverStepsOf black.encode) black.encode gm).any fun p => !p.2.2
            else (XFoundation.Fast10.succsFrom (XFoundation.Fast10.moverStepsOf black.encode) black.encode gm).any fun p => !p.2.2 || admitted10 p.1 p.2.1 .second
           else true) &&
          (if admitted10 black.encode gm .second then
            (XFoundation.Fast10.succs10 gm black.encode).all fun p => p.2.2 && admitted10 p.2.1 p.1 .first
           else true)) from this XFoundation.Fast10.tripleMasks (fun _ h => h)
  intro l hl
  induction l with
  | nil => rfl
  | cons gm rest ih =>
    rw [List.all_cons, List.all_cons, ih (fun g hg => hl g (List.Mem.tail _ hg))]
    congr 1
    have hlt := XFoundation.Fast10.tripleMasks_lt (hl gm (List.Mem.head _))
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [checkBoard_eq, checkBoard_eq]
    unfold candidate
    dsimp only
    rw [XFoundation.Fast10.encode_decode gm hlt]
    cases hd : (black.encode &&& gm != 0) with
    | true =>
      have hdisj : (black.encode &&& gm == 0) = false := by
        cases h : (black.encode &&& gm == 0) <;> simp_all
      simp [checkBoard10, admitted10, XFoundation.Fast10.live10, hdisj]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, checkBoard10, XFoundation.Fast10.rawSuccsFrom_eq, XFoundation.Fast10.succsFrom_eq]
      unfold XFoundation.Fast10.winsInOne10
      rfl

private theorem check_triple (xs : List Cell10) (bm : Nat)
    (hm : XFoundation.Fast10.cellsMask xs = bm) (hc : checkFamily10 bm = true) :
    checkFamily (CellSet.ofList xs) = true := by
  rw [checkFamily10_eq, XFoundation.Fast10.encode_ofList, hm]
  exact hc

-- 12 × 10-triple chunks keep kernel WHNF memory compact.
private theorem chunk0 : ((XFoundation.Fast10.tripleMasks.take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk1 : (((XFoundation.Fast10.tripleMasks.drop 10).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk2 : (((XFoundation.Fast10.tripleMasks.drop 20).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk3 : (((XFoundation.Fast10.tripleMasks.drop 30).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk4 : (((XFoundation.Fast10.tripleMasks.drop 40).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk5 : (((XFoundation.Fast10.tripleMasks.drop 50).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk6 : (((XFoundation.Fast10.tripleMasks.drop 60).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk7 : (((XFoundation.Fast10.tripleMasks.drop 70).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk8 : (((XFoundation.Fast10.tripleMasks.drop 80).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk9 : (((XFoundation.Fast10.tripleMasks.drop 90).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk10 : (((XFoundation.Fast10.tripleMasks.drop 100).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk11 : (((XFoundation.Fast10.tripleMasks.drop 110).take 10).all checkFamily10) = true := by decide +kernel

private theorem all_of_chunks (p : Nat → Bool) (l : List Nat) (hlen : l.length = 120)
    (h0 : (l.take 10).all p = true)
    (h1 : ((l.drop 10).take 10).all p = true)
    (h2 : ((l.drop 20).take 10).all p = true)
    (h3 : ((l.drop 30).take 10).all p = true)
    (h4 : ((l.drop 40).take 10).all p = true)
    (h5 : ((l.drop 50).take 10).all p = true)
    (h6 : ((l.drop 60).take 10).all p = true)
    (h7 : ((l.drop 70).take 10).all p = true)
    (h8 : ((l.drop 80).take 10).all p = true)
    (h9 : ((l.drop 90).take 10).all p = true)
    (h10 : ((l.drop 100).take 10).all p = true)
    (h11 : ((l.drop 110).take 10).all p = true) : l.all p = true := by
  have step (n : Nat) (ht : ((l.drop n).take 10).all p = true)
      (hd : (l.drop (n + 10)).all p = true) : (l.drop n).all p = true := by
    have hs := (List.take_append_drop 10 (l.drop n)).symm
    rw [List.drop_drop, Nat.add_comm] at hs
    rw [Nat.add_comm] at hd
    rw [hs, List.all_append, ht, hd]; rfl
  have c12 : (l.drop 120).all p = true := by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  exact step 0 h0 (step 10 h1 (step 20 h2 (step 30 h3 (step 40 h4 (step 50 h5
    (step 60 h6 (step 70 h7 (step 80 h8 (step 90 h9 (step 100 h10 (step 110 h11 c12)))))))))))

private theorem all_families10_ok : XFoundation.Fast10.tripleMasks.all checkFamily10 = true :=
  all_of_chunks checkFamily10 XFoundation.Fast10.tripleMasks (by decide)
    chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 chunk8 chunk9 chunk10 chunk11

private theorem check_triple_fast (xs : List Cell10) (bm : Nat)
    (hm : XFoundation.Fast10.cellsMask xs = bm) (hmem : bm ∈ XFoundation.Fast10.tripleMasks) :
    checkFamily (CellSet.ofList xs) = true :=
  check_triple xs bm hm (List.all_eq_true.mp all_families10_ok bm hmem)

theorem checked_abc : checkFamily (CellSet.ofList [a,b,c]) = true := check_triple_fast [a,b,c] 7 (by decide) (by decide)
theorem checked_abd : checkFamily (CellSet.ofList [a,b,d]) = true := check_triple_fast [a,b,d] 11 (by decide) (by decide)
theorem checked_abe : checkFamily (CellSet.ofList [a,b,e]) = true := check_triple_fast [a,b,e] 19 (by decide) (by decide)
theorem checked_abf : checkFamily (CellSet.ofList [a,b,f]) = true := check_triple_fast [a,b,f] 35 (by decide) (by decide)
theorem checked_abg : checkFamily (CellSet.ofList [a,b,g]) = true := check_triple_fast [a,b,g] 67 (by decide) (by decide)
theorem checked_abh : checkFamily (CellSet.ofList [a,b,h]) = true := check_triple_fast [a,b,h] 131 (by decide) (by decide)
theorem checked_abi : checkFamily (CellSet.ofList [a,b,i]) = true := check_triple_fast [a,b,i] 259 (by decide) (by decide)
theorem checked_abj : checkFamily (CellSet.ofList [a,b,j]) = true := check_triple_fast [a,b,j] 515 (by decide) (by decide)
theorem checked_acd : checkFamily (CellSet.ofList [a,c,d]) = true := check_triple_fast [a,c,d] 13 (by decide) (by decide)
theorem checked_ace : checkFamily (CellSet.ofList [a,c,e]) = true := check_triple_fast [a,c,e] 21 (by decide) (by decide)
theorem checked_acf : checkFamily (CellSet.ofList [a,c,f]) = true := check_triple_fast [a,c,f] 37 (by decide) (by decide)
theorem checked_acg : checkFamily (CellSet.ofList [a,c,g]) = true := check_triple_fast [a,c,g] 69 (by decide) (by decide)
theorem checked_ach : checkFamily (CellSet.ofList [a,c,h]) = true := check_triple_fast [a,c,h] 133 (by decide) (by decide)
theorem checked_aci : checkFamily (CellSet.ofList [a,c,i]) = true := check_triple_fast [a,c,i] 261 (by decide) (by decide)
theorem checked_acj : checkFamily (CellSet.ofList [a,c,j]) = true := check_triple_fast [a,c,j] 517 (by decide) (by decide)
theorem checked_ade : checkFamily (CellSet.ofList [a,d,e]) = true := check_triple_fast [a,d,e] 25 (by decide) (by decide)
theorem checked_adf : checkFamily (CellSet.ofList [a,d,f]) = true := check_triple_fast [a,d,f] 41 (by decide) (by decide)
theorem checked_adg : checkFamily (CellSet.ofList [a,d,g]) = true := check_triple_fast [a,d,g] 73 (by decide) (by decide)
theorem checked_adh : checkFamily (CellSet.ofList [a,d,h]) = true := check_triple_fast [a,d,h] 137 (by decide) (by decide)
theorem checked_adi : checkFamily (CellSet.ofList [a,d,i]) = true := check_triple_fast [a,d,i] 265 (by decide) (by decide)
theorem checked_adj : checkFamily (CellSet.ofList [a,d,j]) = true := check_triple_fast [a,d,j] 521 (by decide) (by decide)
theorem checked_aef : checkFamily (CellSet.ofList [a,e,f]) = true := check_triple_fast [a,e,f] 49 (by decide) (by decide)
theorem checked_aeg : checkFamily (CellSet.ofList [a,e,g]) = true := check_triple_fast [a,e,g] 81 (by decide) (by decide)
theorem checked_aeh : checkFamily (CellSet.ofList [a,e,h]) = true := check_triple_fast [a,e,h] 145 (by decide) (by decide)
theorem checked_aei : checkFamily (CellSet.ofList [a,e,i]) = true := check_triple_fast [a,e,i] 273 (by decide) (by decide)
theorem checked_aej : checkFamily (CellSet.ofList [a,e,j]) = true := check_triple_fast [a,e,j] 529 (by decide) (by decide)
theorem checked_afg : checkFamily (CellSet.ofList [a,f,g]) = true := check_triple_fast [a,f,g] 97 (by decide) (by decide)
theorem checked_afh : checkFamily (CellSet.ofList [a,f,h]) = true := check_triple_fast [a,f,h] 161 (by decide) (by decide)
theorem checked_afi : checkFamily (CellSet.ofList [a,f,i]) = true := check_triple_fast [a,f,i] 289 (by decide) (by decide)
theorem checked_afj : checkFamily (CellSet.ofList [a,f,j]) = true := check_triple_fast [a,f,j] 545 (by decide) (by decide)
theorem checked_agh : checkFamily (CellSet.ofList [a,g,h]) = true := check_triple_fast [a,g,h] 193 (by decide) (by decide)
theorem checked_agi : checkFamily (CellSet.ofList [a,g,i]) = true := check_triple_fast [a,g,i] 321 (by decide) (by decide)
theorem checked_agj : checkFamily (CellSet.ofList [a,g,j]) = true := check_triple_fast [a,g,j] 577 (by decide) (by decide)
theorem checked_ahi : checkFamily (CellSet.ofList [a,h,i]) = true := check_triple_fast [a,h,i] 385 (by decide) (by decide)
theorem checked_ahj : checkFamily (CellSet.ofList [a,h,j]) = true := check_triple_fast [a,h,j] 641 (by decide) (by decide)
theorem checked_aij : checkFamily (CellSet.ofList [a,i,j]) = true := check_triple_fast [a,i,j] 769 (by decide) (by decide)
theorem checked_bcd : checkFamily (CellSet.ofList [b,c,d]) = true := check_triple_fast [b,c,d] 14 (by decide) (by decide)
theorem checked_bce : checkFamily (CellSet.ofList [b,c,e]) = true := check_triple_fast [b,c,e] 22 (by decide) (by decide)
theorem checked_bcf : checkFamily (CellSet.ofList [b,c,f]) = true := check_triple_fast [b,c,f] 38 (by decide) (by decide)
theorem checked_bcg : checkFamily (CellSet.ofList [b,c,g]) = true := check_triple_fast [b,c,g] 70 (by decide) (by decide)
theorem checked_bch : checkFamily (CellSet.ofList [b,c,h]) = true := check_triple_fast [b,c,h] 134 (by decide) (by decide)
theorem checked_bci : checkFamily (CellSet.ofList [b,c,i]) = true := check_triple_fast [b,c,i] 262 (by decide) (by decide)
theorem checked_bcj : checkFamily (CellSet.ofList [b,c,j]) = true := check_triple_fast [b,c,j] 518 (by decide) (by decide)
theorem checked_bde : checkFamily (CellSet.ofList [b,d,e]) = true := check_triple_fast [b,d,e] 26 (by decide) (by decide)
theorem checked_bdf : checkFamily (CellSet.ofList [b,d,f]) = true := check_triple_fast [b,d,f] 42 (by decide) (by decide)
theorem checked_bdg : checkFamily (CellSet.ofList [b,d,g]) = true := check_triple_fast [b,d,g] 74 (by decide) (by decide)
theorem checked_bdh : checkFamily (CellSet.ofList [b,d,h]) = true := check_triple_fast [b,d,h] 138 (by decide) (by decide)
theorem checked_bdi : checkFamily (CellSet.ofList [b,d,i]) = true := check_triple_fast [b,d,i] 266 (by decide) (by decide)
theorem checked_bdj : checkFamily (CellSet.ofList [b,d,j]) = true := check_triple_fast [b,d,j] 522 (by decide) (by decide)
theorem checked_bef : checkFamily (CellSet.ofList [b,e,f]) = true := check_triple_fast [b,e,f] 50 (by decide) (by decide)
theorem checked_beg : checkFamily (CellSet.ofList [b,e,g]) = true := check_triple_fast [b,e,g] 82 (by decide) (by decide)
theorem checked_beh : checkFamily (CellSet.ofList [b,e,h]) = true := check_triple_fast [b,e,h] 146 (by decide) (by decide)
theorem checked_bei : checkFamily (CellSet.ofList [b,e,i]) = true := check_triple_fast [b,e,i] 274 (by decide) (by decide)
theorem checked_bej : checkFamily (CellSet.ofList [b,e,j]) = true := check_triple_fast [b,e,j] 530 (by decide) (by decide)
theorem checked_bfg : checkFamily (CellSet.ofList [b,f,g]) = true := check_triple_fast [b,f,g] 98 (by decide) (by decide)
theorem checked_bfh : checkFamily (CellSet.ofList [b,f,h]) = true := check_triple_fast [b,f,h] 162 (by decide) (by decide)
theorem checked_bfi : checkFamily (CellSet.ofList [b,f,i]) = true := check_triple_fast [b,f,i] 290 (by decide) (by decide)
theorem checked_bfj : checkFamily (CellSet.ofList [b,f,j]) = true := check_triple_fast [b,f,j] 546 (by decide) (by decide)
theorem checked_bgh : checkFamily (CellSet.ofList [b,g,h]) = true := check_triple_fast [b,g,h] 194 (by decide) (by decide)
theorem checked_bgi : checkFamily (CellSet.ofList [b,g,i]) = true := check_triple_fast [b,g,i] 322 (by decide) (by decide)
theorem checked_bgj : checkFamily (CellSet.ofList [b,g,j]) = true := check_triple_fast [b,g,j] 578 (by decide) (by decide)
theorem checked_bhi : checkFamily (CellSet.ofList [b,h,i]) = true := check_triple_fast [b,h,i] 386 (by decide) (by decide)
theorem checked_bhj : checkFamily (CellSet.ofList [b,h,j]) = true := check_triple_fast [b,h,j] 642 (by decide) (by decide)
theorem checked_bij : checkFamily (CellSet.ofList [b,i,j]) = true := check_triple_fast [b,i,j] 770 (by decide) (by decide)
theorem checked_cde : checkFamily (CellSet.ofList [c,d,e]) = true := check_triple_fast [c,d,e] 28 (by decide) (by decide)
theorem checked_cdf : checkFamily (CellSet.ofList [c,d,f]) = true := check_triple_fast [c,d,f] 44 (by decide) (by decide)
theorem checked_cdg : checkFamily (CellSet.ofList [c,d,g]) = true := check_triple_fast [c,d,g] 76 (by decide) (by decide)
theorem checked_cdh : checkFamily (CellSet.ofList [c,d,h]) = true := check_triple_fast [c,d,h] 140 (by decide) (by decide)
theorem checked_cdi : checkFamily (CellSet.ofList [c,d,i]) = true := check_triple_fast [c,d,i] 268 (by decide) (by decide)
theorem checked_cdj : checkFamily (CellSet.ofList [c,d,j]) = true := check_triple_fast [c,d,j] 524 (by decide) (by decide)
theorem checked_cef : checkFamily (CellSet.ofList [c,e,f]) = true := check_triple_fast [c,e,f] 52 (by decide) (by decide)
theorem checked_ceg : checkFamily (CellSet.ofList [c,e,g]) = true := check_triple_fast [c,e,g] 84 (by decide) (by decide)
theorem checked_ceh : checkFamily (CellSet.ofList [c,e,h]) = true := check_triple_fast [c,e,h] 148 (by decide) (by decide)
theorem checked_cei : checkFamily (CellSet.ofList [c,e,i]) = true := check_triple_fast [c,e,i] 276 (by decide) (by decide)
theorem checked_cej : checkFamily (CellSet.ofList [c,e,j]) = true := check_triple_fast [c,e,j] 532 (by decide) (by decide)
theorem checked_cfg : checkFamily (CellSet.ofList [c,f,g]) = true := check_triple_fast [c,f,g] 100 (by decide) (by decide)
theorem checked_cfh : checkFamily (CellSet.ofList [c,f,h]) = true := check_triple_fast [c,f,h] 164 (by decide) (by decide)
theorem checked_cfi : checkFamily (CellSet.ofList [c,f,i]) = true := check_triple_fast [c,f,i] 292 (by decide) (by decide)
theorem checked_cfj : checkFamily (CellSet.ofList [c,f,j]) = true := check_triple_fast [c,f,j] 548 (by decide) (by decide)
theorem checked_cgh : checkFamily (CellSet.ofList [c,g,h]) = true := check_triple_fast [c,g,h] 196 (by decide) (by decide)
theorem checked_cgi : checkFamily (CellSet.ofList [c,g,i]) = true := check_triple_fast [c,g,i] 324 (by decide) (by decide)
theorem checked_cgj : checkFamily (CellSet.ofList [c,g,j]) = true := check_triple_fast [c,g,j] 580 (by decide) (by decide)
theorem checked_chi : checkFamily (CellSet.ofList [c,h,i]) = true := check_triple_fast [c,h,i] 388 (by decide) (by decide)
theorem checked_chj : checkFamily (CellSet.ofList [c,h,j]) = true := check_triple_fast [c,h,j] 644 (by decide) (by decide)
theorem checked_cij : checkFamily (CellSet.ofList [c,i,j]) = true := check_triple_fast [c,i,j] 772 (by decide) (by decide)
theorem checked_def : checkFamily (CellSet.ofList [d,e,f]) = true := check_triple_fast [d,e,f] 56 (by decide) (by decide)
theorem checked_deg : checkFamily (CellSet.ofList [d,e,g]) = true := check_triple_fast [d,e,g] 88 (by decide) (by decide)
theorem checked_deh : checkFamily (CellSet.ofList [d,e,h]) = true := check_triple_fast [d,e,h] 152 (by decide) (by decide)
theorem checked_dei : checkFamily (CellSet.ofList [d,e,i]) = true := check_triple_fast [d,e,i] 280 (by decide) (by decide)
theorem checked_dej : checkFamily (CellSet.ofList [d,e,j]) = true := check_triple_fast [d,e,j] 536 (by decide) (by decide)
theorem checked_dfg : checkFamily (CellSet.ofList [d,f,g]) = true := check_triple_fast [d,f,g] 104 (by decide) (by decide)
theorem checked_dfh : checkFamily (CellSet.ofList [d,f,h]) = true := check_triple_fast [d,f,h] 168 (by decide) (by decide)
theorem checked_dfi : checkFamily (CellSet.ofList [d,f,i]) = true := check_triple_fast [d,f,i] 296 (by decide) (by decide)
theorem checked_dfj : checkFamily (CellSet.ofList [d,f,j]) = true := check_triple_fast [d,f,j] 552 (by decide) (by decide)
theorem checked_dgh : checkFamily (CellSet.ofList [d,g,h]) = true := check_triple_fast [d,g,h] 200 (by decide) (by decide)
theorem checked_dgi : checkFamily (CellSet.ofList [d,g,i]) = true := check_triple_fast [d,g,i] 328 (by decide) (by decide)
theorem checked_dgj : checkFamily (CellSet.ofList [d,g,j]) = true := check_triple_fast [d,g,j] 584 (by decide) (by decide)
theorem checked_dhi : checkFamily (CellSet.ofList [d,h,i]) = true := check_triple_fast [d,h,i] 392 (by decide) (by decide)
theorem checked_dhj : checkFamily (CellSet.ofList [d,h,j]) = true := check_triple_fast [d,h,j] 648 (by decide) (by decide)
theorem checked_dij : checkFamily (CellSet.ofList [d,i,j]) = true := check_triple_fast [d,i,j] 776 (by decide) (by decide)
theorem checked_efg : checkFamily (CellSet.ofList [e,f,g]) = true := check_triple_fast [e,f,g] 112 (by decide) (by decide)
theorem checked_efh : checkFamily (CellSet.ofList [e,f,h]) = true := check_triple_fast [e,f,h] 176 (by decide) (by decide)
theorem checked_efi : checkFamily (CellSet.ofList [e,f,i]) = true := check_triple_fast [e,f,i] 304 (by decide) (by decide)
theorem checked_efj : checkFamily (CellSet.ofList [e,f,j]) = true := check_triple_fast [e,f,j] 560 (by decide) (by decide)
theorem checked_egh : checkFamily (CellSet.ofList [e,g,h]) = true := check_triple_fast [e,g,h] 208 (by decide) (by decide)
theorem checked_egi : checkFamily (CellSet.ofList [e,g,i]) = true := check_triple_fast [e,g,i] 336 (by decide) (by decide)
theorem checked_egj : checkFamily (CellSet.ofList [e,g,j]) = true := check_triple_fast [e,g,j] 592 (by decide) (by decide)
theorem checked_ehi : checkFamily (CellSet.ofList [e,h,i]) = true := check_triple_fast [e,h,i] 400 (by decide) (by decide)
theorem checked_ehj : checkFamily (CellSet.ofList [e,h,j]) = true := check_triple_fast [e,h,j] 656 (by decide) (by decide)
theorem checked_eij : checkFamily (CellSet.ofList [e,i,j]) = true := check_triple_fast [e,i,j] 784 (by decide) (by decide)
theorem checked_fgh : checkFamily (CellSet.ofList [f,g,h]) = true := check_triple_fast [f,g,h] 224 (by decide) (by decide)
theorem checked_fgi : checkFamily (CellSet.ofList [f,g,i]) = true := check_triple_fast [f,g,i] 352 (by decide) (by decide)
theorem checked_fgj : checkFamily (CellSet.ofList [f,g,j]) = true := check_triple_fast [f,g,j] 608 (by decide) (by decide)
theorem checked_fhi : checkFamily (CellSet.ofList [f,h,i]) = true := check_triple_fast [f,h,i] 416 (by decide) (by decide)
theorem checked_fhj : checkFamily (CellSet.ofList [f,h,j]) = true := check_triple_fast [f,h,j] 672 (by decide) (by decide)
theorem checked_fij : checkFamily (CellSet.ofList [f,i,j]) = true := check_triple_fast [f,i,j] 800 (by decide) (by decide)
theorem checked_ghi : checkFamily (CellSet.ofList [g,h,i]) = true := check_triple_fast [g,h,i] 448 (by decide) (by decide)
theorem checked_ghj : checkFamily (CellSet.ofList [g,h,j]) = true := check_triple_fast [g,h,j] 704 (by decide) (by decide)
theorem checked_gij : checkFamily (CellSet.ofList [g,i,j]) = true := check_triple_fast [g,i,j] 832 (by decide) (by decide)
theorem checked_hij : checkFamily (CellSet.ofList [h,i,j]) = true := check_triple_fast [h,i,j] 896 (by decide) (by decide)

def blackWords : List (List Cell10) :=
  [[a,b,c],
   [a,b,d],
   [a,b,e],
   [a,b,f],
   [a,b,g],
   [a,b,h],
   [a,b,i],
   [a,b,j],
   [a,c,d],
   [a,c,e],
   [a,c,f],
   [a,c,g],
   [a,c,h],
   [a,c,i],
   [a,c,j],
   [a,d,e],
   [a,d,f],
   [a,d,g],
   [a,d,h],
   [a,d,i],
   [a,d,j],
   [a,e,f],
   [a,e,g],
   [a,e,h],
   [a,e,i],
   [a,e,j],
   [a,f,g],
   [a,f,h],
   [a,f,i],
   [a,f,j],
   [a,g,h],
   [a,g,i],
   [a,g,j],
   [a,h,i],
   [a,h,j],
   [a,i,j],
   [b,c,d],
   [b,c,e],
   [b,c,f],
   [b,c,g],
   [b,c,h],
   [b,c,i],
   [b,c,j],
   [b,d,e],
   [b,d,f],
   [b,d,g],
   [b,d,h],
   [b,d,i],
   [b,d,j],
   [b,e,f],
   [b,e,g],
   [b,e,h],
   [b,e,i],
   [b,e,j],
   [b,f,g],
   [b,f,h],
   [b,f,i],
   [b,f,j],
   [b,g,h],
   [b,g,i],
   [b,g,j],
   [b,h,i],
   [b,h,j],
   [b,i,j],
   [c,d,e],
   [c,d,f],
   [c,d,g],
   [c,d,h],
   [c,d,i],
   [c,d,j],
   [c,e,f],
   [c,e,g],
   [c,e,h],
   [c,e,i],
   [c,e,j],
   [c,f,g],
   [c,f,h],
   [c,f,i],
   [c,f,j],
   [c,g,h],
   [c,g,i],
   [c,g,j],
   [c,h,i],
   [c,h,j],
   [c,i,j],
   [d,e,f],
   [d,e,g],
   [d,e,h],
   [d,e,i],
   [d,e,j],
   [d,f,g],
   [d,f,h],
   [d,f,i],
   [d,f,j],
   [d,g,h],
   [d,g,i],
   [d,g,j],
   [d,h,i],
   [d,h,j],
   [d,i,j],
   [e,f,g],
   [e,f,h],
   [e,f,i],
   [e,f,j],
   [e,g,h],
   [e,g,i],
   [e,g,j],
   [e,h,i],
   [e,h,j],
   [e,i,j],
   [f,g,h],
   [f,g,i],
   [f,g,j],
   [f,h,i],
   [f,h,j],
   [f,i,j],
   [g,h,i],
   [g,h,j],
   [g,i,j],
   [h,i,j]]

theorem tripleWords_eq : XFoundation.tripleWords = blackWords := by decide

theorem checked_all : (blackWords.map CellSet.ofList).all checkFamily = true := by
  simp only [blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    checked_abc, checked_abd, checked_abe, checked_abf, checked_abg, checked_abh, checked_abi, checked_abj, checked_acd, checked_ace, checked_acf, checked_acg, checked_ach, checked_aci, checked_acj, checked_ade, checked_adf, checked_adg, checked_adh, checked_adi, checked_adj, checked_aef, checked_aeg, checked_aeh, checked_aei, checked_aej, checked_afg, checked_afh, checked_afi, checked_afj, checked_agh, checked_agi, checked_agj, checked_ahi, checked_ahj, checked_aij, checked_bcd, checked_bce, checked_bcf, checked_bcg, checked_bch, checked_bci, checked_bcj, checked_bde, checked_bdf, checked_bdg, checked_bdh, checked_bdi, checked_bdj, checked_bef, checked_beg, checked_beh, checked_bei, checked_bej, checked_bfg, checked_bfh, checked_bfi, checked_bfj, checked_bgh, checked_bgi, checked_bgj, checked_bhi, checked_bhj, checked_bij, checked_cde, checked_cdf, checked_cdg, checked_cdh, checked_cdi, checked_cdj, checked_cef, checked_ceg, checked_ceh, checked_cei, checked_cej, checked_cfg, checked_cfh, checked_cfi, checked_cfj, checked_cgh, checked_cgi, checked_cgj, checked_chi, checked_chj, checked_cij, checked_def, checked_deg, checked_deh, checked_dei, checked_dej, checked_dfg, checked_dfh, checked_dfi, checked_dfj, checked_dgh, checked_dgi, checked_dgj, checked_dhi, checked_dhj, checked_dij, checked_efg, checked_efh, checked_efi, checked_efj, checked_egh, checked_egi, checked_egj, checked_ehi, checked_ehj, checked_eij, checked_fgh, checked_fgi, checked_fgj, checked_fhi, checked_fhj, checked_fij, checked_ghi, checked_ghj, checked_gij, checked_hij, Bool.true_and]

theorem checked_family (black : CellSet) (member : black ∈ XFoundation.triples) :
    checkFamily black = true := by
  have all : XFoundation.triples.all checkFamily = true := by
    rw [XFoundation.triples, tripleWords_eq]
    exact checked_all
  exact (List.all_eq_true.mp all) black member

end Abalone.RFoundation
