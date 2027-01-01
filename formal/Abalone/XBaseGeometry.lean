import Abalone.Rules
import Abalone.RMemory
import AbstractGame.Invariant

/-! A noncircular safety region for the foundations needed by X. These are
occupancy/turn conditions, not stored outcome labels. Its only external exits
are actual Black winning terminals. It imports neither RXHandoff nor RXComplete.
The invariant combines central ownership, the PK4 end pair and its ade/deh
corner exits. The aeh class admits Black's immediate-ejection cases only. -/
namespace Abalone.XFoundation
open AbstractGame Cell10

inductive Family where
  | centerCorner | centerInner | centerEnd | endPair | corner | immediate
  deriving DecidableEq, Repr

def Family.all : List Family :=
  [.centerCorner, .centerInner, .centerEnd, .endPair, .corner, .immediate]

def shape : Family → CellSet
  | .centerCorner => CellSet.ofList [a,e,f]
  | .centerInner => CellSet.ofList [b,e,f]
  | .centerEnd => CellSet.ofList [d,e,f]
  | .endPair => CellSet.ofList [b,d,e]
  | .corner => CellSet.ofList [a,d,e]
  | .immediate => CellSet.ofList [a,e,h]

def phaseOK (family : Family) (s : Board) : Bool :=
  match family with
  | .corner =>
    if s.turn == .first then !RMemory.exactCells s.gray [b,c,f]
    else !RMemory.immediate s &&
      !(RMemory.exactCells s.gray [b,f,g] || RMemory.exactCells s.gray [b,f,i] ||
        RMemory.exactCells s.gray [b,g,j] || RMemory.exactCells s.gray [c,f,j])
  | .immediate => s.turn == .first && RMemory.immediate s
  | _ => s.turn == .first || !RMemory.immediate s

def admitted (s : Board) : Bool :=
  Rules.liveBoard s && Family.all.any (fun family => Frame4.all.any (fun sym =>
    let u := transform sym s
    u.black == shape family && phaseOK family u))

def tripleWords : List (List Cell10) :=
  Cell10.all.flatMap fun x => Cell10.all.flatMap fun y => Cell10.all.filterMap fun z =>
    if x.index < y.index && y.index < z.index then some [x,y,z] else none

def triples : List CellSet := tripleWords.map CellSet.ofList

private theorem triple_cover_all :
    (List.range 1024).all (fun n =>
      let s := CellSet.decode n
      Rules.count s != 3 || triples.contains s) = true := by
  decide +kernel

theorem triple_cover (s : CellSet) (three : Rules.count s = 3) : s ∈ triples := by
  have h := List.all_eq_true.mp triple_cover_all s.encode (List.mem_range.mpr s.encode_lt)
  simp only [CellSet.decode_encode, three, bne_self_eq_false, Bool.false_or,
    List.contains_iff_mem] at h
  exact h

def candidate (family : Family) (sym : Frame4) (gray : CellSet) (turn : Player) : Board :=
  transform sym ⟨shape family, gray, turn⟩

def candidates (family : Family) (sym : Frame4) : List Board :=
  triples.flatMap fun gray => [candidate family sym gray .first, candidate family sym gray .second]

theorem admitted_live {s : Board} (h : admitted s = true) : Rules.liveBoard s = true := by
  simp only [admitted, Bool.and_eq_true] at h
  exact h.1

theorem admitted_valid {s : Board} (h : admitted s = true) : Rules.validBoard s = true := by
  simp only [Rules.validBoard, admitted_live h, Bool.true_or]

private theorem count_formula (set : CellSet) : Rules.count set =
    (if set.a then (1 : Nat) else 0) + (if set.b then 1 else 0) +
    (if set.c then 1 else 0) + (if set.d then 1 else 0) +
    (if set.e then 1 else 0) + (if set.f then 1 else 0) +
    (if set.g then 1 else 0) + (if set.h then 1 else 0) +
    (if set.i then 1 else 0) + (if set.j then 1 else 0) := by
  change (Cell10.all.filter set.has).length = _
  rw [← List.countP_eq_length_filter]
  change [set.a,set.b,set.c,set.d,set.e,set.f,set.g,set.h,set.i,set.j].countP id = _
  simp only [List.countP_cons, List.countP_nil, id_eq]
  omega

theorem transform_count (sym : Frame4) (s : CellSet) : Rules.count (s.transform sym) = Rules.count s := by
  cases sym <;> simp [count_formula, CellSet.transform, CellSet.ofFunction, CellSet.has, frameCell] <;> omega

/-- Every admitted normal board appears in one of the six finite families.
No bound on an unenumerated board or arbitrary memory is inferred by testing. -/
theorem admitted_cover {s : Board} (h : admitted s = true) :
    ∃ family, family ∈ Family.all ∧ ∃ sym, sym ∈ Frame4.all ∧ s ∈ candidates family sym := by
  have live := admitted_live h
  simp only [admitted, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨family, hf, sym, hs, black, _⟩ := h.2
  have grayCount : Rules.count s.gray = 3 := by
    simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at live
    exact live.2
  have member := triple_cover ((transform sym s).gray) ((transform_count sym s.gray).trans grayCount)
  refine ⟨family, hf, sym, hs, List.mem_flatMap.mpr ⟨_, member, ?_⟩⟩
  have eq : candidate family sym (transform sym s).gray s.turn = s := by
    unfold candidate
    rw [← black]
    exact transform_involution sym s
  cases turn : s.turn with
  | first => exact List.mem_cons.mpr (Or.inl (by simpa only [turn] using eq.symm))
  | second => exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr
      (by simpa only [turn] using eq.symm)))

/-- A Black threat is executed as an actual winning ejection. Other selected
moves stay in the geometric safety region or win. -/
def preferred (s : Board) (t : Rules.Position) : Bool :=
  if RMemory.immediate s then Rules.winner t == some .first
  else Rules.winner t == some .first || admitted t.val

def checkBoard (s : Board) : Bool :=
  if h : admitted s = true then
    let p : Rules.Position := ⟨s, admitted_valid h⟩
    if s.turn == .first then (Rules.successors p).any (preferred s)
    else (Rules.successors p).all (fun t => Rules.winner t == some .first || admitted t.val)
  else true

def checkFamily (family : Family) (sym : Frame4) : Bool :=
  (candidates family sym).all checkBoard


/-! ## Reusable 10-bit 112-template bitmask engine (`Abalone.XFoundation.Fast10`)

Provides verified 10-bit `Nat` mirrors of `Rules.rawTargets`, `Rules.physicalTargets`,
`Rules.successors`, `Rules.validBoard`, `Rules.liveBoard`, `Rules.boardWinner`,
`Rules.replace`, `RMemory.immediate`, `RMemory.hasCompletion`, `RMemory.robust`,
`CellSet.transform`, `List.eraseDups`, and 1-ply `safeCenter` / `answers` helpers.
Never references `Rules.scan.eq_*` or `Rules.replace.eq_*`. -/
namespace Fast10

/-! ### 1. 10-bit mask primitives -/

def cellsMask (xs : List Cell10) : Nat :=
  xs.foldl (fun acc x => acc ||| (1 <<< x.index)) 0

def popcount10 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) +
  ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1)

def disjoint10 (bm gm : Nat) : Bool := (bm &&& gm) == 0

def live10 (bm gm : Nat) : Bool :=
  (bm &&& gm == 0) && (popcount10 bm == 3) && (popcount10 gm == 3)

def valid10 (bm gm : Nat) (turn : Player) : Bool :=
  live10 bm gm ||
    ((bm &&& gm == 0) &&
      ((popcount10 bm == 3 && popcount10 gm == 2 && turn == .second) ||
       (popcount10 bm == 2 && popcount10 gm == 3 && turn == .first)))

def winner10 (bm gm : Nat) : Option Player :=
  if popcount10 bm < 3 then some .second
  else if popcount10 gm < 3 then some .first else none

def bothCenters10 (m : Nat) : Bool := (m &&& 48) == 48

def oneCenter10 (m : Nat) : Bool := ((m &&& 16) != 0) != ((m &&& 32) != 0)

def supported10 (m : Nat) : Bool := (m &&& 72) != 0

def hasCell10 (m : Nat) (x : Cell10) : Bool := (m &&& (1 <<< x.index)) != 0

def replace10 (m rem add : Nat) : Nat := (m &&& (1023 ^^^ rem)) ||| add

def transform10 (fr : Frame4) (m : Nat) : Nat :=
  match fr with
  | .I => m
  | .L =>
    (m &&& 0x102) |||
    (((m &&& 0x001) <<< 2) ||| ((m &&& 0x004) >>> 2)) |||
    (((m &&& 0x008) <<< 3) ||| ((m &&& 0x040) >>> 3)) |||
    (((m &&& 0x010) <<< 1) ||| ((m &&& 0x020) >>> 1)) |||
    (((m &&& 0x080) <<< 2) ||| ((m &&& 0x200) >>> 2))
  | .H =>
    (m &&& 0x078) ||| ((m &&& 0x007) <<< 7) ||| ((m &&& 0x380) >>> 7)
  | .R =>
    let u :=
      (m &&& 0x102) |||
      (((m &&& 0x001) <<< 2) ||| ((m &&& 0x004) >>> 2)) |||
      (((m &&& 0x008) <<< 3) ||| ((m &&& 0x040) >>> 3)) |||
      (((m &&& 0x010) <<< 1) ||| ((m &&& 0x020) >>> 1)) |||
      (((m &&& 0x080) <<< 2) ||| ((m &&& 0x200) >>> 2))
    (u &&& 0x078) ||| ((u &&& 0x007) <<< 7) ||| ((u &&& 0x380) >>> 7)

def robust10 (m : Nat) : Bool :=
  if bothCenters10 m then true else
  let u := if m &&& 32 != 0 then transform10 .L m else m
  (u &&& 16 != 0) &&
    (((u &&& 64 != 0) && (u &&& 516 == 0)) ||
     ((u &&& 8 != 0) && (u &&& 322 != 0)))

private def ejectionPairs10 : List (Nat × Nat) :=
  [(3, 4), (6, 1), (384, 512), (768, 128), (17, 256), (272, 1), (34, 512),
   (544, 2), (18, 128), (144, 2), (36, 256), (288, 4), (48, 8), (48, 64)]

private def maskOfPairs (pairs : List (Nat × Nat)) (att : Nat) : Nat :=
  pairs.foldl (fun acc pr => if att &&& pr.1 == pr.1 then acc ||| pr.2 else acc) 0

def threatMask10 (att : Nat) : Nat := maskOfPairs ejectionPairs10 att

def victimsMask10 (bm gm : Nat) : Nat := bm &&& threatMask10 gm

def victimsCount10 (bm gm : Nat) : Nat := popcount10 (victimsMask10 bm gm)

def imm10 (own opp : Nat) : Bool :=
  ((own &&& 3 == 3) && (opp &&& 4 != 0)) ||
  (((own &&& 6 == 6) && (opp &&& 1 != 0)) ||
  (((own &&& 384 == 384) && (opp &&& 512 != 0)) ||
  (((own &&& 768 == 768) && (opp &&& 128 != 0)) ||
  (((own &&& 17 == 17) && (opp &&& 256 != 0)) ||
  (((own &&& 272 == 272) && (opp &&& 1 != 0)) ||
  (((own &&& 34 == 34) && (opp &&& 512 != 0)) ||
  (((own &&& 544 == 544) && (opp &&& 2 != 0)) ||
  (((own &&& 18 == 18) && (opp &&& 128 != 0)) ||
  (((own &&& 144 == 144) && (opp &&& 2 != 0)) ||
  (((own &&& 36 == 36) && (opp &&& 256 != 0)) ||
  (((own &&& 288 == 288) && (opp &&& 4 != 0)) ||
  (((own &&& 48 == 48) && (opp &&& 8 != 0)) ||
   ((own &&& 48 == 48) && (opp &&& 64 != 0))))))))))))))

def tripleMasks : List Nat := [
  7, 11, 19, 35, 67, 131, 259, 515, 13, 21, 37, 69,
  133, 261, 517, 25, 41, 73, 137, 265, 521, 49, 81, 145,
  273, 529, 97, 161, 289, 545, 193, 321, 577, 385, 641, 769,
  14, 22, 38, 70, 134, 262, 518, 26, 42, 74, 138, 266,
  522, 50, 82, 146, 274, 530, 98, 162, 290, 546, 194, 322,
  578, 386, 642, 770, 28, 44, 76, 140, 268, 524, 52, 84,
  148, 276, 532, 100, 164, 292, 548, 196, 324, 580, 388, 644,
  772, 56, 88, 152, 280, 536, 104, 168, 296, 552, 200, 328,
  584, 392, 648, 776, 112, 176, 304, 560, 208, 336, 592, 400,
  656, 784, 224, 352, 608, 416, 672, 800, 448, 704, 832, 896
]

def colexRank10 (m : Nat) : Nat :=
  let (c1, r1) := if m &&& 1 != 0 then (1, 0) else (0, 0)
  let (c2, r2) := if m &&& 2 != 0 then (c1 + 1, r1 + if c1 == 0 then 1 else 0) else (c1, r1)
  let (c3, r3) := if m &&& 4 != 0 then (c2 + 1, r2 + match c2 with | 0 => 2 | 1 => 1 | _ => 0) else (c2, r2)
  let (c4, r4) := if m &&& 8 != 0 then (c3 + 1, r3 + match c3 with | 0 => 3 | 1 => 3 | _ => 1) else (c3, r3)
  let (c5, r5) := if m &&& 16 != 0 then (c4 + 1, r4 + match c4 with | 0 => 4 | 1 => 6 | _ => 4) else (c4, r4)
  let (c6, r6) := if m &&& 32 != 0 then (c5 + 1, r5 + match c5 with | 0 => 5 | 1 => 10 | _ => 10) else (c5, r5)
  let (c7, r7) := if m &&& 64 != 0 then (c6 + 1, r6 + match c6 with | 0 => 6 | 1 => 15 | _ => 20) else (c6, r6)
  let (c8, r8) := if m &&& 128 != 0 then (c7 + 1, r7 + match c7 with | 0 => 7 | 1 => 21 | _ => 35) else (c7, r7)
  let (c9, r9) := if m &&& 256 != 0 then (c8 + 1, r8 + match c8 with | 0 => 8 | 1 => 28 | _ => 56) else (c8, r8)
  if m &&& 512 != 0 then r9 + match c9 with | 0 => 9 | 1 => 36 | _ => 84 else r9

def inOrbit10 (seeds : List (Nat × Nat)) (bm gm : Nat) : Bool :=
  Frame4.all.any fun sym =>
    let tb := transform10 sym bm
    let tg := transform10 sym gm
    seeds.any fun sd => tb == sd.1 && tg == sd.2

/-! ### 2. Bitwise and CellSet equivalence lemmas -/

theorem testBit_encode (s : CellSet) (x : Cell10) :
    s.encode.testBit x.index = s.has x := by
  have h := congrArg (fun cs => cs.has x) (CellSet.decode_encode s)
  simpa [CellSet.decode, CellSet.has_ofFunction] using h

private theorem testBit_one_eq_beq (k : Nat) : Nat.testBit 1 k = (k == 0) := by
  cases k with
  | zero => rfl
  | succ k =>
    have hlt : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    rw [Nat.testBit_lt_two_pow hlt]; rfl

private theorem testBit_shiftLeft_one (j k : Nat) : (1 <<< j).testBit k = (j == k) := by
  rw [Nat.testBit_shiftLeft, testBit_one_eq_beq]
  by_cases hle : j ≤ k
  · by_cases heq : j = k
    · subst heq; simp
    · have hne : k - j ≠ 0 := by omega
      simp [hle, beq_false_of_ne hne, beq_false_of_ne heq]
  · have hne : j ≠ k := by omega
    simp [hle, beq_false_of_ne hne]

private theorem and_bit_ne_zero (n k : Nat) : (n &&& (1 <<< k) != 0) = n.testBit k := by
  cases h : n.testBit k with
  | true =>
    have hne : n &&& (1 <<< k) ≠ 0 := by
      intro hz
      have hb := congrArg (fun v => v.testBit k) hz
      rw [Nat.testBit_and, testBit_shiftLeft_one, Nat.zero_testBit, h] at hb
      simp at hb
    simp [hne]
  | false =>
    have hz : n &&& (1 <<< k) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k'
      rw [Nat.testBit_and, testBit_shiftLeft_one, Nat.zero_testBit]
      by_cases hk : k = k'
      · subst hk; simp [h]
      · simp [beq_false_of_ne hk]
    simp [hz]

theorem hasCell10_eq (s : CellSet) (x : Cell10) :
    s.has x = hasCell10 s.encode x := by
  unfold hasCell10
  rw [and_bit_ne_zero, testBit_encode]

private theorem cellsMask_testBit_nat (xs : List Cell10) (k : Nat) :
    (cellsMask xs).testBit k = xs.any (fun x => x.index == k) := by
  have aux : ∀ (l : List Cell10) (acc : Nat),
      (l.foldl (fun u x => u ||| (1 <<< x.index)) acc).testBit k =
        (acc.testBit k || l.any (fun x => x.index == k)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_or, testBit_shiftLeft_one, Bool.or_assoc]
  simpa [cellsMask] using aux xs 0

private theorem cell_index_beq_all :
    (Cell10.all.all fun x => Cell10.all.all fun y => (y.index == x.index) == (x == y)) = true := by
  decide

private theorem cell_mem_all (x : Cell10) : x ∈ Cell10.all := by
  cases x <;> decide

private theorem cell_index_beq (x y : Cell10) : (y.index == x.index) = (x == y) :=
  eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp cell_index_beq_all x (cell_mem_all x)) y (cell_mem_all y))

private theorem cellsMask_testBit (xs : List Cell10) (x : Cell10) :
    (cellsMask xs).testBit x.index = xs.contains x := by
  rw [cellsMask_testBit_nat]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    rw [cell_index_beq]

private theorem cellsMask_testBit_ge (xs : List Cell10) (k : Nat) (hk : 10 ≤ k) :
    (cellsMask xs).testBit k = false := by
  rw [cellsMask_testBit_nat]
  apply List.any_eq_false.mpr
  intro y _
  have hy : y.index < 10 := by cases y <;> decide
  have hne : y.index ≠ k := by omega
  simp [beq_false_of_ne hne]

private theorem testBit_ge_ten_of_lt {n k : Nat} (hn : n < 1024) (hk : 10 ≤ k) :
    n.testBit k = false := by
  have hlt : n < 2 ^ k := Nat.lt_of_lt_of_le hn (by
    have h10 : 1024 = 2 ^ 10 := by decide
    rw [h10]; exact Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

private theorem cell_getD_index_all :
    ((List.range 10).all fun k => (Cell10.all.getD k a).index == k) = true := by
  decide

private theorem exists_cell_of_lt {k : Nat} (hk : k < 10) : ∃ x : Cell10, x.index = k :=
  ⟨Cell10.all.getD k a, eq_of_beq (List.all_eq_true.mp cell_getD_index_all k (List.mem_range.mpr hk))⟩

theorem and_mask_eq_mask (s : CellSet) (xs : List Cell10) :
    (s.encode &&& cellsMask xs == cellsMask xs) = xs.all s.has := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.all_eq_true]
  constructor
  · intro heq x hx
    have hb := congrArg (fun n => n.testBit x.index) heq
    rw [Nat.testBit_and, testBit_encode, cellsMask_testBit_nat] at hb
    have hany : xs.any (fun y => y.index == x.index) = true :=
      List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true _⟩
    simpa [hany] using hb
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, cellsMask_testBit_nat]
    cases ha : xs.any (fun y => y.index == k)
    · simp
    · simp only [Bool.and_true]
      obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp ha
      rw [beq_iff_eq] at hyk
      rw [← hyk, testBit_encode]
      exact hall y hy

theorem and_mask_ne_mask (s : CellSet) (xs : List Cell10) :
    (s.encode &&& cellsMask xs != cellsMask xs) = !xs.all s.has := by
  unfold bne; rw [and_mask_eq_mask]

theorem and_mask_ne_zero (s : CellSet) (xs : List Cell10) :
    (s.encode &&& cellsMask xs != 0) = xs.any s.has := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, List.any_eq_true]
  constructor
  · intro hne
    by_cases hex : ∃ x ∈ xs, s.has x = true
    · exact hex
    · exfalso
      apply hne
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, cellsMask_testBit_nat, Nat.zero_testBit]
      cases ha : xs.any (fun y => y.index == k)
      · simp
      · simp only [Bool.and_true]
        obtain ⟨y, hy, hyk⟩ := List.any_eq_true.mp ha
        rw [beq_iff_eq] at hyk
        rw [← hyk, testBit_encode]
        cases hsy : s.has y
        · rfl
        · exact False.elim (hex ⟨y, hy, hsy⟩)
  · rintro ⟨x, hx, hsx⟩ hz
    have hb := congrArg (fun n => n.testBit x.index) hz
    rw [Nat.testBit_and, testBit_encode, cellsMask_testBit_nat, Nat.zero_testBit, hsx] at hb
    have hany : xs.any (fun y => y.index == x.index) = true :=
      List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true _⟩
    simp [hany] at hb

theorem and_mask_eq_zero (s : CellSet) (xs : List Cell10) :
    (s.encode &&& cellsMask xs == 0) = !xs.any s.has := by
  have h := and_mask_ne_zero s xs
  unfold bne at h
  cases h1 : (s.encode &&& cellsMask xs == 0) <;> cases h2 : xs.any s.has <;> simp_all

theorem encode_ofList (xs : List Cell10) :
    (CellSet.ofList xs).encode = cellsMask xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · obtain ⟨x, rfl⟩ := exists_cell_of_lt hk
    rw [testBit_encode, cellsMask_testBit]
    exact CellSet.has_ofFunction _ x
  · have hge : 10 ≤ k := by omega
    rw [testBit_ge_ten_of_lt (CellSet.encode_lt _) hge, cellsMask_testBit_ge xs k hge]

theorem exactCells_eq (s : CellSet) (xs : List Cell10) :
    RMemory.exactCells s xs = (s.encode == cellsMask xs) := by
  unfold RMemory.exactCells
  rw [← encode_ofList xs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => congrArg CellSet.encode h, CellSet.encode_injective⟩

private theorem range1024_basic_ok :
    (List.range 1024).all (fun n =>
      let s := CellSet.decode n
      (s.encode == n) &&
      (Rules.count s == popcount10 n) &&
      (RMemory.robust s == robust10 n) &&
      (Frame4.all.all fun fr =>
        ((s.transform fr).encode == transform10 fr n) &&
        decide (transform10 fr n < 1024))) = true := by
  decide +kernel

theorem encode_decode (n : Nat) (hn : n < 1024) : (CellSet.decode n).encode = n := by
  have h := List.all_eq_true.mp range1024_basic_ok n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem count_eq_popcount10 (s : CellSet) : Rules.count s = popcount10 s.encode := by
  have h := List.all_eq_true.mp range1024_basic_ok s.encode (List.mem_range.mpr s.encode_lt)
  simp only [CellSet.decode_encode, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem bothCenters_eq (s : CellSet) : RMemory.bothCenters s = bothCenters10 s.encode := by
  have hcm : cellsMask [e, f] = 48 := by decide
  have h := and_mask_eq_mask s [e, f]
  rw [hcm] at h
  simpa [RMemory.bothCenters, bothCenters10] using h.symm

theorem oneCenter_eq (s : CellSet) : RMemory.oneCenter s = oneCenter10 s.encode := by
  unfold RMemory.oneCenter oneCenter10
  have he : s.has e = (s.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq s e
  have hf : s.has f = (s.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq s f
  rw [he, hf]

theorem supported_eq (s : CellSet) : RMemory.supported s = supported10 s.encode := by
  have hcm : cellsMask [d, g] = 72 := by decide
  have h := and_mask_ne_zero s [d, g]
  rw [hcm] at h
  simpa [RMemory.supported, supported10] using h.symm

theorem robust_eq (s : CellSet) : RMemory.robust s = robust10 s.encode := by
  have h := List.all_eq_true.mp range1024_basic_ok s.encode (List.mem_range.mpr s.encode_lt)
  simp only [CellSet.decode_encode, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem transform_encode (fr : Frame4) (s : CellSet) :
    (s.transform fr).encode = transform10 fr s.encode := by
  have h := List.all_eq_true.mp range1024_basic_ok s.encode (List.mem_range.mpr s.encode_lt)
  simp only [CellSet.decode_encode, Bool.and_eq_true] at h
  have hfr : fr ∈ Frame4.all := by cases fr <;> decide
  have hf := List.all_eq_true.mp h.2 fr hfr
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.1

theorem transform10_lt (fr : Frame4) {m : Nat} (hm : m < 1024) :
    transform10 fr m < 1024 := by
  have h := List.all_eq_true.mp range1024_basic_ok m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true] at h
  have hfr : fr ∈ Frame4.all := by cases fr <;> decide
  have hf := List.all_eq_true.mp h.2 fr hfr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.2

private theorem maskOfPairs_testBit (pairs : List (Nat × Nat)) (att k : Nat) :
    (maskOfPairs pairs att).testBit k =
      pairs.any (fun pr => (att &&& pr.1 == pr.1) && pr.2.testBit k) := by
  have aux : ∀ (l : List (Nat × Nat)) (acc : Nat),
      (l.foldl (fun a pr => if att &&& pr.1 == pr.1 then a ||| pr.2 else a) acc).testBit k =
        (acc.testBit k || l.any (fun pr => (att &&& pr.1 == pr.1) && pr.2.testBit k)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons pr rest ih =>
      intro acc
      rw [List.foldl_cons, ih, List.any_cons]
      cases hcond : (att &&& pr.1 == pr.1)
      · simp
      · simp only [↓reduceIte, Nat.testBit_or, Bool.true_and, Bool.or_assoc]
  simpa [maskOfPairs] using aux pairs 0

private theorem pairs_any_testBit (raw : List (List Cell10 × Cell10))
    (pairs : List (Nat × Nat))
    (heq : pairs = raw.map (fun pr => (cellsMask pr.1, 1 <<< pr.2.index)))
    (att : CellSet) (x : Cell10) :
    (raw.any fun pr => pr.2 == x && RMemory.hasAll att pr.1) =
      (maskOfPairs pairs att.encode).testBit x.index := by
  rw [maskOfPairs_testBit, heq, List.any_map]
  apply List.any_congr rfl
  intro pr
  change (pr.2 == x && RMemory.hasAll att pr.1) =
    ((att.encode &&& cellsMask pr.1 == cellsMask pr.1) && (1 <<< pr.2.index).testBit x.index)
  unfold RMemory.hasAll
  rw [and_mask_eq_mask, testBit_shiftLeft_one, Bool.and_comm, cell_index_beq x pr.2]
  have hsym : (pr.2 == x) = (x == pr.2) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm
  rw [hsym]

private theorem ejectionPairs10_eq :
    ejectionPairs10 = RMemory.ejectionPairs.map (fun pr => (cellsMask pr.1, 1 <<< pr.2.index)) := by
  decide

private theorem threatMask10_testBit (att : CellSet) (x : Cell10) :
    (RMemory.ejectionPairs.any fun (pair, v) => v == x && RMemory.hasAll att pair) =
      (threatMask10 att.encode).testBit x.index :=
  pairs_any_testBit RMemory.ejectionPairs ejectionPairs10 ejectionPairs10_eq att x

theorem disjoint_eq (bl gr : CellSet) (tu : Player) :
    Rules.disjoint ⟨bl, gr, tu⟩ = disjoint10 bl.encode gr.encode := by
  apply Bool.eq_iff_iff.mpr
  unfold Rules.disjoint disjoint10
  rw [List.all_eq_true, beq_iff_eq]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 10
    · obtain ⟨x, rfl⟩ := exists_cell_of_lt hk
      have hx : x ∈ Cell10.all := by cases x <;> decide
      have h := hall x hx
      rw [testBit_encode, testBit_encode]
      cases hb : bl.has x <;> cases hg : gr.has x <;> simp_all
    · rw [testBit_ge_ten_of_lt bl.encode_lt (by omega), Bool.false_and]
  · intro hz x _
    have hb := congrArg (fun n => n.testBit x.index) hz
    rw [Nat.testBit_and, testBit_encode, testBit_encode, Nat.zero_testBit] at hb
    rw [hb]; rfl

theorem liveBoard_eq (s : Board) :
    Rules.liveBoard s = live10 s.black.encode s.gray.encode := by
  rcases s with ⟨bl, gr, tu⟩
  unfold Rules.liveBoard live10
  rw [disjoint_eq, count_eq_popcount10, count_eq_popcount10]
  rfl

theorem validBoard_eq (s : Board) :
    Rules.validBoard s = valid10 s.black.encode s.gray.encode s.turn := by
  rcases s with ⟨bl, gr, tu⟩
  unfold Rules.validBoard valid10
  rw [liveBoard_eq, disjoint_eq, count_eq_popcount10, count_eq_popcount10]
  rfl

theorem boardWinner_eq (s : Board) :
    Rules.boardWinner s = winner10 s.black.encode s.gray.encode := by
  unfold Rules.boardWinner winner10
  rw [count_eq_popcount10, count_eq_popcount10]

private theorem replace_has (s : CellSet) (rem add : List Cell10) (x : Cell10) :
    (Rules.replace s rem add).has x = ((s.has x && !rem.contains x) || add.contains x) :=
  CellSet.has_ofFunction _ x

theorem replace_encode (s : CellSet) (rem add : List Cell10) :
    (Rules.replace s rem add).encode = replace10 s.encode (cellsMask rem) (cellsMask add) := by
  have h1023 : ∀ k, (1023 : Nat).testBit k = decide (k < 10) := by
    intro k
    have hlt : 1023 = 2 ^ 10 - 1 := by decide
    rw [hlt]
    exact Nat.testBit_two_pow_sub_one 10 k
  apply Nat.eq_of_testBit_eq
  intro k
  unfold replace10
  by_cases hk : k < 10
  · obtain ⟨x, rfl⟩ := exists_cell_of_lt hk
    rw [testBit_encode, replace_has, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      testBit_encode, h1023, cellsMask_testBit, cellsMask_testBit]
    have hxlt : x.index < 10 := hk
    simp [hxlt]
  · have hge : 10 ≤ k := by omega
    rw [testBit_ge_ten_of_lt (CellSet.encode_lt _) hge, Nat.testBit_or, Nat.testBit_and,
      testBit_ge_ten_of_lt s.encode_lt hge, cellsMask_testBit_ge add k hge]
    rfl

theorem replace_eq_decode (s : CellSet) (rem add : List Cell10) :
    Rules.replace s rem add = CellSet.decode (replace10 s.encode (cellsMask rem) (cellsMask add)) := by
  rw [← replace_encode, CellSet.decode_encode]

private theorem imm10_eq_any (own opp : CellSet) :
    (RMemory.ejectionPairs.any fun pr => RMemory.hasAll own pr.1 && opp.has pr.2) =
      imm10 own.encode opp.encode := by
  have h1 : (RMemory.ejectionPairs.any fun pr => RMemory.hasAll own pr.1 && opp.has pr.2) =
      ejectionPairs10.any (fun pr => (own.encode &&& pr.1 == pr.1) && (opp.encode &&& pr.2 != 0)) := by
    rw [ejectionPairs10_eq, List.any_map]
    apply List.any_congr rfl
    intro pr
    change (RMemory.hasAll own pr.1 && opp.has pr.2) =
      ((own.encode &&& cellsMask pr.1 == cellsMask pr.1) && (opp.encode &&& (1 <<< pr.2.index) != 0))
    unfold RMemory.hasAll
    rw [and_mask_eq_mask, hasCell10_eq]; rfl
  rw [h1]
  unfold ejectionPairs10 imm10
  simp only [List.any_cons, List.any_nil, Bool.or_false]

theorem immediate_first_eq (bl gr : CellSet) :
    RMemory.immediate ⟨bl, gr, .first⟩ = imm10 bl.encode gr.encode :=
  imm10_eq_any bl gr

theorem immediate_second_eq (bl gr : CellSet) :
    RMemory.immediate ⟨bl, gr, .second⟩ = imm10 gr.encode bl.encode :=
  imm10_eq_any gr bl

theorem immediate_eq (s : Board) :
    RMemory.immediate s =
      if s.turn == .first then imm10 s.black.encode s.gray.encode
      else imm10 s.gray.encode s.black.encode := by
  rcases s with ⟨bl, gr, tu⟩
  cases tu
  · exact immediate_first_eq bl gr
  · exact immediate_second_eq bl gr

theorem victimsCount10_eq (bl gr : CellSet) :
    (Cell10.all.filter fun victim => bl.has victim &&
      RMemory.ejectionPairs.any fun (pair, v) => v == victim && RMemory.hasAll gr pair).length =
      victimsCount10 bl.encode gr.encode := by
  have hlt : victimsMask10 bl.encode gr.encode < 1024 := by
    unfold victimsMask10
    have hle : bl.encode &&& threatMask10 gr.encode ≤ bl.encode := Nat.and_le_left
    exact Nat.lt_of_le_of_lt hle bl.encode_lt
  have hdec : (CellSet.decode (victimsMask10 bl.encode gr.encode)).encode =
      victimsMask10 bl.encode gr.encode := encode_decode _ hlt
  have hcnt := count_eq_popcount10 (CellSet.decode (victimsMask10 bl.encode gr.encode))
  rw [hdec] at hcnt
  unfold victimsCount10
  rw [← hcnt]
  unfold Rules.count
  congr 1
  apply List.filter_congr
  intro victim _
  rw [CellSet.decode, CellSet.has_ofFunction, victimsMask10, Nat.testBit_and,
    testBit_encode, threatMask10_testBit]

theorem triples_map_encode : XFoundation.triples.map CellSet.encode = tripleMasks := by
  decide +kernel

theorem triples_eq_decode : XFoundation.triples = tripleMasks.map CellSet.decode := by
  rw [← triples_map_encode, List.map_map]
  have h : (CellSet.decode ∘ CellSet.encode) = id := by
    funext s; exact CellSet.decode_encode s
  rw [h, List.map_id]

private theorem tripleMasks_props_ok :
    tripleMasks.all (fun m => decide (m < 1024) && decide (colexRank10 m < 120)) = true := by
  decide +kernel

theorem tripleMasks_lt {m : Nat} (hm : m ∈ tripleMasks) : m < 1024 := by
  have h := List.all_eq_true.mp tripleMasks_props_ok m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem colexRank10_lt {m : Nat} (hm : m ∈ tripleMasks) : colexRank10 m < 120 := by
  have h := List.all_eq_true.mp tripleMasks_props_ok m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inOrbit10_eq (seeds : List Board) (s : Board) (ht : ∀ sd ∈ seeds, sd.turn = s.turn) :
    (Frame4.all.any fun sym => seeds.any fun seed => transform sym s == seed) =
      inOrbit10 (seeds.map fun sd => (sd.black.encode, sd.gray.encode)) s.black.encode s.gray.encode := by
  unfold inOrbit10
  apply List.any_congr rfl
  intro sym
  dsimp only
  rw [List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  have hmem : ∀ sd ∈ seeds,
      (transform sym s == sd) =
        (transform10 sym s.black.encode == sd.black.encode &&
         transform10 sym s.gray.encode == sd.gray.encode) := by
    intro sd hsd
    rw [← transform_encode sym s.black, ← transform_encode sym s.gray]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    rcases s with ⟨bl, gr, tu⟩
    rcases sd with ⟨sbl, sgr, stu⟩
    have hteq : stu = tu := ht ⟨sbl, sgr, stu⟩ hsd
    subst hteq
    unfold transform
    constructor
    · intro h; injection h with hb hg; exact ⟨congrArg CellSet.encode hb, congrArg CellSet.encode hg⟩
    · rintro ⟨hb, hg⟩
      rw [CellSet.encode_injective hb, CellSet.encode_injective hg]
  constructor
  · rintro ⟨sd, hsd, hEq⟩
    exact ⟨sd, hsd, by change (transform10 sym s.black.encode == sd.black.encode && transform10 sym s.gray.encode == sd.gray.encode) = true; rw [← hmem sd hsd]; exact hEq⟩
  · rintro ⟨sd, hsd, hEq⟩
    exact ⟨sd, hsd, by rw [hmem sd hsd]; exact hEq⟩

/-! ### 3. 112-template 10-bit move generator & per-mover pre-filtered steps -/

structure Step10 where
  cellsM : Nat
  entM : Nat
  keepOwn : Nat
  addOwn : Nat
  canPush : Bool
  blockM : Nat
  remG : Nat
  addG : Nat
  ejects : Bool

private def step10Eq (u v : Step10) : Bool :=
  u.cellsM == v.cellsM && u.entM == v.entM && u.keepOwn == v.keepOwn &&
  u.addOwn == v.addOwn && u.canPush == v.canPush && u.blockM == v.blockM &&
  u.remG == v.remG && u.addG == v.addG && u.ejects == v.ejects

private theorem step10Eq_eq {u v : Step10} (h : step10Eq u v = true) : u = v := by
  rcases u with ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩
  rcases v with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩
  simp only [step10Eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

private def listStep10Eq : List Step10 → List Step10 → Bool
  | [], [] => true
  | u :: us, v :: vs => step10Eq u v && listStep10Eq us vs
  | _, _ => false

private theorem listStep10Eq_eq : ∀ {us vs : List Step10}, listStep10Eq us vs = true → us = vs
  | [], [], _ => rfl
  | u :: us, v :: vs, heq => by
    simp only [listStep10Eq, Bool.and_eq_true] at heq
    rw [step10Eq_eq heq.1, listStep10Eq_eq heq.2]
  | [], _ :: _, heq => by cases heq
  | _ :: _, [], heq => by cases heq

private def compilePush10 (len : Nat) (dir : Int × Int) (front : Cell10) :
    Bool × Nat × Nat × Nat × Bool :=
  if 2 ≤ len then
    let fm := 1 <<< front.index
    match Rules.neighbor front dir with
    | none => (true, 0, fm, 0, true)
    | some c2 =>
      let m2 := 1 <<< c2.index
      (true, m2, fm, m2, false)
  else (false, 0, 0, 0, false)

private def pushSpec10 (grp : Rules.Segment) (dir : Int × Int) (entering : List Cell10) :
    Bool × Nat × Nat × Nat × Bool :=
  let inline := match grp.axis with
    | some ax => dir == ax || dir == (-ax.1, -ax.2)
    | none => false
  if !inline then (false, 0, 0, 0, false)
  else match entering with
    | [front] => compilePush10 grp.cells.length dir front
    | _ => (false, 0, 0, 0, false)

private def compileStep10 (grp : Rules.Segment) (dir : Int × Int) : Option Step10 :=
  match grp.cells.mapM (fun x => Rules.neighbor x dir) with
  | none => none
  | some dest =>
    let entering := dest.filter fun x => !grp.cells.contains x
    let cellsM := cellsMask grp.cells
    let entM := cellsMask entering
    let keepOwn := 1023 ^^^ cellsM
    let addOwn := cellsMask dest
    let (canPush, blockM, remG, addG, ejects) := pushSpec10 grp dir entering
    some ⟨cellsM, entM, keepOwn, addOwn, canPush, blockM, remG, addG, ejects⟩

def steps10 : List Step10 := [
  ⟨1, 2, 1022, 2, false, 0, 0, 0, false⟩,
  ⟨1, 16, 1022, 16, false, 0, 0, 0, false⟩,
  ⟨1, 8, 1022, 8, false, 0, 0, 0, false⟩,
  ⟨2, 4, 1021, 4, false, 0, 0, 0, false⟩,
  ⟨2, 32, 1021, 32, false, 0, 0, 0, false⟩,
  ⟨2, 16, 1021, 16, false, 0, 0, 0, false⟩,
  ⟨2, 1, 1021, 1, false, 0, 0, 0, false⟩,
  ⟨4, 64, 1019, 64, false, 0, 0, 0, false⟩,
  ⟨4, 32, 1019, 32, false, 0, 0, 0, false⟩,
  ⟨4, 2, 1019, 2, false, 0, 0, 0, false⟩,
  ⟨8, 16, 1015, 16, false, 0, 0, 0, false⟩,
  ⟨8, 128, 1015, 128, false, 0, 0, 0, false⟩,
  ⟨8, 1, 1015, 1, false, 0, 0, 0, false⟩,
  ⟨16, 32, 1007, 32, false, 0, 0, 0, false⟩,
  ⟨16, 256, 1007, 256, false, 0, 0, 0, false⟩,
  ⟨16, 128, 1007, 128, false, 0, 0, 0, false⟩,
  ⟨16, 8, 1007, 8, false, 0, 0, 0, false⟩,
  ⟨16, 1, 1007, 1, false, 0, 0, 0, false⟩,
  ⟨16, 2, 1007, 2, false, 0, 0, 0, false⟩,
  ⟨32, 64, 991, 64, false, 0, 0, 0, false⟩,
  ⟨32, 512, 991, 512, false, 0, 0, 0, false⟩,
  ⟨32, 256, 991, 256, false, 0, 0, 0, false⟩,
  ⟨32, 16, 991, 16, false, 0, 0, 0, false⟩,
  ⟨32, 2, 991, 2, false, 0, 0, 0, false⟩,
  ⟨32, 4, 991, 4, false, 0, 0, 0, false⟩,
  ⟨64, 512, 959, 512, false, 0, 0, 0, false⟩,
  ⟨64, 32, 959, 32, false, 0, 0, 0, false⟩,
  ⟨64, 4, 959, 4, false, 0, 0, 0, false⟩,
  ⟨128, 256, 895, 256, false, 0, 0, 0, false⟩,
  ⟨128, 8, 895, 8, false, 0, 0, 0, false⟩,
  ⟨128, 16, 895, 16, false, 0, 0, 0, false⟩,
  ⟨256, 512, 767, 512, false, 0, 0, 0, false⟩,
  ⟨256, 128, 767, 128, false, 0, 0, 0, false⟩,
  ⟨256, 16, 767, 16, false, 0, 0, 0, false⟩,
  ⟨256, 32, 767, 32, false, 0, 0, 0, false⟩,
  ⟨512, 256, 511, 256, false, 0, 0, 0, false⟩,
  ⟨512, 32, 511, 32, false, 0, 0, 0, false⟩,
  ⟨512, 64, 511, 64, false, 0, 0, 0, false⟩,
  ⟨3, 4, 1020, 6, true, 0, 4, 0, true⟩,
  ⟨3, 48, 1020, 48, false, 0, 0, 0, false⟩,
  ⟨3, 24, 1020, 24, false, 0, 0, 0, false⟩,
  ⟨7, 112, 1016, 112, false, 0, 0, 0, false⟩,
  ⟨7, 56, 1016, 56, false, 0, 0, 0, false⟩,
  ⟨17, 34, 1006, 34, false, 0, 0, 0, false⟩,
  ⟨17, 256, 1006, 272, true, 0, 256, 0, true⟩,
  ⟨17, 136, 1006, 136, false, 0, 0, 0, false⟩,
  ⟨273, 546, 750, 546, false, 0, 0, 0, false⟩,
  ⟨9, 18, 1014, 18, false, 0, 0, 0, false⟩,
  ⟨9, 144, 1014, 144, false, 0, 0, 0, false⟩,
  ⟨6, 96, 1017, 96, false, 0, 0, 0, false⟩,
  ⟨6, 48, 1017, 48, false, 0, 0, 0, false⟩,
  ⟨6, 1, 1017, 3, true, 0, 1, 0, true⟩,
  ⟨34, 68, 989, 68, false, 0, 0, 0, false⟩,
  ⟨34, 512, 989, 544, true, 0, 512, 0, true⟩,
  ⟨34, 272, 989, 272, false, 0, 0, 0, false⟩,
  ⟨34, 17, 989, 17, false, 0, 0, 0, false⟩,
  ⟨546, 273, 477, 273, false, 0, 0, 0, false⟩,
  ⟨18, 36, 1005, 36, false, 0, 0, 0, false⟩,
  ⟨18, 288, 1005, 288, false, 0, 0, 0, false⟩,
  ⟨18, 128, 1005, 144, true, 0, 128, 0, true⟩,
  ⟨18, 9, 1005, 9, false, 0, 0, 0, false⟩,
  ⟨146, 292, 877, 292, false, 0, 0, 0, false⟩,
  ⟨68, 544, 955, 544, false, 0, 0, 0, false⟩,
  ⟨68, 34, 955, 34, false, 0, 0, 0, false⟩,
  ⟨36, 576, 987, 576, false, 0, 0, 0, false⟩,
  ⟨36, 256, 987, 288, true, 0, 256, 0, true⟩,
  ⟨36, 18, 987, 18, false, 0, 0, 0, false⟩,
  ⟨292, 146, 731, 146, false, 0, 0, 0, false⟩,
  ⟨24, 32, 999, 48, true, 64, 32, 64, false⟩,
  ⟨24, 384, 999, 384, false, 0, 0, 0, false⟩,
  ⟨24, 3, 999, 3, false, 0, 0, 0, false⟩,
  ⟨56, 64, 967, 112, true, 0, 64, 0, true⟩,
  ⟨56, 896, 967, 896, false, 0, 0, 0, false⟩,
  ⟨56, 7, 967, 7, false, 0, 0, 0, false⟩,
  ⟨136, 272, 887, 272, false, 0, 0, 0, false⟩,
  ⟨136, 17, 887, 17, false, 0, 0, 0, false⟩,
  ⟨48, 64, 975, 96, true, 0, 64, 0, true⟩,
  ⟨48, 768, 975, 768, false, 0, 0, 0, false⟩,
  ⟨48, 384, 975, 384, false, 0, 0, 0, false⟩,
  ⟨48, 8, 975, 24, true, 0, 8, 0, true⟩,
  ⟨48, 3, 975, 3, false, 0, 0, 0, false⟩,
  ⟨48, 6, 975, 6, false, 0, 0, 0, false⟩,
  ⟨112, 896, 911, 896, false, 0, 0, 0, false⟩,
  ⟨112, 8, 911, 56, true, 0, 8, 0, true⟩,
  ⟨112, 7, 911, 7, false, 0, 0, 0, false⟩,
  ⟨272, 544, 751, 544, false, 0, 0, 0, false⟩,
  ⟨272, 136, 751, 136, false, 0, 0, 0, false⟩,
  ⟨272, 1, 751, 17, true, 0, 1, 0, true⟩,
  ⟨272, 34, 751, 34, false, 0, 0, 0, false⟩,
  ⟨144, 288, 879, 288, false, 0, 0, 0, false⟩,
  ⟨144, 9, 879, 9, false, 0, 0, 0, false⟩,
  ⟨144, 2, 879, 18, true, 0, 2, 0, true⟩,
  ⟨96, 768, 927, 768, false, 0, 0, 0, false⟩,
  ⟨96, 16, 927, 48, true, 8, 16, 8, false⟩,
  ⟨96, 6, 927, 6, false, 0, 0, 0, false⟩,
  ⟨544, 272, 479, 272, false, 0, 0, 0, false⟩,
  ⟨544, 2, 479, 34, true, 0, 2, 0, true⟩,
  ⟨544, 68, 479, 68, false, 0, 0, 0, false⟩,
  ⟨288, 576, 735, 576, false, 0, 0, 0, false⟩,
  ⟨288, 144, 735, 144, false, 0, 0, 0, false⟩,
  ⟨288, 18, 735, 18, false, 0, 0, 0, false⟩,
  ⟨288, 4, 735, 36, true, 0, 4, 0, true⟩,
  ⟨576, 288, 447, 288, false, 0, 0, 0, false⟩,
  ⟨576, 36, 447, 36, false, 0, 0, 0, false⟩,
  ⟨384, 512, 639, 768, true, 0, 512, 0, true⟩,
  ⟨384, 24, 639, 24, false, 0, 0, 0, false⟩,
  ⟨384, 48, 639, 48, false, 0, 0, 0, false⟩,
  ⟨896, 56, 127, 56, false, 0, 0, 0, false⟩,
  ⟨896, 112, 127, 112, false, 0, 0, 0, false⟩,
  ⟨768, 128, 255, 384, true, 0, 128, 0, true⟩,
  ⟨768, 48, 255, 48, false, 0, 0, 0, false⟩,
  ⟨768, 96, 255, 96, false, 0, 0, 0, false⟩
]

private theorem steps10_eq_bool :
    listStep10Eq steps10
      (Rules.segments.flatMap fun grp => Rules.directions.filterMap fun dir => compileStep10 grp dir) = true := by
  decide +kernel

private theorem steps10_eq :
    steps10 =
      (Rules.segments.flatMap fun grp => Rules.directions.filterMap fun dir => compileStep10 grp dir) :=
  listStep10Eq_eq steps10_eq_bool

/-- Result of one 10-bit move from mover-relative `(own, opp)`: `(own', opp', isLive)`. -/
def applyStep10 (st : Step10) (own opp : Nat) : Option (Nat × Nat × Bool) :=
  if own &&& st.cellsM != st.cellsM then none
  else if own &&& st.entM != 0 then none
  else
    let own' := (own &&& st.keepOwn) ||| st.addOwn
    if opp &&& st.entM == 0 then some (own', opp, true)
    else if !st.canPush then none
    else if (own ||| opp) &&& st.blockM != 0 then none
    else some (own', (opp &&& (1023 ^^^ st.remG)) ||| st.addG, !st.ejects)

def rawSuccs10 (own opp : Nat) : List (Nat × Nat × Bool) :=
  steps10.filterMap fun st => applyStep10 st own opp

def succs10 (own opp : Nat) : List (Nat × Nat × Bool) :=
  match rawSuccs10 own opp with
  | [] => [(own, opp, true)]
  | ps => ps

def dedupSuccs10 (own opp : Nat) : List (Nat × Nat × Bool) :=
  (succs10 own opp).eraseDups

/-- Per-mover-triple pre-filtered step: only ~12–16 steps survive per `own` (vs 112). -/
structure MoverStep10 where
  entM : Nat
  own' : Nat
  canPush : Bool
  blockM : Nat
  remG : Nat
  addG : Nat
  ejects : Bool

def moverStepsOf (own : Nat) : List MoverStep10 :=
  steps10.filterMap fun st =>
    if own &&& st.cellsM != st.cellsM then none
    else if own &&& st.entM != 0 then none
    else some ⟨st.entM, (own &&& st.keepOwn) ||| st.addOwn, st.canPush, st.blockM, st.remG, st.addG, st.ejects⟩

def applyMoverStep10 (ms : MoverStep10) (own opp : Nat) : Option (Nat × Nat × Bool) :=
  if opp &&& ms.entM == 0 then some (ms.own', opp, true)
  else if !ms.canPush then none
  else if (own ||| opp) &&& ms.blockM != 0 then none
  else some (ms.own', (opp &&& (1023 ^^^ ms.remG)) ||| ms.addG, !ms.ejects)

def rawSuccsFrom (msteps : List MoverStep10) (own opp : Nat) : List (Nat × Nat × Bool) :=
  msteps.filterMap fun ms => applyMoverStep10 ms own opp

def succsFrom (msteps : List MoverStep10) (own opp : Nat) : List (Nat × Nat × Bool) :=
  match rawSuccsFrom msteps own opp with
  | [] => [(own, opp, true)]
  | ps => ps

theorem rawSuccsFrom_eq (own opp : Nat) :
    rawSuccsFrom (moverStepsOf own) own opp = rawSuccs10 own opp := by
  unfold rawSuccsFrom moverStepsOf rawSuccs10
  suffices ∀ (l : List Step10),
      (l.filterMap fun st =>
        if own &&& st.cellsM != st.cellsM then none
        else if own &&& st.entM != 0 then none
        else some ⟨st.entM, (own &&& st.keepOwn) ||| st.addOwn, st.canPush, st.blockM, st.remG, st.addG, st.ejects⟩).filterMap
        (fun ms => applyMoverStep10 ms own opp) =
      l.filterMap (fun st => applyStep10 st own opp) from this steps10
  intro l
  induction l with
  | nil => rfl
  | cons st sts ih =>
    simp only [List.filterMap_cons]
    have hhd :
        (match (if own &&& st.cellsM != st.cellsM then none
                else if own &&& st.entM != 0 then none
                else some (MoverStep10.mk st.entM ((own &&& st.keepOwn) ||| st.addOwn) st.canPush st.blockM st.remG st.addG st.ejects)) with
         | none => none
         | some ms => applyMoverStep10 ms own opp) = applyStep10 st own opp := by
      unfold applyStep10 applyMoverStep10
      cases (own &&& st.cellsM != st.cellsM) <;> cases (own &&& st.entM != 0) <;> rfl
    cases hm : (if own &&& st.cellsM != st.cellsM then none
                else if own &&& st.entM != 0 then none
                else some (MoverStep10.mk st.entM ((own &&& st.keepOwn) ||| st.addOwn) st.canPush st.blockM st.remG st.addG st.ejects)) with
    | none => rw [hm] at hhd; rw [← hhd]; exact ih
    | some ms =>
      rw [hm] at hhd
      simp only [List.filterMap_cons, hhd]
      cases applyStep10 st own opp with
      | none => exact ih
      | some v => simp only [ih]

theorem succsFrom_eq (own opp : Nat) :
    succsFrom (moverStepsOf own) own opp = succs10 own opp := by
  unfold succsFrom succs10
  rw [rawSuccsFrom_eq]

def decodeNext (turn : Player) (p : Nat × Nat × Bool) : Board :=
  match turn with
  | .first => ⟨CellSet.decode p.1, CellSet.decode p.2.1, .second⟩
  | .second => ⟨CellSet.decode p.2.1, CellSet.decode p.1, .first⟩

def fastRawTargets (s : Board) : List Board :=
  if live10 s.black.encode s.gray.encode then
    (rawSuccs10 (Rules.own s).encode (Rules.opponent s).encode).map (decodeNext s.turn)
  else []

def fastSuccBoards (s : Board) : List Board :=
  if live10 s.black.encode s.gray.encode then
    (succs10 (Rules.own s).encode (Rules.opponent s).encode).map (decodeNext s.turn)
  else []

/-! ### 4. Self-contained validity & exact move-generator equivalence (no `RawValidity` import, no `Rules.scan.eq_*`) -/

private def checkLivePair10 (msteps : List MoverStep10) (own opp : Nat) : Bool :=
  if own &&& opp != 0 then true
  else
    let raw := rawSuccsFrom msteps own opp
    (raw.all fun p =>
      (p.1 &&& p.2.1 == 0) &&
      (if p.2.1 == opp then p.2.2
       else decide (p.2.1 < 1024) &&
         (if p.2.2 then popcount10 p.2.1 == 3 else popcount10 p.2.1 == 2))) &&
    ((raw.any fun p => !p.2.2) == imm10 own opp)

private theorem all_livePairs10_ok :
    (tripleMasks.all fun own =>
      let msteps := moverStepsOf own
      (msteps.all fun ms => decide (ms.own' < 1024) && (popcount10 ms.own' == 3)) &&
      (tripleMasks.all fun opp => checkLivePair10 msteps own opp)) = true := by
  decide +kernel

private theorem mem_tripleMasks_of_popcount {m : Nat} (hm : m < 1024) (hc : popcount10 m = 3) :
    m ∈ tripleMasks := by
  have hcnt : Rules.count (CellSet.decode m) = 3 := by
    rw [count_eq_popcount10, encode_decode m hm, hc]
  have hmem : CellSet.decode m ∈ XFoundation.triples := XFoundation.triple_cover _ hcnt
  rw [← triples_map_encode]
  exact List.mem_map.mpr ⟨CellSet.decode m, hmem, encode_decode m hm⟩

private theorem checkLivePair10_at {own opp : Nat} (ho : own < 1024) (hw : opp < 1024)
    (hl : live10 own opp = true) :
    ((moverStepsOf own).all fun ms => decide (ms.own' < 1024) && (popcount10 ms.own' == 3)) = true ∧
    ((rawSuccs10 own opp).all fun p =>
      (p.1 &&& p.2.1 == 0) &&
      (if p.2.1 == opp then p.2.2
       else decide (p.2.1 < 1024) &&
         (if p.2.2 then popcount10 p.2.1 == 3 else popcount10 p.2.1 == 2))) = true ∧
    ((rawSuccs10 own opp).any fun p => !p.2.2) = imm10 own opp := by
  simp only [live10, Bool.and_eq_true, beq_iff_eq] at hl
  have hoM := mem_tripleMasks_of_popcount ho hl.1.2
  have hwM := mem_tripleMasks_of_popcount hw hl.2
  have h1 := List.all_eq_true.mp all_livePairs10_ok own hoM
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 opp hwM
  unfold checkLivePair10 at h2
  rw [rawSuccsFrom_eq, hl.1.1] at h2
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
  exact ⟨h1.1, h2.1, eq_of_beq h2.2⟩

theorem succs10_bounds {own opp : Nat} (ho : own < 1024) (hw : opp < 1024) (hl : live10 own opp = true)
    {p : Nat × Nat × Bool} (hp : p ∈ succs10 own opp) :
    p.1 < 1024 ∧ p.2.1 < 1024 ∧ (p.1 &&& p.2.1 = 0) ∧
      popcount10 p.1 = 3 ∧ (if p.2.2 then popcount10 p.2.1 = 3 else popcount10 p.2.1 = 2) := by
  unfold succs10 at hp
  cases hr : rawSuccs10 own opp with
  | nil =>
    rw [hr] at hp
    have heq := List.mem_singleton.mp hp
    subst heq
    simp only [live10, Bool.and_eq_true, beq_iff_eq] at hl
    exact ⟨ho, hw, hl.1.1, hl.1.2, hl.2⟩
  | cons hd tl =>
    rw [hr] at hp
    have hmem : p ∈ rawSuccs10 own opp := by rw [hr]; exact hp
    obtain ⟨hmOk, hall, _⟩ := checkLivePair10_at ho hw hl
    have hmemF : p ∈ rawSuccsFrom (moverStepsOf own) own opp := by rw [rawSuccsFrom_eq]; exact hmem
    unfold rawSuccsFrom at hmemF
    obtain ⟨ms, hms, hres⟩ := List.mem_filterMap.mp hmemF
    have hp1eq : p.1 = ms.own' := by
      unfold applyMoverStep10 at hres
      split at hres
      · exact (congrArg Prod.fst (Option.some.inj hres)).symm
      · split at hres
        · cases hres
        · split at hres
          · cases hres
          · exact (congrArg Prod.fst (Option.some.inj hres)).symm
    have hmsOk := List.all_eq_true.mp hmOk ms hms
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmsOk
    have hpOk := List.all_eq_true.mp hall p hmem
    simp only [Bool.and_eq_true] at hpOk
    have hliveOpp : popcount10 opp = 3 := by
      simp only [live10, Bool.and_eq_true, beq_iff_eq] at hl; exact hl.2
    refine ⟨hp1eq ▸ hmsOk.1, ?_, eq_of_beq hpOk.1, hp1eq ▸ hmsOk.2, ?_⟩
    · cases heq : (p.2.1 == opp)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpOk
        exact hpOk.2.1
      · rw [eq_of_beq heq]; exact hw
    · cases heq : (p.2.1 == opp)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpOk
        cases hp22 : p.2.2 <;> simp only [hp22, ↓reduceIte, Bool.false_eq_true] at hpOk ⊢ <;> exact eq_of_beq hpOk.2.2
      · simp only [heq, ↓reduceIte] at hpOk
        rw [hpOk.2, eq_of_beq heq]; exact hliveOpp

private def stepPairOk10 (grp : Rules.Segment) (dir : Int × Int) : Bool :=
  match grp.cells.mapM (fun x => Rules.neighbor x dir) with
  | none => true
  | some dest =>
    let entering := dest.filter fun x => !grp.cells.contains x
    match grp.axis with
    | none => true
    | some ax =>
      if !(dir == ax || dir == (-ax.1, -ax.2)) then true
      else
        match entering with
        | [front] =>
          (grp.cells.length == 2 || grp.cells.length == 3) &&
          (if grp.cells.length == 3 then (Rules.neighbor front dir).isNone else true)
        | _ => true

private theorem all_stepPairs10_ok :
    (Rules.segments.all fun grp => Rules.directions.all fun dir => stepPairOk10 grp dir) = true := by
  decide +kernel

-- Local rfl helpers so Rules.scan.eq_* / Rules.applySegment.eq_* are NEVER referenced!
private theorem scan_some (other : CellSet) (dir : Int × Int) (fuel : Nat) (x : Cell10) :
    Rules.scan other dir (fuel + 1) (some x) =
      if other.has x then
        (Rules.scan other dir fuel (Rules.neighbor x dir)).map fun pr => (x :: pr.1, pr.2)
      else some ([], some x) := rfl

private theorem scan_none (other : CellSet) (dir : Int × Int) (fuel : Nat) :
    Rules.scan other dir (fuel + 1) none = some ([], none) := rfl

private theorem applySegment_def (s : Board) (grp : Rules.Segment) (dir : Int × Int) :
    Rules.applySegment s grp dir =
      (let p := Rules.own s
       let w := Rules.opponent s
       if !grp.cells.all p.has then none
       else (grp.cells.mapM fun x => Rules.neighbor x dir).bind fun dest =>
         let entering := dest.filter fun x => !grp.cells.contains x
         if entering.any p.has then none
         else
           let own' := Rules.replace p grp.cells dest
           let record (other' : CellSet) :=
             if s.turn == .first then (own', other') else (other', own')
           if !entering.any w.has then some (record w)
           else grp.axis.bind fun axis =>
             if !(dir == axis || dir == (-axis.1, -axis.2)) then none
             else match entering with
               | [front] =>
                 (Rules.scan w dir 10 (some front)).bind fun pr =>
                   if pr.1.isEmpty || decide (pr.1.length ≥ grp.cells.length) then none
                   else if pr.2.any p.has then none
                   else some (record (Rules.replace w pr.1 (pr.1.filterMap fun x => Rules.neighbor x dir)))
               | _ => none) := rfl

private theorem push_branch_eq (p w : CellSet) (dir : Int × Int) (len : Nat) (front : Cell10)
    (record : CellSet → CellSet × CellSet)
    (hwf : w.has front = true)
    (hlen : len = 2 ∨ len = 3)
    (hr2_3 : len = 3 → (Rules.neighbor front dir).isNone = true) :
    (let (canPush, blockM, remG, addG, _) := compilePush10 len dir front
     if !canPush then none
     else if (p.encode ||| w.encode) &&& blockM != 0 then none
     else some (record (CellSet.decode ((w.encode &&& (1023 ^^^ remG)) ||| addG)))) =
    ((Rules.scan w dir 10 (some front)).bind fun pr =>
      if pr.1.isEmpty || decide (pr.1.length ≥ len) then none
      else if pr.2.any p.has then none
      else some (record (Rules.replace w pr.1 (pr.1.filterMap fun x => Rules.neighbor x dir)))) := by
  have hge2 : 2 ≤ len := by omega
  unfold compilePush10
  simp only [hge2, ↓reduceIte]
  rw [scan_some, hwf]
  simp only [↓reduceIte]
  cases hr2 : Rules.neighbor front dir with
  | none =>
    rw [scan_none]
    have hlt : ¬ (1 ≥ len) := by omega
    have hcm1 : (1 <<< front.index) = cellsMask [front] := by simp [cellsMask]
    have hcm0 : (0 : Nat) = cellsMask [] := rfl
    simp only [Option.map_some, Option.bind_some, List.isEmpty_cons, Bool.false_or,
      List.length_cons, List.length_nil, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      Option.any_none, List.filterMap_cons, hr2, List.filterMap_nil, Nat.and_zero,
      bne_self_eq_false, Bool.not_true]
    change some (record (CellSet.decode (replace10 w.encode (1 <<< front.index) 0))) = _
    rw [hcm1, hcm0, ← replace_eq_decode w [front] []]
  | some c2 =>
    have hlen2 : len = 2 := by
      rcases hlen with h2 | h3
      · exact h2
      · have := hr2_3 h3; simp [hr2] at this
    rw [hlen2, scan_some]
    have hbm : ((p.encode ||| w.encode) &&& (1 <<< c2.index) != 0) = (p.has c2 || w.has c2) := by
      rw [and_bit_ne_zero, Nat.testBit_or, testBit_encode, testBit_encode]
    simp only [hbm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hwc2 : w.has c2 with
    | true =>
      simp only [Bool.or_true, ↓reduceIte]
      cases hsc : Rules.scan w dir 8 (Rules.neighbor c2 dir) with
      | none => rfl
      | some pr =>
        have hge : 2 ≤ pr.1.length + 1 + 1 := by omega
        simp only [Option.map_some, Option.bind_some, List.isEmpty_cons, Bool.false_or,
          List.length_cons, ge_iff_le, hge, decide_true, ↓reduceIte]
    | false =>
      have hlt : ¬ (2 ≤ 1) := by decide
      simp only [Bool.or_false, Option.map_some, Option.bind_some, List.isEmpty_cons,
        List.length_cons, List.length_nil, ge_iff_le, hlt, decide_false, Bool.false_eq_true,
        ↓reduceIte, Option.any_some]
      cases hpc2 : p.has c2 with
      | true => simp
      | false =>
        have hcm1 : (1 <<< front.index) = cellsMask [front] := by simp [cellsMask]
        have hcm2 : (1 <<< c2.index) = cellsMask [c2] := by simp [cellsMask]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hr2, List.filterMap_nil]
        change some (record (CellSet.decode (replace10 w.encode (1 <<< front.index) (1 <<< c2.index)))) = _
        rw [hcm1, hcm2, ← replace_eq_decode w [front] [c2]]

private theorem option_map_push_ite (s : Board) (ownN : Nat) (ownC : CellSet)
    (hown' : CellSet.decode ownN = ownC)
    (cp : Bool × Nat × Nat × Nat × Bool) :
    (if !cp.1 then none
     else if ((Rules.own s).encode ||| (Rules.opponent s).encode) &&& cp.2.1 != 0 then none
     else some (ownN, ((Rules.opponent s).encode &&& (1023 ^^^ cp.2.2.1)) ||| cp.2.2.2.1, !cp.2.2.2.2)).map
      (fun pr => if s.turn == .first then (CellSet.decode pr.1, CellSet.decode pr.2.1)
                 else (CellSet.decode pr.2.1, CellSet.decode pr.1)) =
    (let (canPush, blockM, remG, addG, _) := cp
     if !canPush then none
     else if ((Rules.own s).encode ||| (Rules.opponent s).encode) &&& blockM != 0 then none
     else some (if s.turn == .first then (ownC, CellSet.decode (((Rules.opponent s).encode &&& (1023 ^^^ remG)) ||| addG))
                else (CellSet.decode (((Rules.opponent s).encode &&& (1023 ^^^ remG)) ||| addG), ownC))) := by
  rcases cp with ⟨canPush, blockM, remG, addG, _⟩
  cases canPush
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (((Rules.own s).encode ||| (Rules.opponent s).encode) &&& blockM != 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, hown']
    · rfl

private theorem compileStep10_eq_applySegment (grp : Rules.Segment) (dir : Int × Int)
    (hok : stepPairOk10 grp dir = true) (s : Board) :
    (match compileStep10 grp dir with
     | none => none
     | some st => (applyStep10 st (Rules.own s).encode (Rules.opponent s).encode).map
         fun pr => if s.turn == .first then (CellSet.decode pr.1, CellSet.decode pr.2.1)
                   else (CellSet.decode pr.2.1, CellSet.decode pr.1)) =
    Rules.applySegment s grp dir := by
  rw [applySegment_def]
  unfold compileStep10
  unfold stepPairOk10 at hok
  dsimp only
  cases hm : grp.cells.mapM (fun x => Rules.neighbor x dir) with
  | none => cases grp.cells.all (Rules.own s).has <;> rfl
  | some dest =>
    simp only [hm] at hok
    dsimp only [applyStep10]
    rw [and_mask_ne_mask]
    cases hc : grp.cells.all (Rules.own s).has with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [and_mask_ne_zero]
      cases he : (dest.filter fun x => !grp.cells.contains x).any (Rules.own s).has with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [and_mask_eq_zero]
        have hown' : CellSet.decode (((Rules.own s).encode &&& (1023 ^^^ cellsMask grp.cells)) ||| cellsMask dest) =
            Rules.replace (Rules.own s) grp.cells dest := (replace_eq_decode (Rules.own s) grp.cells dest).symm
        cases hw : (dest.filter fun x => !grp.cells.contains x).any (Rules.opponent s).has with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Option.map_some, hown', CellSet.decode_encode]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [option_map_push_ite s _ _ hown' (pushSpec10 grp dir (dest.filter fun x => !grp.cells.contains x))]
          unfold pushSpec10
          cases ha : grp.axis with
          | none => rfl
          | some ax =>
            simp only [ha] at hok
            simp only [Option.bind_some]
            by_cases hd : (dir == ax || dir == (-ax.1, -ax.2)) = true
            · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              cases hent : (dest.filter fun x => !grp.cells.contains x) with
              | nil => rfl
              | cons front rest =>
                cases rest with
                | cons _ _ => rfl
                | nil =>
                  simp only [hent] at hok hw
                  simp only [List.any_cons, List.any_nil, Bool.or_false] at hw
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                  exact push_branch_eq (Rules.own s) (Rules.opponent s) dir grp.cells.length front
                    (fun other' => if s.turn == .first then (Rules.replace (Rules.own s) grp.cells dest, other')
                                   else (other', Rules.replace (Rules.own s) grp.cells dest))
                    hw hok.1 (fun h3 => by simpa [h3] using hok.2)
            · have hdf : (dir == ax || dir == (-ax.1, -ax.2)) = false := by
                cases h1 : (dir == ax || dir == (-ax.1, -ax.2))
                · rfl
                · exact False.elim (hd h1)
              simp only [hdf, Bool.not_false, ↓reduceIte]

private theorem rawTargets_def (s : Board) :
    Rules.rawTargets s =
      if !Rules.liveBoard s then [] else
      (Rules.segments.flatMap fun grp => Rules.directions.filterMap fun dir => Rules.applySegment s grp dir).map
        fun pr => ⟨pr.1, pr.2, s.turn.other⟩ := rfl

private theorem rawTargets_step_map (s : Board) (hlive : Rules.liveBoard s = true) :
    Rules.rawTargets s =
      (rawSuccs10 (Rules.own s).encode (Rules.opponent s).encode).map (decodeNext s.turn) := by
  rw [rawTargets_def, hlive]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold rawSuccs10
  rw [steps10_eq]
  have hfm : ∀ (l : List Step10),
      (l.filterMap fun st => applyStep10 st (Rules.own s).encode (Rules.opponent s).encode).map
        (decodeNext s.turn) =
      (l.filterMap fun st => (applyStep10 st (Rules.own s).encode (Rules.opponent s).encode).map
        fun pr => if s.turn == .first then (CellSet.decode pr.1, CellSet.decode pr.2.1)
                  else (CellSet.decode pr.2.1, CellSet.decode pr.1)).map
        fun pr => ⟨pr.1, pr.2, s.turn.other⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons st sts ih =>
      simp only [List.filterMap_cons]
      cases applyStep10 st (Rules.own s).encode (Rules.opponent s).encode with
      | none => exact ih
      | some pr =>
        simp only [Option.map_some, List.map_cons, ih]
        congr 1
        cases s.turn <;> rfl
  rw [hfm]
  congr 1
  have hflat : ∀ (segs : List Rules.Segment),
      (∀ grp ∈ segs, Rules.directions.all (fun dir => stepPairOk10 grp dir) = true) →
      (segs.flatMap fun grp => Rules.directions.filterMap fun dir => compileStep10 grp dir).filterMap
        (fun st => (applyStep10 st (Rules.own s).encode (Rules.opponent s).encode).map
          fun pr => if s.turn == .first then (CellSet.decode pr.1, CellSet.decode pr.2.1)
                    else (CellSet.decode pr.2.1, CellSet.decode pr.1)) =
      segs.flatMap fun grp => Rules.directions.filterMap fun dir => Rules.applySegment s grp dir := by
    intro segs hsegs
    induction segs with
    | nil => rfl
    | cons grp rest ih =>
      simp only [List.flatMap_cons, List.filterMap_append]
      have hgrp := hsegs grp (List.Mem.head _)
      have hdirs : ∀ (ds : List (Int × Int)),
          (∀ dir ∈ ds, stepPairOk10 grp dir = true) →
          (ds.filterMap fun dir => compileStep10 grp dir).filterMap
            (fun st => (applyStep10 st (Rules.own s).encode (Rules.opponent s).encode).map
              fun pr => if s.turn == .first then (CellSet.decode pr.1, CellSet.decode pr.2.1)
                        else (CellSet.decode pr.2.1, CellSet.decode pr.1)) =
          ds.filterMap fun dir => Rules.applySegment s grp dir := by
        intro ds hds
        induction ds with
        | nil => rfl
        | cons d ds' ihd =>
          have h1 := compileStep10_eq_applySegment grp d (hds d (List.Mem.head _)) s
          simp only [List.filterMap_cons]
          cases hc : compileStep10 grp d with
          | none =>
            rw [hc] at h1
            rw [← h1]
            exact ihd (fun dir hd => hds dir (List.Mem.tail _ hd))
          | some st =>
            rw [hc] at h1
            simp only [List.filterMap_cons, h1]
            cases Rules.applySegment s grp d with
            | none => exact ihd (fun dir hd => hds dir (List.Mem.tail _ hd))
            | some v =>
              dsimp only
              congr 1
              exact ihd (fun dir hd => hds dir (List.Mem.tail _ hd))
      rw [hdirs Rules.directions (List.all_eq_true.mp hgrp),
          ih (fun g hg => hsegs g (List.Mem.tail _ hg))]
  exact (hflat Rules.segments (List.all_eq_true.mp all_stepPairs10_ok)).symm

theorem rawTargets_eq_fast (s : Board) (hlive : Rules.liveBoard s = true) :
    Rules.rawTargets s =
      (rawSuccs10 (Rules.own s).encode (Rules.opponent s).encode).map (decodeNext s.turn) :=
  rawTargets_step_map s hlive

theorem rawTargets_eq_fastRawTargets (s : Board) :
    Rules.rawTargets s = fastRawTargets s := by
  unfold fastRawTargets
  rw [← liveBoard_eq]
  cases hl : Rules.liveBoard s with
  | true => simp only [↓reduceIte]; exact rawTargets_eq_fast s hl
  | false => rw [rawTargets_def, hl]; rfl

theorem decodeNext_bounds {own opp : Nat} (ho : own < 1024) (hw : opp < 1024)
    (hl : live10 own opp = true) (tu : Player)
    {p : Nat × Nat × Bool} (hp : p ∈ succs10 own opp) :
    Rules.validBoard (decodeNext tu p) = true ∧
    Rules.liveBoard (decodeNext tu p) = p.2.2 ∧
    Rules.boardWinner (decodeNext tu p) = (if p.2.2 then none else some tu) ∧
    (decodeNext tu p).turn = tu.other ∧
    (decodeNext tu p).black.encode = (if tu == .first then p.1 else p.2.1) ∧
    (decodeNext tu p).gray.encode = (if tu == .first then p.2.1 else p.1) := by
  obtain ⟨hp1, hp2, hdisj, hpc1, hpc2⟩ := succs10_bounds ho hw hl hp
  have hdisj_sym : p.2.1 &&& p.1 = 0 := by rw [Nat.and_comm]; exact hdisj
  cases tu with
  | first =>
    simp only [decodeNext, validBoard_eq, liveBoard_eq, boardWinner_eq, valid10, live10, winner10,
      encode_decode _ hp1, encode_decode _ hp2, Player.other, beq_self_eq_true, ↓reduceIte,
      hdisj, hpc1]
    cases hp22 : p.2.2 <;> simp [hp22] at hpc2 <;> simp [hpc2]
  | second =>
    simp only [decodeNext, validBoard_eq, liveBoard_eq, boardWinner_eq, valid10, live10, winner10,
      encode_decode _ hp1, encode_decode _ hp2, Player.other, beq_self_eq_true,
      hdisj_sym, hpc1]
    cases hp22 : p.2.2 <;> simp [hp22] at hpc2 <;> simp [hpc2]

private theorem live10_own_opp (s : Board) (hlive : Rules.liveBoard s = true) :
    live10 (Rules.own s).encode (Rules.opponent s).encode = true := by
  rw [liveBoard_eq] at hlive
  rcases s with ⟨bl, gr, tu⟩
  cases tu with
  | first => exact hlive
  | second =>
    simp only [Rules.own, Rules.opponent, live10, Bool.and_eq_true, beq_iff_eq] at hlive ⊢
    exact ⟨⟨by rw [Nat.and_comm]; exact hlive.1.1, hlive.2⟩, hlive.1.2⟩

theorem rawTarget_valid_fast {s t : Board} (hmem : t ∈ Rules.rawTargets s) :
    Rules.validBoard t = true := by
  rw [rawTargets_eq_fastRawTargets] at hmem
  unfold fastRawTargets at hmem
  cases hl : live10 s.black.encode s.gray.encode with
  | false => rw [hl] at hmem; cases hmem
  | true =>
    simp only [hl, ↓reduceIte, List.mem_map] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    have hlive : Rules.liveBoard s = true := by rw [liveBoard_eq]; exact hl
    have hpS : p ∈ succs10 (Rules.own s).encode (Rules.opponent s).encode := by
      unfold succs10
      cases hr : rawSuccs10 (Rules.own s).encode (Rules.opponent s).encode with
      | nil => rw [hr] at hp; cases hp
      | cons hd tl => rw [hr] at hp; exact hp
    exact (decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp s hlive) s.turn hpS).1

private theorem physicalTargets_def (s : Rules.Position) :
    Rules.physicalTargets s =
      (Rules.rawTargets s.val).filterMap fun t =>
        if h : Rules.validBoard t = true then some ⟨t, h⟩ else none := rfl

private theorem lift_valid_values (xs : List Board) (hv : ∀ t ∈ xs, Rules.validBoard t = true) :
    (xs.filterMap fun t => if h : Rules.validBoard t = true then some (⟨t, h⟩ : Rules.Position) else none).map
      Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hv hd (List.Mem.head _)
    simp only [List.filterMap_cons, dite_eq_left hhd, List.map_cons]
    rw [ih (fun t ht => hv t (List.Mem.tail _ ht))]

theorem physicalTargets_map_val (s : Rules.Position) :
    (Rules.physicalTargets s).map Subtype.val = Rules.rawTargets s.val := by
  rw [physicalTargets_def]
  exact lift_valid_values (Rules.rawTargets s.val) (fun _ h => rawTarget_valid_fast h)

theorem physicalTargets_eq_fast (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    (Rules.physicalTargets s).map Subtype.val =
      (rawSuccs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).map (decodeNext s.val.turn) := by
  rw [physicalTargets_map_val, rawTargets_eq_fast s.val hlive]

private theorem successors_def (s : Rules.Position) :
    Rules.successors s =
      if h : Rules.winner s = none then
        match Rules.physicalTargets s with
        | [] => [Rules.passPosition s h]
        | t :: ts => t :: ts
      else [] := rfl

theorem successors_map_val (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    (Rules.successors s).map Subtype.val =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).map (decodeNext s.val.turn) := by
  have hnw : Rules.winner s = none := Rules.live_board_no_winner s.val hlive
  have hpv := physicalTargets_eq_fast s hlive
  rw [successors_def, dite_eq_left hnw]
  unfold succs10
  cases hpt : Rules.physicalTargets s with
  | nil =>
    rw [hpt, List.map_nil] at hpv
    cases hr : rawSuccs10 (Rules.own s.val).encode (Rules.opponent s.val).encode with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      congr 1
      rcases s with ⟨⟨bl, gr, tu⟩, _⟩
      cases tu <;> simp [Rules.passPosition, Rules.flipBoard, decodeNext, Rules.own, Rules.opponent,
        Player.other, CellSet.decode_encode]
    | cons hd tl => rw [hr, List.map_cons] at hpv; cases hpv
  | cons t ts =>
    rw [hpt] at hpv
    cases hr : rawSuccs10 (Rules.own s.val).encode (Rules.opponent s.val).encode with
    | nil => rw [hr, List.map_nil, List.map_cons] at hpv; cases hpv
    | cons hd tl => rw [hr] at hpv; exact hpv

theorem fastSucc_iff (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) (t : Rules.Position) :
    t ∈ Rules.successors s ↔
      ∃ p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode,
        decodeNext s.val.turn p = t.val := by
  constructor
  · intro hmem
    have hv : t.val ∈ (Rules.successors s).map Subtype.val := List.mem_map.mpr ⟨t, hmem, rfl⟩
    rw [successors_map_val s hlive] at hv
    exact List.mem_map.mp hv
  · rintro ⟨p, hp, heq⟩
    have hv : t.val ∈ (Rules.successors s).map Subtype.val := by
      rw [successors_map_val s hlive]; exact List.mem_map.mpr ⟨p, hp, heq⟩
    obtain ⟨q, hq, hqv⟩ := List.mem_map.mp hv
    have hqt : q = t := Subtype.ext hqv
    exact hqt ▸ hq

theorem any_successors_val_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode,
      P (decodeNext s.val.turn p) = P10 p) :
    (Rules.successors s).any (fun t => P t.val) =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).any P10 := by
  have h1 : (Rules.successors s).any (fun t => P t.val) = ((Rules.successors s).map Subtype.val).any P := by
    rw [List.any_map]; rfl
  rw [h1, successors_map_val s hlive]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, hP p hp ▸ h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨decodeNext s.val.turn p, ⟨p, hp, rfl⟩, (hP p hp).symm ▸ h⟩

theorem all_successors_val_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode,
      P (decodeNext s.val.turn p) = P10 p) :
    (Rules.successors s).all (fun t => P t.val) =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).all P10 := by
  have h1 : (Rules.successors s).all (fun t => P t.val) = ((Rules.successors s).map Subtype.val).all P := by
    rw [List.all_map]; rfl
  rw [h1, successors_map_val s hlive]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_map]
  constructor
  · intro hall p hp; rw [← hP p hp]; exact hall _ ⟨p, hp, rfl⟩
  · rintro hall _ ⟨p, hp, rfl⟩; rw [hP p hp]; exact hall p hp

theorem any_successors_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Rules.Position → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ (t : Rules.Position) (p : Nat × Nat × Bool),
      p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode →
      decodeNext s.val.turn p = t.val → P t = P10 p) :
    (Rules.successors s).any P =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).any P10 := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hPt⟩
    obtain ⟨p, hp, heq⟩ := (fastSucc_iff s hlive t).mp ht
    exact ⟨p, hp, by rw [← hP t p hp heq]; exact hPt⟩
  · rintro ⟨p, hp, hPp⟩
    have hv := (decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp s.val hlive) s.val.turn hp).1
    let t : Rules.Position := ⟨decodeNext s.val.turn p, hv⟩
    have ht : t ∈ Rules.successors s := (fastSucc_iff s hlive t).mpr ⟨p, hp, rfl⟩
    exact ⟨t, ht, by rw [hP t p hp rfl]; exact hPp⟩

theorem all_successors_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Rules.Position → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ (t : Rules.Position) (p : Nat × Nat × Bool),
      p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode →
      decodeNext s.val.turn p = t.val → P t = P10 p) :
    (Rules.successors s).all P =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).all P10 := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro hall p hp
    have hv := (decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp s.val hlive) s.val.turn hp).1
    let t : Rules.Position := ⟨decodeNext s.val.turn p, hv⟩
    have ht : t ∈ Rules.successors s := (fastSucc_iff s hlive t).mpr ⟨p, hp, rfl⟩
    rw [← hP t p hp rfl]; exact hall t ht
  · intro hall t ht
    obtain ⟨p, hp, heq⟩ := (fastSucc_iff s hlive t).mp ht
    rw [hP t p hp heq]; exact hall p hp

/-! ### 5. Algebraic 1-ply win / immediate-ejection equivalence -/

def winsInOne10 (own opp : Nat) : Bool :=
  (rawSuccs10 own opp).any fun p => !p.2.2

theorem winsInOne_eq_winsInOne10 (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    (Rules.successors s).any (fun t => Rules.winner t == some s.val.turn) =
      winsInOne10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  have h1 := any_successors_val_eq s hlive
    (fun b => Rules.boardWinner b == some s.val.turn) (fun p => !p.2.2) (by
      intro p hp
      have hbw := (decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp s.val hlive) s.val.turn hp).2.2.1
      rw [hbw]
      cases p.2.2 <;> simp)
  change (Rules.successors s).any (fun t => Rules.boardWinner t.val == some s.val.turn) = _
  rw [h1]
  unfold succs10 winsInOne10
  cases rawSuccs10 (Rules.own s.val).encode (Rules.opponent s.val).encode with
  | nil => rfl
  | cons _ _ => rfl

theorem winsInOne10_eq_imm10 {own opp : Nat} (ho : own < 1024) (hw : opp < 1024)
    (hl : live10 own opp = true) :
    winsInOne10 own opp = imm10 own opp :=
  (checkLivePair10_at ho hw hl).2.2

theorem fastWinsInOne_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    (Rules.successors s).any (fun t => Rules.winner t == some s.val.turn) =
      RMemory.immediate s.val := by
  rw [winsInOne_eq_winsInOne10 s hlive,
      winsInOne10_eq_imm10 (CellSet.encode_lt _) (CellSet.encode_lt _) (live10_own_opp s.val hlive),
      immediate_eq]
  rcases s with ⟨⟨bl, gr, tu⟩, _⟩
  cases tu <;> rfl

theorem fastWinsInOne_iff (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    (Rules.successors s).any (fun t => Rules.winner t == some s.val.turn) = true ↔
      imm10 (Rules.own s.val).encode (Rules.opponent s.val).encode = true := by
  rw [winsInOne_eq_winsInOne10 s hlive,
      winsInOne10_eq_imm10 (CellSet.encode_lt _) (CellSet.encode_lt _) (live10_own_opp s.val hlive)]

/-! ### 6. `List.eraseDups` helpers & `RSource.targets`-ready lemmas -/

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    x ∈ l.eraseDups ↔ x ∈ l := List.mem_eraseDups

theorem any_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (P : α → Bool) :
    l.eraseDups.any P = l.any P := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_eraseDups]

theorem all_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (P : α → Bool) :
    l.eraseDups.all P = l.all P := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_eraseDups]

theorem contains_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.eraseDups.contains x = l.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_eraseDups]

theorem eraseDups_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (fn : α → β) (l : List α)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, fn x = fn y → x = y) :
    (l.map fn).eraseDups = l.eraseDups.map fn := by
  suffices ∀ (n : Nat) (xs : List α), xs.length ≤ n →
      (∀ x ∈ xs, ∀ y ∈ xs, fn x = fn y → x = y) →
      (xs.map fn).eraseDups = xs.eraseDups.map fn from this l.length l (Nat.le_refl _) hinj
  intro n
  induction n with
  | zero =>
    intro xs hlen _
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen hxi
    cases xs with
    | nil => rfl
    | cons hd tl =>
      simp only [List.map_cons, List.eraseDups_cons, List.filter_map]
      congr 1
      have hfilt : tl.filter (fun x => !(fn x == fn hd)) = tl.filter (fun x => !(x == hd)) := by
        apply List.filter_congr
        intro x hx
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun h => hxi x (List.Mem.tail _ hx) hd (List.Mem.head _) h, fun h => congrArg fn h⟩
      change (List.map fn (tl.filter (fun x => !(fn x == fn hd)))).eraseDups = _
      rw [hfilt]
      have hlen' : (tl.filter (fun x => !(x == hd))).length ≤ n := by
        have h1 : (tl.filter (fun x => !(x == hd))).length ≤ tl.length := List.length_filter_le ..
        simp only [List.length_cons] at hlen
        omega
      exact ih _ hlen' (fun x hx y hy hxy =>
        hxi x (List.Mem.tail _ (List.mem_filter.mp hx).1)
            y (List.Mem.tail _ (List.mem_filter.mp hy).1) hxy)

theorem length_filter_eraseDups_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (fn : α → β) (l : List α) (Q : β → Bool)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, fn x = fn y → x = y) :
    ((l.map fn).eraseDups.filter Q).length = (l.eraseDups.filter (fun x => Q (fn x))).length := by
  rw [eraseDups_map_inj fn l hinj, List.filter_map, List.length_map]; rfl

theorem decodeNext_inj {own opp : Nat} (ho : own < 1024) (hw : opp < 1024) (hl : live10 own opp = true)
    (tu : Player) {p q : Nat × Nat × Bool}
    (hp : p ∈ succs10 own opp) (hq : q ∈ succs10 own opp)
    (heq : decodeNext tu p = decodeNext tu q) : p = q := by
  have hbp := decodeNext_bounds ho hw hl tu hp
  have hbq := decodeNext_bounds ho hw hl tu hq
  have hlb : p.2.2 = q.2.2 := by
    have h := congrArg Rules.liveBoard heq
    rw [hbp.2.1, hbq.2.1] at h; exact h
  have hb1 : (decodeNext tu p).black.encode = (decodeNext tu q).black.encode :=
    congrArg (fun bd => bd.black.encode) heq
  have hg1 : (decodeNext tu p).gray.encode = (decodeNext tu q).gray.encode :=
    congrArg (fun bd => bd.gray.encode) heq
  rw [hbp.2.2.2.2.1, hbq.2.2.2.2.1] at hb1
  rw [hbp.2.2.2.2.2, hbq.2.2.2.2.2] at hg1
  rcases p with ⟨p1, p2, p3⟩
  rcases q with ⟨q1, q2, q3⟩
  cases tu <;> simp_all

theorem successors_map_val_eraseDups (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    ((Rules.successors s).map Subtype.val).eraseDups =
      (dedupSuccs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).map (decodeNext s.val.turn) := by
  rw [successors_map_val s hlive]
  unfold dedupSuccs10
  exact eraseDups_map_inj (decodeNext s.val.turn) _ (fun _ hp _ hq heq =>
    decodeNext_inj (CellSet.encode_lt _) (CellSet.encode_lt _) (live10_own_opp s.val hlive)
      s.val.turn hp hq heq)

theorem any_eraseDups_successors_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode,
      P (decodeNext s.val.turn p) = P10 p) :
    ((Rules.successors s).map Subtype.val).eraseDups.any P =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).any P10 := by
  rw [any_eraseDups]
  have h1 : ((Rules.successors s).map Subtype.val).any P = (Rules.successors s).any (fun t => P t.val) := by
    rw [List.any_map]; rfl
  rw [h1]
  exact any_successors_val_eq s hlive P P10 hP

theorem all_eraseDups_successors_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode,
      P (decodeNext s.val.turn p) = P10 p) :
    ((Rules.successors s).map Subtype.val).eraseDups.all P =
      (succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).all P10 := by
  rw [all_eraseDups]
  have h1 : ((Rules.successors s).map Subtype.val).all P = (Rules.successors s).all (fun t => P t.val) := by
    rw [List.all_map]; rfl
  rw [h1]
  exact all_successors_val_eq s hlive P P10 hP

def hasTarget10 (own opp tgtOwn tgtOpp : Nat) : Bool :=
  (succs10 own opp).any fun p => p.1 == tgtOwn && p.2.1 == tgtOpp

theorem contains_eraseDups_successors_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (t : Board) :
    ((Rules.successors s).map Subtype.val).eraseDups.contains t =
      ((t.turn == s.val.turn.other) &&
        hasTarget10 (Rules.own s.val).encode (Rules.opponent s.val).encode
          (if s.val.turn == .first then t.black.encode else t.gray.encode)
          (if s.val.turn == .first then t.gray.encode else t.black.encode)) := by
  rw [contains_eraseDups, successors_map_val s hlive]
  unfold hasTarget10
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, heq⟩
    have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp s.val hlive) s.val.turn hp
    subst heq
    refine ⟨hb.2.2.2.1, p, hp, ?_⟩
    cases htu : s.val.turn with
    | first =>
      simp only [htu, beq_self_eq_true, ↓reduceIte] at hb ⊢
      exact ⟨hb.2.2.2.2.1.symm, hb.2.2.2.2.2.symm⟩
    | second =>
      simp only [htu, reduceCtorEq, ↓reduceIte] at hb ⊢
      exact ⟨hb.2.2.2.2.2.symm, hb.2.2.2.2.1.symm⟩
  · rintro ⟨hturn, p, hp, h1, h2⟩
    refine ⟨p, hp, ?_⟩
    rcases t with ⟨tbl, tgr, ttu⟩
    simp only at hturn h1 h2
    subst hturn
    cases htu : s.val.turn with
    | first =>
      simp only [htu, ↓reduceIte] at h1 h2
      simp only [decodeNext, Player.other, h1, h2, CellSet.decode_encode]
    | second =>
      simp only [htu, reduceCtorEq, ↓reduceIte] at h1 h2
      simp only [decodeNext, Player.other, h1, h2, CellSet.decode_encode]

/-! ### 7. 1-ply `safeCenter10` and `answerCount10` / `hasAnswer10` helpers -/

def safeCenter10 (own opp : Nat) : Bool :=
  (succs10 own opp).any fun p => p.2.2 && bothCenters10 p.1 && !imm10 p.2.1 p.1

theorem safeCenter10_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    ((Rules.successors s).map Subtype.val).eraseDups.any
      (fun t => Rules.liveBoard t &&
        (if s.val.turn == .first then RMemory.bothCenters t.black else RMemory.bothCenters t.gray) &&
        !RMemory.immediate t) =
      safeCenter10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold safeCenter10
  apply any_eraseDups_successors_eq s hlive
  intro p hp
  have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp s.val hlive) s.val.turn hp
  rw [hb.2.1, immediate_eq, hb.2.2.2.1, bothCenters_eq, bothCenters_eq,
      hb.2.2.2.2.1, hb.2.2.2.2.2]
  cases s.val.turn <;> rfl

def answerCount10 (bm gm : Nat) : Nat :=
  ((dedupSuccs10 bm gm).filter fun p =>
    p.2.2 && !imm10 p.2.1 p.1 && !bothCenters10 p.2.1 && !safeCenter10 p.2.1 p.1).length

def hasAnswer10 (bm gm : Nat) : Bool :=
  (succs10 bm gm).any fun p =>
    p.2.2 && !imm10 p.2.1 p.1 && !bothCenters10 p.2.1 && !safeCenter10 p.2.1 p.1

theorem one_le_answerCount10_eq (bm gm : Nat) :
    decide (1 ≤ answerCount10 bm gm) = hasAnswer10 bm gm := by
  unfold answerCount10 hasAnswer10 dedupSuccs10
  let Q : Nat × Nat × Bool → Bool := fun p =>
    p.2.2 && !imm10 p.2.1 p.1 && !bothCenters10 p.2.1 && !safeCenter10 p.2.1 p.1
  change decide (1 ≤ ((succs10 bm gm).eraseDups.filter Q).length) = (succs10 bm gm).any Q
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro hlen
    cases hf : (succs10 bm gm).eraseDups.filter Q with
    | nil => rw [hf] at hlen; cases hlen
    | cons hd _ =>
      have hmem : hd ∈ (succs10 bm gm).eraseDups.filter Q := by rw [hf]; exact List.Mem.head _
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
      exact ⟨hd, List.mem_eraseDups.mp h1, h2⟩
  · rintro ⟨p, hp, hP⟩
    have hmem : p ∈ (succs10 bm gm).eraseDups.filter Q :=
      List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, hP⟩
    cases hf : (succs10 bm gm).eraseDups.filter Q with
    | nil => rw [hf] at hmem; cases hmem
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem answerCount10_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (ht : s.val.turn = .first)
    (safeFn : Board → Bool)
    (hsafe : ∀ t, Rules.liveBoard t = true →
      safeFn t = safeCenter10 (Rules.own t).encode (Rules.opponent t).encode) :
    (((Rules.successors s).map Subtype.val).eraseDups.filter fun t =>
      Rules.liveBoard t && !RMemory.immediate t && !RMemory.bothCenters t.gray && !safeFn t).length =
      answerCount10 s.val.black.encode s.val.gray.encode := by
  rw [successors_map_val_eraseDups s hlive, List.filter_map, List.length_map]
  have hown : Rules.own s.val = s.val.black := by unfold Rules.own; simp [ht]
  have hopp : Rules.opponent s.val = s.val.gray := by unfold Rules.opponent; simp [ht]
  rw [hown, hopp]
  unfold answerCount10
  congr 1
  apply List.filter_congr
  intro p hp
  have hpS : p ∈ succs10 s.val.black.encode s.val.gray.encode := List.mem_eraseDups.mp hp
  have hl10 : live10 s.val.black.encode s.val.gray.encode = true := by
    have h := live10_own_opp s.val hlive; rwa [hown, hopp] at h
  have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 s.val.turn hpS
  change (Rules.liveBoard (decodeNext s.val.turn p) && !RMemory.immediate (decodeNext s.val.turn p) &&
    !RMemory.bothCenters (decodeNext s.val.turn p).gray && !safeFn (decodeNext s.val.turn p)) = _
  rw [hb.2.1]
  cases hp22 : p.2.2 with
  | false => rfl
  | true =>
    have htlive : Rules.liveBoard (decodeNext s.val.turn p) = true := by rw [hb.2.1, hp22]
    have ht1 : (decodeNext s.val.turn p).turn = .second := by rw [hb.2.2.2.1, ht]; rfl
    have hb1 : (decodeNext s.val.turn p).black.encode = p.1 := by rw [hb.2.2.2.2.1, ht]; rfl
    have hg1 : (decodeNext s.val.turn p).gray.encode = p.2.1 := by rw [hb.2.2.2.2.2, ht]; rfl
    rw [hsafe _ htlive, immediate_eq, bothCenters_eq, Rules.own, Rules.opponent, ht1]
    change (true && !imm10 (decodeNext s.val.turn p).gray.encode (decodeNext s.val.turn p).black.encode &&
      !bothCenters10 (decodeNext s.val.turn p).gray.encode &&
      !safeCenter10 (decodeNext s.val.turn p).gray.encode (decodeNext s.val.turn p).black.encode) = _
    rw [hb1, hg1]

end Fast10

end Abalone.XFoundation
