import Abalone.XBaseGeometry
import AbstractGame.Composition
import AbstractGame.WinTail
import AbstractGame.DrawClosure
import AbstractGame.StrategyConfrontation

/-!
# Every forced win within 12 plies, by a bit-parallel search from the rules

No level, distance or chapter table, no claim list and no strong solution: the kernel searches
the game itself.

* A board is a number: cell k holds base-3 digit 0 (empty), 1 (Black) or 2 (Gray), and the turn
  adds `59049` (`idx`). A set of boards is a bit mask over these numbers.
* The rules' own geometry (`Rules.segments`, `Rules.directions`, `Rules.neighbor`) gives 112 move
  templates (`tpls`): which marbles move where, and for inline moves which pushes are possible.
  For each side to move, a template (and each of its pushes) applies exactly on a product set of
  digits (these cells hold the mover, these are empty, these hold the opponent), and its target is
  the source number plus a constant (`combos`: mask `A`, offset `δ`, ejection flag). Two more
  combos are the forced passes.
* So one retrograde step is a few hundred shifts, ands and ors of 118,098-bit numbers:
  `winNext T` (some move ejects or reaches `T`) and `loseNext S` (no move ejects and every move
  reaches `S`), restricted to the boards with three marbles of each color (`LIVE`).
  `masks n` are the boards where the side to move wins, resp. loses, within `n` plies.
* At each live board the combos give exactly the rules' successors (`agree`). This is proved from
  the rules' definitions by bit and digit lemmas, not by running through the boards; `agreeB` is
  the same statement as a Boolean check, and `agree_abc` ... `agree_hij` (one theorem per black
  triple) and `agree_rows` follow from `agree`. The kernel computes `masks 13 = masks 12` (`fixed`).

From these: a bit means a forced win of that length (`sound`), every forced win within `n` plies
sets the bit (`complete`), and at the fixed point the boards outside both masks are drawn
(`DrawClosure`), so a side that can force a win at all can do so within 12 plies (`twelve`).
The move templates are computed from the rules, not stored; `agree` proves that their result is
that of `Rules.successors` at every live board.
-/

set_option linter.constructorNameAsVariable false

namespace Abalone.UpperSearch
open AbstractGame Abalone Abalone.Cell10

/-! ## Cells as bits, boards as base-3 digits -/

def cidx : Cell10 → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5 | .g => 6 | .h => 7 | .i => 8 | .j => 9

def cmask (l : List Cell10) : Nat := l.foldl (fun m c => m ||| (1 <<< cidx c)) 0

def b2n (b : Bool) : Nat := if b then 1 else 0
def code (s : CellSet) : Nat :=
  b2n s.a + 2 * b2n s.b + 4 * b2n s.c + 8 * b2n s.d + 16 * b2n s.e + 32 * b2n s.f +
    64 * b2n s.g + 128 * b2n s.h + 256 * b2n s.i + 512 * b2n s.j

/-- Spread a 10-bit mask into base-3 digits 0/1. -/
def spread (m : Nat) : Nat :=
  (m &&& 1) + 3 * ((m >>> 1) &&& 1) + 9 * ((m >>> 2) &&& 1) + 27 * ((m >>> 3) &&& 1) +
    81 * ((m >>> 4) &&& 1) + 243 * ((m >>> 5) &&& 1) + 729 * ((m >>> 6) &&& 1) +
    2187 * ((m >>> 7) &&& 1) + 6561 * ((m >>> 8) &&& 1) + 19683 * ((m >>> 9) &&& 1)

def tn (p : Player) : Nat := if p == .first then 0 else 1

/-- Index of a board from its two masks and turn. -/
def key (bm gm : Nat) (t : Nat) : Nat := spread bm + 2 * spread gm + 59049 * t

def idx (x : Board) : Nat := key (code x.black) (code x.gray) (tn x.turn)

/-! ## Move templates, computed from the rules' own geometry -/

/-- A push: the opponent must hold `need`; `stop` must be empty; the opponent loses `rem`
and gains `add` (`add = 0` when the last marble leaves the board). -/
structure Push where
  need : Nat
  stop : Nat
  rem : Nat
  add : Nat

structure Tpl where
  g : Nat
  d : Nat
  e : Nat
  push : List Push

def omask (c : Option Cell10) : Nat := match c with | some c => cmask [c] | none => 0

def pushes (len : Nat) (dir : Int × Int) (front : Cell10) : List Push :=
  let r2 := Rules.neighbor front dir
  let r3 := r2.bind fun c => Rules.neighbor c dir
  (if 2 ≤ len then [⟨cmask [front], omask r2, cmask [front], omask r2⟩] else []) ++
  (if len = 3 then match r2 with
    | some c2 => [⟨cmask [front, c2], omask r3, cmask [front], omask r3⟩]
    | none => []
   else [])

def tpls : List Tpl := Rules.segments.flatMap fun grp => Rules.directions.filterMap fun dir =>
  match grp.cells.mapM (fun c => Rules.neighbor c dir) with
  | none => none
  | some dest =>
    let entering := dest.filter fun c => !grp.cells.contains c
    let inline := match grp.axis with
      | some ax => dir == ax || dir == (-ax.1, -ax.2)
      | none => false
    let ps := if !inline then [] else match entering with
      | [front] => pushes grp.cells.length dir front
      | _ => []
    some ⟨cmask grp.cells, cmask dest, cmask entering, ps⟩

/-! ## Bit-parallel move combos -/

/-- A set of boards given by allowed digits per cell (cell order a..j), as a mask over indices. -/
def pmAux : List (List Nat) → Nat → Nat → Nat
  | [], _, m => m
  | dd :: ds, w, m => pmAux ds (3 * w) (dd.foldl (fun acc v => acc ||| (m <<< (v * w))) 0)

def prodMask (ds : List (List Nat)) (t : Nat) : Nat := (pmAux ds 1 1) <<< (59049 * t)

structure Combo where
  A : Nat
  δ : Int
  ej : Bool

def bitAt (m k : Nat) : Bool := Nat.testBit m k

/-- Allowed digits of each cell for a move of `g` into `d` entering `e` (plain) or a push. -/
def plainDigits (own : Nat) (t : Tpl) : List (List Nat) :=
  (List.range 10).map fun k => if bitAt t.g k then [own] else if bitAt t.e k then [0] else [0, 1, 2]

def pushDigits (own opp : Nat) (t : Tpl) (p : Push) : List (List Nat) :=
  (List.range 10).map fun k =>
    if bitAt t.g k then [own] else if bitAt p.need k then [opp] else if bitAt p.stop k then [0] else [0, 1, 2]

def combosOf (tu : Nat) : List Combo :=
  let own := if tu = 0 then 1 else 2
  let opp := if tu = 0 then 2 else 1
  let wOwn : Int := if tu = 0 then 1 else 2
  let wOpp : Int := if tu = 0 then 2 else 1
  let flip : Int := if tu = 0 then 59049 else -59049
  tpls.flatMap fun t =>
    let dOwn : Int := (spread t.d : Int) - spread t.g
    ⟨prodMask (plainDigits own t) tu, wOwn * dOwn + flip, false⟩ ::
    t.push.map fun p =>
      ⟨prodMask (pushDigits own opp t p) tu,
        wOwn * dOwn + wOpp * ((spread p.add : Int) - spread p.rem) + flip, p.add == 0⟩

def ALL : Nat := 2 ^ 118098 - 1
def TURN0 : Nat := 2 ^ 59049 - 1

def moveCombos : List Combo := combosOf 0 ++ combosOf 1

def noMove : Nat := ALL ^^^ (ALL &&& moveCombos.foldl (fun m c => m ||| c.A) 0)

def combos : List Combo :=
  moveCombos ++ [⟨noMove &&& TURN0, 59049, false⟩, ⟨noMove &&& (TURN0 <<< 59049), -59049, false⟩]

def sh (m : Nat) (δ : Int) : Nat := if 0 ≤ δ then m >>> δ.toNat else m <<< (-δ).toNat

/-- Successors of a board read from the combos: live targets as a mask, and an ejection flag. -/
def fsucc (x : Board) : Nat × Bool :=
  let i := idx x
  combos.foldl (fun (acc : Nat × Bool) c =>
    if bitAt c.A i then
      (if c.ej then (acc.1, true)
       else if 0 ≤ (i : Int) + c.δ then (acc.1 ||| (1 <<< ((i : Int) + c.δ).toNat), acc.2) else acc)
    else acc) (0, false)

def spec (s : Rules.Position) : Nat × Bool :=
  (Rules.successors s).foldl (fun (acc : Nat × Bool) t =>
    if Rules.winner t == none then (acc.1 ||| (1 <<< idx t.val), acc.2) else (acc.1, true)) (0, false)

def winNext (T : Nat) : Nat := combos.foldl (fun m c => m ||| (if c.ej then c.A else c.A &&& sh T c.δ)) 0
def loseNext (S : Nat) : Nat :=
  ALL ^^^ (ALL &&& combos.foldl (fun m c => m ||| (if c.ej then c.A else c.A &&& sh (ALL ^^^ S) c.δ)) 0)

/-- Boards with exactly three marbles of each color, by counting digits cell by cell. -/
def countStep (w : Nat) (st : List Nat) : List Nat :=
  (List.range 16).map fun k =>
    let b := k / 4
    let g := k % 4
    st.getD k 0 ||| (if 0 < b then st.getD (k - 4) 0 <<< w else 0) |||
      (if 0 < g then st.getD (k - 1) 0 <<< (2 * w) else 0)

def countAux : Nat → Nat → List Nat → List Nat
  | 0, _, st => st
  | n + 1, w, st => countAux n (3 * w) (countStep w st)

def LIVE0 : Nat := (countAux 10 1 (1 :: List.replicate 15 0)).getD 15 0
def LIVE : Nat := LIVE0 ||| (LIVE0 <<< 59049)

def next (p : Nat × Nat) : Nat × Nat := (winNext p.2 &&& LIVE, loseNext p.1 &&& LIVE)

def masks : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => next (masks n)

/-! ## The boards of one black triple -/

def boardsOf (bl : CellSet) : List Board :=
  XFoundation.triples.flatMap fun gr => [⟨bl, gr, .first⟩, ⟨bl, gr, .second⟩]

def posOf (x : Board) (h : Rules.liveBoard x = true) : Rules.Position :=
  ⟨x, by simp only [Rules.validBoard, h, Bool.true_or]⟩

/-- At a live board: the combos give the rules' successors, the board lies inside `LIVE` and
`ALL`, and the mask of its live targets lies inside `ALL`. -/
def agreeB (x : Board) : Bool :=
  if h : Rules.liveBoard x = true then
    spec (posOf x h) == fsucc x && bitAt LIVE (idx x) && bitAt ALL (idx x) &&
      ((fsucc x).1 &&& ALL) == (fsucc x).1
  else true

def agreeRow (bl : CellSet) : Bool := (boardsOf bl).all agreeB

abbrev Won (p : Player) (s : Rules.Position) (n : Nat) : Prop :=
  ∃ σ : Strategy Rules.game p, WinWithin σ s n

/-! ## Bits -/

theorem ex_cons {α : Type} {P : α → Prop} {a : α} {l : List α} :
    (∃ x ∈ a :: l, P x) ↔ P a ∨ ∃ x ∈ l, P x := by simp

theorem testBit_bit (n i : Nat) : (1 <<< n).testBit i = (n == i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : n = i <;> simp [h]

theorem sh_bit (T : Nat) (δ : Int) (i : Nat) :
    (sh T δ).testBit i = true ↔ 0 ≤ (i : Int) + δ ∧ T.testBit ((i : Int) + δ).toNat = true := by
  unfold sh
  by_cases h : 0 ≤ δ
  · simp only [h, ↓reduceIte]
    rw [Nat.testBit_shiftRight]
    have e : δ.toNat + i = ((i : Int) + δ).toNat := by omega
    rw [e]
    exact ⟨fun b => ⟨by omega, b⟩, fun b => b.2⟩
  · simp only [h, ↓reduceIte]
    rw [Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨le, b⟩
      have e : i - (-δ).toNat = ((i : Int) + δ).toNat := by omega
      exact ⟨by omega, by rw [← e]; exact b⟩
    · rintro ⟨le, b⟩
      have e : i - (-δ).toNat = ((i : Int) + δ).toNat := by omega
      exact ⟨by omega, by rw [e]; exact b⟩

/-! ## What the combos give at one board -/

def fstep (i : Nat) (acc : Nat × Bool) (c : Combo) : Nat × Bool :=
  if bitAt c.A i then
    (if c.ej then (acc.1, true)
     else if 0 ≤ (i : Int) + c.δ then (acc.1 ||| (1 <<< ((i : Int) + c.δ).toNat), acc.2) else acc)
  else acc

theorem fsucc_eq (x : Board) : fsucc x = combos.foldl (fstep (idx x)) (0, false) := rfl

def Hit (i j : Nat) (c : Combo) : Prop :=
  bitAt c.A i = true ∧ c.ej = false ∧ 0 ≤ (i : Int) + c.δ ∧ ((i : Int) + c.δ).toNat = j

def Ej (i : Nat) (c : Combo) : Prop := bitAt c.A i = true ∧ c.ej = true

theorem fstep_spec (i j : Nat) (acc : Nat × Bool) (c : Combo) :
    ((fstep i acc c).1.testBit j = true ↔ acc.1.testBit j = true ∨ Hit i j c) ∧
    ((fstep i acc c).2 = true ↔ acc.2 = true ∨ Ej i c) := by
  unfold fstep Hit Ej
  by_cases a : bitAt c.A i = true
  · simp only [a, ↓reduceIte]
    cases e : c.ej
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases z : 0 ≤ (i : Int) + c.δ
      · simp only [z, ↓reduceIte]
        rw [Nat.testBit_or, testBit_bit]
        simp
      · simp only [z, ↓reduceIte]
        simp
    · simp
  · simp only [a, ↓reduceIte, Bool.false_eq_true]
    simp

theorem fold_spec (i j : Nat) : ∀ (L : List Combo) (acc : Nat × Bool),
    ((L.foldl (fstep i) acc).1.testBit j = true ↔ acc.1.testBit j = true ∨ ∃ c ∈ L, Hit i j c) ∧
    ((L.foldl (fstep i) acc).2 = true ↔ acc.2 = true ∨ ∃ c ∈ L, Ej i c)
  | [], acc => by simp
  | cc :: L, acc => by
    rw [List.foldl_cons, (fold_spec i j L _).1, (fold_spec i j L _).2, (fstep_spec i j acc cc).1,
      (fstep_spec i j acc cc).2, ex_cons, ex_cons, or_assoc, or_assoc]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem fsucc_bit (x : Board) (j : Nat) :
    (fsucc x).1.testBit j = true ↔ ∃ c ∈ combos, Hit (idx x) j c := by
  rw [fsucc_eq, (fold_spec _ j combos _).1]
  simp

theorem fsucc_ej (x : Board) : (fsucc x).2 = true ↔ ∃ c ∈ combos, Ej (idx x) c := by
  rw [fsucc_eq, (fold_spec _ 0 combos _).2]
  simp

/-! ## The bit-parallel layers at one board -/

def wstep (T : Nat) (m : Nat) (c : Combo) : Nat := m ||| (if c.ej then c.A else c.A &&& sh T c.δ)

def Good (T i : Nat) (c : Combo) : Prop :=
  bitAt c.A i = true ∧ (c.ej = true ∨ (sh T c.δ).testBit i = true)

theorem wfold (T i : Nat) : ∀ (L : List Combo) (m : Nat),
    (L.foldl (wstep T) m).testBit i = true ↔ m.testBit i = true ∨ ∃ c ∈ L, Good T i c
  | [], m => by simp
  | cc :: L, m => by
    rw [List.foldl_cons, wfold T i L, ex_cons, ← or_assoc]
    apply or_congr_left
    unfold wstep Good bitAt
    rw [Nat.testBit_or]
    cases e : cc.ej <;> simp [Nat.testBit_and]

theorem winNext_bit (T i : Nat) : (winNext T).testBit i = true ↔ ∃ c ∈ combos, Good T i c := by
  have : winNext T = combos.foldl (wstep T) 0 := rfl
  rw [this, wfold]
  simp

theorem loseNext_bit (S i : Nat) :
    (loseNext S).testBit i = true ↔ ALL.testBit i = true ∧ ¬ ∃ c ∈ combos, Good (ALL ^^^ S) i c := by
  have : loseNext S = ALL ^^^ (ALL &&& combos.foldl (wstep (ALL ^^^ S)) 0) := rfl
  rw [this, Nat.testBit_xor, Nat.testBit_and]
  have w := wfold (ALL ^^^ S) i combos 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at w
  rw [← w]
  cases ALL.testBit i <;> cases (combos.foldl (wstep (ALL ^^^ S)) 0).testBit i <;> simp

/-! ## What the rules' successors give, in the same form -/

def specStep (acc : Nat × Bool) (t : Rules.Position) : Nat × Bool :=
  if Rules.winner t == none then (acc.1 ||| (1 <<< idx t.val), acc.2) else (acc.1, true)

theorem spec_eq (s : Rules.Position) : spec s = (Rules.successors s).foldl specStep (0, false) := rfl

theorem spec_fold (j : Nat) : ∀ (L : List Rules.Position) (acc : Nat × Bool),
    ((L.foldl specStep acc).1.testBit j = true ↔
      acc.1.testBit j = true ∨ ∃ t ∈ L, Rules.winner t = none ∧ idx t.val = j) ∧
    ((L.foldl specStep acc).2 = true ↔ acc.2 = true ∨ ∃ t ∈ L, Rules.winner t ≠ none)
  | [], acc => by simp
  | t :: L, acc => by
    rw [List.foldl_cons, (spec_fold j L _).1, (spec_fold j L _).2, ex_cons, ex_cons, ← or_assoc,
      ← or_assoc]
    by_cases w : Rules.winner t = none
    · have e : specStep acc t = (acc.1 ||| 1 <<< idx t.val, acc.2) := by simp [specStep, w]
      rw [e, Nat.testBit_or, testBit_bit]
      simp [w]
    · have e : specStep acc t = (acc.1, true) := by simp [specStep, w]
      rw [e]
      simp [w]

theorem spec_bit (s : Rules.Position) (j : Nat) :
    (spec s).1.testBit j = true ↔ ∃ t ∈ Rules.successors s, Rules.winner t = none ∧ idx t.val = j := by
  rw [spec_eq, (spec_fold j _ _).1]
  simp

theorem spec_ej (s : Rules.Position) :
    (spec s).2 = true ↔ ∃ t ∈ Rules.successors s, Rules.winner t ≠ none := by
  rw [spec_eq, (spec_fold 0 _ _).2]
  simp

/-! ## Given agreement at every live board -/

/-- What the kernel checks at each live board. -/
def AgreeAt (s : Rules.Position) : Prop :=
  spec s = fsucc s.val ∧ bitAt LIVE (idx s.val) = true ∧ bitAt ALL (idx s.val) = true ∧
    ((fsucc s.val).1 &&& ALL) = (fsucc s.val).1

section agree
variable (agree : ∀ s : Rules.Position, Rules.winner s = none → AgreeAt s)
include agree

def has (m : Nat) (s : Rules.Position) : Prop := m.testBit (idx s.val) = true

theorem win_iff (T : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    (winNext T).testBit (idx s.val) = true ↔ ∃ t ∈ Rules.successors s,
      Rules.winner t = some s.val.turn ∨ (Rules.winner t = none ∧ has T t) := by
  obtain ⟨sp, _, _, _⟩ := agree s live
  rw [winNext_bit]
  constructor
  · rintro ⟨c, mem, a, ej | hit⟩
    · have : (fsucc s.val).2 = true := (fsucc_ej _).mpr ⟨c, mem, a, ej⟩
      rw [← sp] at this
      obtain ⟨t, tm, tw⟩ := (spec_ej s).mp this
      exact ⟨t, tm, Or.inl (Rules.ejection_winner_is_mover ⟨live, tm⟩ tw)⟩
    · rw [sh_bit] at hit
      cases e : c.ej
      · have : (fsucc s.val).1.testBit ((idx s.val : Int) + c.δ).toNat = true :=
          (fsucc_bit _ _).mpr ⟨c, mem, a, e, hit.1, rfl⟩
        rw [← sp] at this
        obtain ⟨t, tm, tl, ti⟩ := (spec_bit s _).mp this
        exact ⟨t, tm, Or.inr ⟨tl, by unfold has; rw [ti]; exact hit.2⟩⟩
      · have : (fsucc s.val).2 = true := (fsucc_ej _).mpr ⟨c, mem, a, e⟩
        rw [← sp] at this
        obtain ⟨t, tm, tw⟩ := (spec_ej s).mp this
        exact ⟨t, tm, Or.inl (Rules.ejection_winner_is_mover ⟨live, tm⟩ tw)⟩
  · rintro ⟨t, tm, won | ⟨tl, ht⟩⟩
    · have : (spec s).2 = true := (spec_ej s).mpr ⟨t, tm, by rw [won]; simp⟩
      rw [sp] at this
      obtain ⟨c, mem, a, e⟩ := (fsucc_ej _).mp this
      exact ⟨c, mem, a, Or.inl e⟩
    · have : (spec s).1.testBit (idx t.val) = true := (spec_bit s _).mpr ⟨t, tm, tl, rfl⟩
      rw [sp] at this
      obtain ⟨c, mem, a, e, z, ti⟩ := (fsucc_bit _ _).mp this
      refine ⟨c, mem, a, Or.inr ((sh_bit _ _ _).mpr ⟨z, ?_⟩)⟩
      rw [ti]; exact ht

theorem lose_iff (S : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    (loseNext S).testBit (idx s.val) = true ↔
      ∀ t ∈ Rules.successors s, Rules.winner t = none ∧ has S t := by
  obtain ⟨sp, _, all, inAll⟩ := agree s live
  rw [loseNext_bit]
  constructor
  · rintro ⟨_, noBad⟩ t tm
    have tl : Rules.winner t = none := by
      apply Classical.byContradiction
      intro tw
      have : (spec s).2 = true := (spec_ej s).mpr ⟨t, tm, tw⟩
      rw [sp] at this
      obtain ⟨c, mem, a, e⟩ := (fsucc_ej _).mp this
      exact noBad ⟨c, mem, a, Or.inl e⟩
    refine ⟨tl, ?_⟩
    apply Classical.byContradiction
    intro notS
    have hb : (spec s).1.testBit (idx t.val) = true := (spec_bit s _).mpr ⟨t, tm, tl, rfl⟩
    rw [sp] at hb
    obtain ⟨c, mem, a, e, z, ti⟩ := (fsucc_bit _ _).mp hb
    have inA : ALL.testBit (idx t.val) = true := by
      have := congrArg (fun m => m.testBit (idx t.val)) inAll
      simp only [Nat.testBit_and, hb, Bool.true_and] at this
      exact this
    refine noBad ⟨c, mem, a, Or.inr ((sh_bit _ _ _).mpr ⟨z, ?_⟩)⟩
    rw [ti, Nat.testBit_xor, inA]
    unfold has at notS
    simpa using notS
  · intro every
    refine ⟨all, ?_⟩
    rintro ⟨c, mem, a, ej | bad⟩
    · have : (fsucc s.val).2 = true := (fsucc_ej _).mpr ⟨c, mem, a, ej⟩
      rw [← sp] at this
      obtain ⟨t, tm, tw⟩ := (spec_ej s).mp this
      exact tw (every t tm).1
    · rw [sh_bit] at bad
      cases e : c.ej
      · have hf : (fsucc s.val).1.testBit ((idx s.val : Int) + c.δ).toNat = true :=
          (fsucc_bit _ _).mpr ⟨c, mem, a, e, bad.1, rfl⟩
        have inA : ALL.testBit ((idx s.val : Int) + c.δ).toNat = true := by
          have := congrArg (fun m => m.testBit ((idx s.val : Int) + c.δ).toNat) inAll
          simp only [Nat.testBit_and, hf, Bool.true_and] at this
          exact this
        have hb := hf
        rw [← sp] at hb
        obtain ⟨t, tm, _, ti⟩ := (spec_bit s _).mp hb
        have hs := (every t tm).2
        unfold has at hs
        have b2 := bad.2
        rw [Nat.testBit_xor, inA, ← ti, hs] at b2
        exact absurd b2 (by decide)
      · have : (fsucc s.val).2 = true := (fsucc_ej _).mpr ⟨c, mem, a, e⟩
        rw [← sp] at this
        obtain ⟨t, tm, tw⟩ := (spec_ej s).mp this
        exact tw (every t tm).1

theorem next_bits (p : Nat × Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    (next p).1.testBit (idx s.val) = (winNext p.2).testBit (idx s.val) ∧
    (next p).2.testBit (idx s.val) = (loseNext p.1).testBit (idx s.val) := by
  obtain ⟨_, lv, _, _⟩ := agree s live
  unfold bitAt at lv
  simp [next, Nat.testBit_and, lv]

omit agree in
theorem turn_other {s t : Rules.Position} (legal : Rules.game.Move s t) : t.val.turn = s.val.turn.other :=
  Rules.move_turn legal

theorem masks_succ_W (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    has (masks (n + 1)).1 s ↔ ∃ t ∈ Rules.successors s,
      Rules.winner t = some s.val.turn ∨ (Rules.winner t = none ∧ has (masks n).2 t) := by
  unfold has
  show (next (masks n)).1.testBit (idx s.val) = true ↔ _
  rw [(next_bits agree _ s live).1]
  exact win_iff agree _ s live

theorem masks_succ_L (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) :
    has (masks (n + 1)).2 s ↔ ∀ t ∈ Rules.successors s, Rules.winner t = none ∧ has (masks n).1 t := by
  unfold has
  show (next (masks n)).2.testBit (idx s.val) = true ↔ _
  rw [(next_bits agree _ s live).2]
  exact lose_iff agree _ s live

theorem sound : ∀ n (s : Rules.Position), Rules.winner s = none →
    (has (masks n).1 s → Won s.val.turn s n) ∧ (has (masks n).2 s → Won s.val.turn.other s n) := by
  intro n
  induction n with
  | zero => intro s _; simp [masks, has]
  | succ n ih =>
    intro s live
    constructor
    · intro h
      obtain ⟨t, mem, ht⟩ := (masks_succ_W agree n s live).mp h
      have legal : Rules.game.Move s t := ⟨live, mem⟩
      apply move_winWithin (G := Rules.game) rfl legal
      rcases ht with won | ⟨tlive, ht⟩
      · exact exists_winWithin_weaken ⟨defaultStrategy _ _, terminal_winWithin_zero won _⟩ (Nat.zero_le _)
      · have := (ih t tlive).2 ht
        rwa [turn_other legal, Player.other_other] at this
    · intro h
      have all := (masks_succ_L agree n s live).mp h
      apply all_moves_winWithin (G := Rules.game) live (Player.other_ne _).symm
      intro t legal
      have ht := all t legal.2
      have := (ih t ht.1).1 ht.2
      rwa [turn_other legal] at this

theorem complete : ∀ n (p : Player) (s : Rules.Position), Rules.winner s = none → Won p s n →
    (s.val.turn = p → has (masks n).1 s) ∧ (s.val.turn ≠ p → has (masks n).2 s) := by
  intro n
  induction n with
  | zero =>
    intro p s live ⟨σ, win⟩
    exact absurd (win.2 0 σ.init s Reach.root live) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro p s live ⟨σ, win⟩
    constructor
    · intro turn
      apply (masks_succ_W agree n s live).mpr
      have legal : Rules.game.Move s (σ.choose σ.init s) := σ.legal σ.init s live turn
      obtain ⟨τ, wt⟩ := win.step legal (fun _ => rfl)
      refine ⟨_, legal.2, ?_⟩
      by_cases tl : Rules.winner (σ.choose σ.init s) = none
      · right
        refine ⟨tl, (ih p _ tl ⟨τ, wt⟩).2 ?_⟩
        rw [turn_other legal, turn]
        exact Player.other_ne p
      · left
        exact Rules.ejection_winner_is_mover legal tl
    · intro turn
      apply (masks_succ_L agree n s live).mpr
      intro t mem
      have legal : Rules.game.Move s t := ⟨live, mem⟩
      obtain ⟨τ, wt⟩ := win.step legal (fun h => absurd h turn)
      have other : s.val.turn = p.other := by
        cases p <;> cases h : s.val.turn <;> simp_all [Player.other]
      have tl : Rules.winner t = none := by
        apply Classical.byContradiction
        intro tl
        have won := Rules.ejection_winner_is_mover legal tl
        exact win.1 1 _ t (Reach.step Reach.root legal fun h => absurd h turn)
          (by show Rules.winner t = some p.other; rw [won]; exact congrArg some other)
      refine ⟨tl, (ih p t tl ⟨τ, wt⟩).1 ?_⟩
      rw [turn_other legal, other, Player.other_other]

/-! ## From the fixed point -/

section fixed
variable (fix : masks 13 = masks 12)
include fix

def S (s : Rules.Position) : Prop := Rules.winner s = none ∧ has (masks 12).1 s
def T (s : Rules.Position) : Prop := Rules.winner s = none ∧ has (masks 12).2 s

theorem S_iff (s : Rules.Position) (live : Rules.winner s = none) :
    has (masks 12).1 s ↔ ∃ t ∈ Rules.successors s,
      Rules.winner t = some s.val.turn ∨ (Rules.winner t = none ∧ has (masks 12).2 t) := by
  have h := masks_succ_W agree 12 s live
  have f : masks (12 + 1) = masks 12 := fix
  rw [f] at h
  exact h

theorem T_iff (s : Rules.Position) (live : Rules.winner s = none) :
    has (masks 12).2 s ↔ ∀ t ∈ Rules.successors s, Rules.winner t = none ∧ has (masks 12).1 t := by
  have h := masks_succ_L agree 12 s live
  have f : masks (12 + 1) = masks 12 := fix
  rw [f] at h
  exact h

theorem boundary : DrawClosure.Boundary Rules.game (S) (T) where
  alternating legal _ := Rules.move_turn legal
  immediate legal won := ⟨legal.1, (S_iff agree fix _ legal.1).mpr ⟨_, legal.2, Or.inl won⟩⟩
  dn legal live lost := ⟨legal.1, (S_iff agree fix _ legal.1).mpr ⟨_, legal.2, Or.inr ⟨live, lost.2⟩⟩⟩

theorem keep (s : Rules.Position) (z : DrawClosure.Z Rules.game (S) (T) s) :
    ∃ t, Rules.game.Move s t ∧ DrawClosure.Z Rules.game (S) (T) t := by
  obtain ⟨live, notS, notT⟩ := z
  have : ¬ ∀ t ∈ Rules.successors s, Rules.winner t = none ∧ has (masks 12).1 t :=
    fun h => notT ⟨live, (T_iff agree fix s live).mpr h⟩
  simp only [Classical.not_forall] at this
  obtain ⟨t, mem, out⟩ := this
  have legal : Rules.game.Move s t := ⟨live, mem⟩
  have tl : Rules.winner t = none := by
    apply Classical.byContradiction
    intro tl
    exact notS ((boundary agree fix).immediate legal (Rules.ejection_winner_is_mover legal tl))
  exact ⟨t, legal, tl, fun st => out ⟨tl, st.2⟩, fun lt => notS ((boundary agree fix).dn legal tl lt)⟩

omit fix in
theorem s_nonloss (s : Rules.Position) (w : S s) : Nonloss Rules.game (Rules.game.turn s) s := by
  obtain ⟨σ, win⟩ := (sound agree 12 s w.1).1 w.2
  exact ⟨σ, win.1⟩

/-- From every live position, a side that can force a win at all can do so within 12 plies. -/
theorem within_twelve (s : Rules.Position) (p : Player) (live : Rules.winner s = none)
    (fw : FiniteWin Rules.game p s) : Won p s 12 := by
  by_cases hs : has (masks 12).1 s
  · have w := (sound agree 12 s live).1 hs
    by_cases turn : s.val.turn = p
    · rwa [turn] at w
    · obtain ⟨σ, win⟩ := w
      exfalso
      have other : p = s.val.turn.other := by
        cases p <;> cases h : s.val.turn <;> simp_all [Player.other]
      exact fw.not_nonloss_other (by rw [other, Player.other_other]; exact ⟨σ, win.1⟩)
  · by_cases ht : has (masks 12).2 s
    · have w := (sound agree 12 s live).2 ht
      by_cases turn : s.val.turn.other = p
      · rwa [turn] at w
      · obtain ⟨σ, win⟩ := w
        exfalso
        have other : p = s.val.turn := by
          cases p <;> cases h : s.val.turn <;> simp_all [Player.other]
        exact fw.not_nonloss_other (by rw [other]; exact ⟨σ, win.1⟩)
    · exfalso
      have draw := DrawClosure.both_nonloss (boundary agree fix) (keep agree fix) (s_nonloss agree)
        ⟨live, fun h => hs h.2, fun h => ht h.2⟩
      cases p
      · exact fw.not_nonloss_other draw.2
      · exact fw.not_nonloss_other draw.1

end fixed
end agree


/-! ## The kernel's checks -/

def allTriples : List CellSet := [CellSet.ofList [a,b,c], CellSet.ofList [a,b,d], CellSet.ofList [a,b,e], CellSet.ofList [a,b,f], CellSet.ofList [a,b,g], CellSet.ofList [a,b,h], CellSet.ofList [a,b,i], CellSet.ofList [a,b,j], CellSet.ofList [a,c,d], CellSet.ofList [a,c,e], CellSet.ofList [a,c,f], CellSet.ofList [a,c,g], CellSet.ofList [a,c,h], CellSet.ofList [a,c,i], CellSet.ofList [a,c,j], CellSet.ofList [a,d,e], CellSet.ofList [a,d,f], CellSet.ofList [a,d,g], CellSet.ofList [a,d,h], CellSet.ofList [a,d,i], CellSet.ofList [a,d,j], CellSet.ofList [a,e,f], CellSet.ofList [a,e,g], CellSet.ofList [a,e,h], CellSet.ofList [a,e,i], CellSet.ofList [a,e,j], CellSet.ofList [a,f,g], CellSet.ofList [a,f,h], CellSet.ofList [a,f,i], CellSet.ofList [a,f,j], CellSet.ofList [a,g,h], CellSet.ofList [a,g,i], CellSet.ofList [a,g,j], CellSet.ofList [a,h,i], CellSet.ofList [a,h,j], CellSet.ofList [a,i,j], CellSet.ofList [b,c,d], CellSet.ofList [b,c,e], CellSet.ofList [b,c,f], CellSet.ofList [b,c,g], CellSet.ofList [b,c,h], CellSet.ofList [b,c,i], CellSet.ofList [b,c,j], CellSet.ofList [b,d,e], CellSet.ofList [b,d,f], CellSet.ofList [b,d,g], CellSet.ofList [b,d,h], CellSet.ofList [b,d,i], CellSet.ofList [b,d,j], CellSet.ofList [b,e,f], CellSet.ofList [b,e,g], CellSet.ofList [b,e,h], CellSet.ofList [b,e,i], CellSet.ofList [b,e,j], CellSet.ofList [b,f,g], CellSet.ofList [b,f,h], CellSet.ofList [b,f,i], CellSet.ofList [b,f,j], CellSet.ofList [b,g,h], CellSet.ofList [b,g,i], CellSet.ofList [b,g,j], CellSet.ofList [b,h,i], CellSet.ofList [b,h,j], CellSet.ofList [b,i,j], CellSet.ofList [c,d,e], CellSet.ofList [c,d,f], CellSet.ofList [c,d,g], CellSet.ofList [c,d,h], CellSet.ofList [c,d,i], CellSet.ofList [c,d,j], CellSet.ofList [c,e,f], CellSet.ofList [c,e,g], CellSet.ofList [c,e,h], CellSet.ofList [c,e,i], CellSet.ofList [c,e,j], CellSet.ofList [c,f,g], CellSet.ofList [c,f,h], CellSet.ofList [c,f,i], CellSet.ofList [c,f,j], CellSet.ofList [c,g,h], CellSet.ofList [c,g,i], CellSet.ofList [c,g,j], CellSet.ofList [c,h,i], CellSet.ofList [c,h,j], CellSet.ofList [c,i,j], CellSet.ofList [d,e,f], CellSet.ofList [d,e,g], CellSet.ofList [d,e,h], CellSet.ofList [d,e,i], CellSet.ofList [d,e,j], CellSet.ofList [d,f,g], CellSet.ofList [d,f,h], CellSet.ofList [d,f,i], CellSet.ofList [d,f,j], CellSet.ofList [d,g,h], CellSet.ofList [d,g,i], CellSet.ofList [d,g,j], CellSet.ofList [d,h,i], CellSet.ofList [d,h,j], CellSet.ofList [d,i,j], CellSet.ofList [e,f,g], CellSet.ofList [e,f,h], CellSet.ofList [e,f,i], CellSet.ofList [e,f,j], CellSet.ofList [e,g,h], CellSet.ofList [e,g,i], CellSet.ofList [e,g,j], CellSet.ofList [e,h,i], CellSet.ofList [e,h,j], CellSet.ofList [e,i,j], CellSet.ofList [f,g,h], CellSet.ofList [f,g,i], CellSet.ofList [f,g,j], CellSet.ofList [f,h,i], CellSet.ofList [f,h,j], CellSet.ofList [f,i,j], CellSet.ofList [g,h,i], CellSet.ofList [g,h,j], CellSet.ofList [g,i,j], CellSet.ofList [h,i,j]]

theorem triples_eq : XFoundation.triples = allTriples := by decide +kernel

/-! ## Algebraic bridge: exact equivalence of `Rules.successors` and `combos` -/

private theorem cidx_lt (c : Cell10) : cidx c < 10 := by cases c <;> decide
private theorem cidx_inj {c1 c2 : Cell10} : cidx c1 = cidx c2 ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;> decide

private def cellOfNat : Nat → Cell10
  | 0 => .a | 1 => .b | 2 => .c | 3 => .d | 4 => .e
  | 5 => .f | 6 => .g | 7 => .h | 8 => .i | _ => .j

private theorem cidx_cellOfNat {k : Nat} (hk : k < 10) : cidx (cellOfNat k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

private theorem has_ofFunction (f : Cell10 → Bool) (c : Cell10) :
    (CellSet.ofFunction f).has c = f c := by cases c <;> rfl
private theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

private theorem code_lt (s : CellSet) : code s < 1024 := by
  unfold code
  have ha := b2n_le s.a; have hb := b2n_le s.b; have hc := b2n_le s.c; have hd := b2n_le s.d
  have he := b2n_le s.e; have hf := b2n_le s.f; have hg := b2n_le s.g; have hh := b2n_le s.h
  have hi := b2n_le s.i; have hj := b2n_le s.j
  omega

private theorem code_nested (s : CellSet) : code s =
    b2n s.a + 2 * (b2n s.b + 2 * (b2n s.c + 2 * (b2n s.d + 2 * (b2n s.e +
    2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j)))))))) := by
  unfold code; omega

private theorem testBit_b2n_zero (b : Bool) : (b2n b).testBit 0 = b := by cases b <;> rfl
private theorem testBit_b2n_add_zero (b : Bool) (hi : Nat) : (b2n b + 2 * hi).testBit 0 = b := by
  cases b <;> simp [b2n, Nat.testBit_zero]
private theorem testBit_b2n_add_succ (b : Bool) (hi k : Nat) :
    (b2n b + 2 * hi).testBit (k + 1) = hi.testBit k := by
  rw [Nat.testBit_succ]
  congr 1
  cases b <;> simp [b2n] <;> omega

private theorem code_testBit_cidx (s : CellSet) (c : Cell10) :
    (code s).testBit (cidx c) = s.has c := by
  rw [code_nested]
  cases c <;>
    simp only [cidx, CellSet.has, testBit_b2n_add_succ, testBit_b2n_add_zero, testBit_b2n_zero]

private theorem testBit_1023 {k : Nat} (hk : k < 10) : (1023 : Nat).testBit k = true := by
  rw [show (1023 : Nat) = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hk]

private theorem lt_two_pow_of_lt1024 {a k : Nat} (ha : a < 1024) (hk : ¬ k < 10) :
    a.testBit k = false := by
  have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)

private theorem cmask_fold_lt (l : List Cell10) (acc : Nat) (hacc : acc < 1024) :
    l.foldl (fun m c => m ||| (1 <<< cidx c)) acc < 1024 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    have ha : (1 <<< cidx a) < 2 ^ 10 := by cases a <;> decide
    exact Nat.or_lt_two_pow (show acc < 2 ^ 10 from hacc) ha

private theorem cmask_lt (l : List Cell10) : cmask l < 1024 := cmask_fold_lt l 0 (by decide)

private theorem cmask_fold_testBit (l : List Cell10) (acc : Nat) (c : Cell10) :
    (l.foldl (fun m x => m ||| (1 <<< cidx x)) acc).testBit (cidx c) =
      (acc.testBit (cidx c) || l.contains c) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, testBit_bit]
    by_cases h : a = c
    · subst h; simp
    · have hne : (cidx a == cidx c) = false := by simp [cidx_inj, h]
      simp [hne, Ne.symm h]

private theorem cmask_testBit_cidx (l : List Cell10) (c : Cell10) :
    (cmask l).testBit (cidx c) = l.contains c := by
  simpa [cmask] using cmask_fold_testBit l 0 c

private theorem replace_has (p : CellSet) (rem add : List Cell10) (c : Cell10) :
    (Rules.replace p rem add).has c = ((p.has c && !rem.contains c) || add.contains c) :=
  has_ofFunction _ c

private theorem code_replace (p : CellSet) (rem add : List Cell10) :
    code (Rules.replace p rem add) = (code p &&& (1023 ^^^ cmask rem)) ||| cmask add := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · let c := cellOfNat k
    have hck : cidx c = k := cidx_cellOfNat hk
    rw [← hck, code_testBit_cidx, replace_has,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, code_testBit_cidx, cmask_testBit_cidx,
      cmask_testBit_cidx, testBit_1023 (cidx_lt c)]
    cases p.has c <;> cases rem.contains c <;> cases add.contains c <;> rfl
  · simp [lt_two_pow_of_lt1024 (code_lt _) hk, lt_two_pow_of_lt1024 (cmask_lt _) hk]

private theorem subset_mask_iff {a b : Nat} (ha : a < 1024) (hb : b < 1024) :
    ((a &&& b) == b) = true ↔ ∀ k < 10, b.testBit k = true → a.testBit k = true := by
  rw [beq_iff_eq]
  constructor
  · intro heq k _ hbk
    have := congrArg (fun n => n.testBit k) heq
    simp [Nat.testBit_and, hbk] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 10
    · cases hbk : b.testBit k
      · simp
      · simp [hall k hk hbk]
    · simp [lt_two_pow_of_lt1024 ha hk, lt_two_pow_of_lt1024 hb hk]

private theorem disj_mask_iff {a b : Nat} (ha : a < 1024) (_hb : b < 1024) :
    ((a &&& b) == 0) = true ↔ ∀ k < 10, b.testBit k = true → a.testBit k = false := by
  rw [beq_iff_eq]
  constructor
  · intro heq k _ hbk
    have := congrArg (fun n => n.testBit k) heq
    simp [Nat.testBit_and, hbk] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 10
    · cases hbk : b.testBit k
      · simp
      · simp [hall k hk hbk]
    · simp [lt_two_pow_of_lt1024 ha hk]

private theorem disjoint_bits {x : Board} (hd : Rules.disjoint x = true) :
    ∀ k < 10, !((code x.black).testBit k && (code x.gray).testBit k) = true := by
  intro k hk
  have hall := List.all_eq_true.mp hd (cellOfNat k) (by cases cellOfNat k <;> decide)
  rw [← cidx_cellOfNat hk, code_testBit_cidx, code_testBit_cidx]
  exact hall

private def bitNat (m k : Nat) : Nat := if m.testBit k then 1 else 0

private theorem shift_and_one (m k : Nat) : (m >>> k) &&& 1 = bitNat m k := by
  have hmod : (m >>> k) &&& 1 = (m >>> k) % 2 := Nat.and_one_is_mod (m >>> k)
  rw [hmod]
  unfold bitNat
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (m >>> k) % 2 with
  | zero => simp
  | succ n =>
    have hn : n = 0 := by omega
    subst hn
    simp

private theorem and_one_eq_bitNat (m : Nat) : m &&& 1 = bitNat m 0 := by
  simpa using shift_and_one m 0

private theorem spread_replace_int (m rem add : Nat)
    (hsub : ∀ k < 10, rem.testBit k = true → m.testBit k = true)
    (hdisj : ∀ k < 10, add.testBit k = true → (m.testBit k && !rem.testBit k) = false) :
    (spread ((m &&& (1023 ^^^ rem)) ||| add) : Int) =
      (spread m : Int) + ((spread add : Int) - spread rem) := by
  have hbit : ∀ k < 10,
      (bitNat ((m &&& (1023 ^^^ rem)) ||| add) k : Int) =
        (bitNat m k : Int) + (bitNat add k : Int) - (bitNat rem k : Int) := by
    intro k hk
    have hs := hsub k hk
    have hd := hdisj k hk
    unfold bitNat
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_1023 hk]
    cases hm : m.testBit k <;> cases hr : rem.testBit k <;> cases ha : add.testBit k <;>
      simp_all
  have hlin : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int),
      (b0 + c0 - a0) + 3 * (b1 + c1 - a1) + 9 * (b2 + c2 - a2) + 27 * (b3 + c3 - a3) +
        81 * (b4 + c4 - a4) + 243 * (b5 + c5 - a5) + 729 * (b6 + c6 - a6) +
        2187 * (b7 + c7 - a7) + 6561 * (b8 + c8 - a8) + 19683 * (b9 + c9 - a9) =
      (b0 + 3 * b1 + 9 * b2 + 27 * b3 + 81 * b4 + 243 * b5 + 729 * b6 + 2187 * b7 + 6561 * b8 + 19683 * b9) +
      ((c0 + 3 * c1 + 9 * c2 + 27 * c3 + 81 * c4 + 243 * c5 + 729 * c6 + 2187 * c7 + 6561 * c8 + 19683 * c9) -
       (a0 + 3 * a1 + 9 * a2 + 27 * a3 + 81 * a4 + 243 * a5 + 729 * a6 + 2187 * a7 + 6561 * a8 + 19683 * a9)) := by
    intros
    have h1 : ∀ (k x y z : Int), k * (x + y - z) = k * x + k * y - k * z := fun k x y z => by
      rw [Int.mul_sub, Int.mul_add]
    have hadd : ∀ (p1 p2 q1 q2 r1 r2 : Int),
        (p1 + (q1 - r1)) + (p2 + q2 - r2) = (p1 + p2) + ((q1 + q2) - (r1 + r2)) := fun _ _ _ _ _ _ => by omega
    have h0' : ∀ (x y z : Int), x + y - z = x + (y - z) := fun _ _ _ => by omega
    rw [h0', h1 3, hadd, h1 9, hadd, h1 27, hadd, h1 81, hadd, h1 243, hadd,
      h1 729, hadd, h1 2187, hadd, h1 6561, hadd, h1 19683, hadd]
  unfold spread
  simp only [shift_and_one]
  simp only [and_one_eq_bitNat, Int.natCast_add, Int.natCast_mul]
  rw [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
    hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide),
    hbit 8 (by decide), hbit 9 (by decide)]
  exact hlin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private def digitAt (bm gm k : Nat) : Nat := bitNat bm k + 2 * bitNat gm k

private def spreadPrefix (bm gm : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => spreadPrefix bm gm n + digitAt bm gm n * 3 ^ n

private theorem spreadPrefix_ten (bm gm : Nat) :
    spread bm + 2 * spread gm = spreadPrefix bm gm 10 := by
  have hcomb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat),
      (a0 + 3 * a1 + 9 * a2 + 27 * a3 + 81 * a4 + 243 * a5 + 729 * a6 + 2187 * a7 + 6561 * a8 + 19683 * a9) +
      2 * (b0 + 3 * b1 + 9 * b2 + 27 * b3 + 81 * b4 + 243 * b5 + 729 * b6 + 2187 * b7 + 6561 * b8 + 19683 * b9) =
      0 + (a0 + 2 * b0) * 1 + (a1 + 2 * b1) * 3 + (a2 + 2 * b2) * 9 + (a3 + 2 * b3) * 27 +
        (a4 + 2 * b4) * 81 + (a5 + 2 * b5) * 243 + (a6 + 2 * b6) * 729 +
        (a7 + 2 * b7) * 2187 + (a8 + 2 * b8) * 6561 + (a9 + 2 * b9) * 19683 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    have hstep : ∀ (x y a b w : Nat), (x + w * a) + 2 * (y + w * b) = (x + 2 * y) + (a + 2 * b) * w := by
      intro x y a b w
      have : w * a + 2 * (w * b) = (a + 2 * b) * w := by
        rw [Nat.add_mul, Nat.mul_comm a w, Nat.mul_comm (2 * b) w, Nat.mul_left_comm]
      rw [Nat.mul_add]
      omega
    rw [hstep _ _ a9 b9 19683, hstep _ _ a8 b8 6561, hstep _ _ a7 b7 2187, hstep _ _ a6 b6 729,
      hstep _ _ a5 b5 243, hstep _ _ a4 b4 81, hstep _ _ a3 b3 27, hstep _ _ a2 b2 9,
      hstep _ _ a1 b1 3, Nat.zero_add, Nat.mul_one]
  unfold spread
  simp only [shift_and_one]
  simp only [and_one_eq_bitNat, spreadPrefix, digitAt]
  exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem digitAt_lt_three {bm gm k : Nat} (hd : !(bm.testBit k && gm.testBit k) = true) :
    digitAt bm gm k < 3 := by
  unfold digitAt bitNat
  cases hb : bm.testBit k <;> cases hg : gm.testBit k <;> simp_all

private theorem spreadPrefix_lt (bm gm : Nat)
    (hd : ∀ k < 10, !(bm.testBit k && gm.testBit k) = true) :
    ∀ n ≤ 10, spreadPrefix bm gm n < 3 ^ n
  | 0, _ => by simp [spreadPrefix]
  | n + 1, hn => by
    have ih := spreadPrefix_lt bm gm hd n (by omega)
    have hdlt : digitAt bm gm n < 3 := digitAt_lt_three (hd n (by omega))
    have hpow : 3 ^ (n + 1) = 3 ^ n + 2 * 3 ^ n := by rw [Nat.pow_succ]; omega
    unfold spreadPrefix
    have hmul : digitAt bm gm n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) (by omega)
    omega

private theorem baseIdx_lt (x : Board) (hd : Rules.disjoint x = true) :
    spread (code x.black) + 2 * spread (code x.gray) < 59049 := by
  rw [spreadPrefix_ten]
  exact spreadPrefix_lt _ _ (disjoint_bits hd) 10 (Nat.le_refl 10)

private theorem idx_lt (x : Board) (hd : Rules.disjoint x = true) : idx x < 118098 := by
  have h := baseIdx_lt x hd
  unfold idx key tn
  cases x.turn <;> simp <;> omega

private theorem testBit_ALL (k : Nat) : ALL.testBit k = decide (k < 118098) := by
  rw [ALL.eq_1]
  exact Nat.testBit_two_pow_sub_one 118098 k

private theorem testBit_TURN0 (k : Nat) : TURN0.testBit k = decide (k < 59049) := by
  rw [TURN0.eq_1]
  exact Nat.testBit_two_pow_sub_one 59049 k

private theorem bitAt_ALL_of_lt {k : Nat} (hk : k < 118098) : bitAt ALL k = true := by
  unfold bitAt
  rw [testBit_ALL]
  exact decide_eq_true hk

/-! ### `LIVE` membership for every live board -/

private def cntB (bm : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntB bm n + bitNat bm n

private theorem count_eq_cntB (s : CellSet) : Rules.count s = cntB (code s) 10 := by
  have h0 : (code s).testBit 0 = s.has .a := code_testBit_cidx s .a
  have h1 : (code s).testBit 1 = s.has .b := code_testBit_cidx s .b
  have h2 : (code s).testBit 2 = s.has .c := code_testBit_cidx s .c
  have h3 : (code s).testBit 3 = s.has .d := code_testBit_cidx s .d
  have h4 : (code s).testBit 4 = s.has .e := code_testBit_cidx s .e
  have h5 : (code s).testBit 5 = s.has .f := code_testBit_cidx s .f
  have h6 : (code s).testBit 6 = s.has .g := code_testBit_cidx s .g
  have h7 : (code s).testBit 7 = s.has .h := code_testBit_cidx s .h
  have h8 : (code s).testBit 8 = s.has .i := code_testBit_cidx s .i
  have h9 : (code s).testBit 9 = s.has .j := code_testBit_cidx s .j
  change (Cell10.all.filter s.has).length = cntB (code s) 10
  rw [← List.countP_eq_length_filter]
  simp only [Cell10.all, List.countP_cons, List.countP_nil, cntB, bitNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [Nat.zero_add]
  ac_rfl

private theorem cntB_mono (bm : Nat) : ∀ {m n : Nat}, m ≤ n → cntB bm m ≤ cntB bm n := by
  intro m n h
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm
    exact Nat.le_refl 0
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq; exact Nat.le_refl _
    · have hle : cntB bm m ≤ cntB bm n := ih (by omega)
      change cntB bm m ≤ cntB bm n + bitNat bm n
      omega

private theorem getD_map_range {α : Type} (n k : Nat) (f : Nat → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem countStep_testBit (w : Nat) (st : List Nat) (s b g db dg : Nat)
    (hb : b + db ≤ 3) (hg : g + dg ≤ 3)
    (hd : (db = 0 ∧ dg = 0) ∨ (db = 1 ∧ dg = 0) ∨ (db = 0 ∧ dg = 1))
    (hprev : (st.getD (4 * b + g) 0).testBit s = true) :
    ((countStep w st).getD (4 * (b + db) + (g + dg)) 0).testBit (s + (db + 2 * dg) * w) = true := by
  have hk : 4 * (b + db) + (g + dg) < 16 := by omega
  unfold countStep
  rw [getD_map_range 16 _ _ 0 hk]
  have hdiv : (4 * (b + db) + (g + dg)) / 4 = b + db := by omega
  have hmod : (4 * (b + db) + (g + dg)) % 4 = g + dg := by omega
  rw [hdiv, hmod, Nat.testBit_or, Nat.testBit_or]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs : s + (0 + 2 * 0) * w = s := by omega
    have hk0 : 4 * (b + 0) + (g + 0) = 4 * b + g := by omega
    rw [hs, hk0, hprev]
    rfl
  · have hpos : 0 < b + 1 := by omega
    have hsub : 4 * (b + 1) + (g + 0) - 4 = 4 * b + g := by omega
    have hge : w ≤ s + (1 + 2 * 0) * w := by omega
    have hs : s + (1 + 2 * 0) * w - w = s := by omega
    simp only [hpos, ↓reduceIte, hsub, Nat.testBit_shiftLeft, hge, decide_true, hs, hprev,
      Bool.and_true, Bool.or_true, Bool.true_or]
  · have hpos : 0 < g + 1 := by omega
    have hsub : 4 * (b + 0) + (g + 1) - 1 = 4 * b + g := by omega
    have hge : 2 * w ≤ s + (0 + 2 * 1) * w := by omega
    have hs : s + (0 + 2 * 1) * w - 2 * w = s := by omega
    simp only [hpos, ↓reduceIte, hsub, Nat.testBit_shiftLeft, hge, decide_true, hs, hprev,
      Bool.and_true, Bool.or_true]

private theorem countAux_testBit (bm gm : Nat)
    (hd : ∀ k < 10, !(bm.testBit k && gm.testBit k) = true)
    (hb : cntB bm 10 ≤ 3) (hg : cntB gm 10 ≤ 3) :
    ∀ n k (st : List Nat), k + n = 10 →
      (st.getD (4 * cntB bm k + cntB gm k) 0).testBit (spreadPrefix bm gm k) = true →
      ((countAux n (3 ^ k) st).getD (4 * cntB bm 10 + cntB gm 10) 0).testBit
        (spreadPrefix bm gm 10) = true
  | 0, k, st, hkn, hst => by
    have hk : k = 10 := by omega
    subst hk
    exact hst
  | n + 1, k, st, hkn, hst => by
    unfold countAux
    have hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow]
    apply countAux_testBit bm gm hd hb hg n (k + 1) (countStep (3 ^ k) st) (by omega)
    have hbk : cntB bm (k + 1) ≤ 3 := Nat.le_trans (cntB_mono bm (by omega)) hb
    have hgk : cntB gm (k + 1) ≤ 3 := Nat.le_trans (cntB_mono gm (by omega)) hg
    have hdj : (bitNat bm k = 0 ∧ bitNat gm k = 0) ∨
        (bitNat bm k = 1 ∧ bitNat gm k = 0) ∨ (bitNat bm k = 0 ∧ bitNat gm k = 1) := by
      have h := hd k (by omega)
      unfold bitNat
      cases h1 : bm.testBit k <;> cases h2 : gm.testBit k <;> simp_all
    exact countStep_testBit (3 ^ k) st (spreadPrefix bm gm k) (cntB bm k) (cntB gm k)
      (bitNat bm k) (bitNat gm k) hbk hgk hdj hst

private theorem bitAt_LIVE_of_live (x : Board) (hl : Rules.liveBoard x = true) :
    bitAt LIVE (idx x) = true := by
  have hl' := hl
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨hd, hcb⟩, hcg⟩ := hl'
  have hb : cntB (code x.black) 10 = 3 := by rw [← count_eq_cntB, hcb]
  have hg : cntB (code x.gray) 10 = 3 := by rw [← count_eq_cntB, hcg]
  have hinit : ((1 :: List.replicate 15 0).getD (4 * cntB (code x.black) 0 + cntB (code x.gray) 0) 0).testBit
      (spreadPrefix (code x.black) (code x.gray) 0) = true := by
    change ((1 :: List.replicate 15 0).getD 0 0).testBit 0 = true
    decide
  have hlive0 : LIVE0.testBit (spread (code x.black) + 2 * spread (code x.gray)) = true := by
    rw [spreadPrefix_ten]
    have h := countAux_testBit (code x.black) (code x.gray) (disjoint_bits hd)
      (by omega) (by omega) 10 0 (1 :: List.replicate 15 0) rfl hinit
    rw [hb, hg] at h
    exact h
  unfold bitAt LIVE idx key tn
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases x.turn <;> simp [hlive0]

/-! ### `prodMask` characterization -/

private theorem pmFold_spec_aux (dd : List Nat) (w m acc : Nat)
    (hdd : ∀ v ∈ dd, v < 3) (hm : ∀ j, m.testBit j = true → j < w)
    (hacc : ∀ j, acc.testBit j = true → j < 3 * w) :
    (∀ j, (dd.foldl (fun a v => a ||| (m <<< (v * w))) acc).testBit j = true → j < 3 * w) ∧
    (∀ s d, s < w → d < 3 →
      ((dd.foldl (fun a v => a ||| (m <<< (v * w))) acc).testBit (s + d * w) = true ↔
        acc.testBit (s + d * w) = true ∨ (d ∈ dd ∧ m.testBit s = true))) := by
  induction dd generalizing acc with
  | nil => exact ⟨hacc, fun _ _ _ _ => by simp⟩
  | cons v dd ih =>
    have hv : v < 3 := hdd v (List.mem_cons_self ..)
    have hdd' : ∀ u ∈ dd, u < 3 := fun u hu => hdd u (List.mem_cons_of_mem v hu)
    have hacc' : ∀ j, (acc ||| (m <<< (v * w))).testBit j = true → j < 3 * w := by
      intro j hj
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hj
        have hlt := hm _ hj.2
        have h1 : v * w + w = (v + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (v + 1) * w ≤ 3 * w := Nat.mul_le_mul_right w (by omega)
        omega
    obtain ⟨h1, h2⟩ := ih (acc ||| (m <<< (v * w))) hdd' hacc'
    refine ⟨h1, fun s d hs hd => ?_⟩
    rw [List.foldl_cons, h2 s d hs hd, Nat.testBit_or, Bool.or_eq_true]
    have hbit : (m <<< (v * w)).testBit (s + d * w) = true ↔ d = v ∧ m.testBit s = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hle, hms⟩
        have hlt := hm _ hms
        have hdv : d = v := by
          apply Classical.byContradiction
          intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · have h1 : d * w + w = (d + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : (d + 1) * w ≤ v * w := Nat.mul_le_mul_right w (by omega)
            omega
          · have h1 : v * w + w = (v + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : (v + 1) * w ≤ d * w := Nat.mul_le_mul_right w (by omega)
            omega
        subst hdv
        have hsub : s + d * w - d * w = s := by omega
        rw [hsub] at hms
        exact ⟨rfl, hms⟩
      · rintro ⟨rfl, hms⟩
        exact ⟨by omega, by simpa [Nat.add_sub_cancel] using hms⟩
    rw [hbit, List.mem_cons]
    constructor
    · rintro ((ha | ⟨rfl, hm0⟩) | ⟨hmem, hm0⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨Or.inl rfl, hm0⟩
      · exact Or.inr ⟨Or.inr hmem, hm0⟩
    · rintro (ha | ⟨rfl | hmem, hm0⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ⟨rfl, hm0⟩)
      · exact Or.inr ⟨hmem, hm0⟩

private theorem pmAux_spec (bm gm : Nat)
    (hd : ∀ k < 10, !(bm.testBit k && gm.testBit k) = true) :
    ∀ (ds : List (List Nat)) (k m : Nat),
      k + ds.length ≤ 10 →
      (∀ dd ∈ ds, ∀ v ∈ dd, v < 3) →
      (∀ j, m.testBit j = true → j < 3 ^ k) →
      (∀ j, (pmAux ds (3 ^ k) m).testBit j = true → j < 3 ^ (k + ds.length)) ∧
      ((pmAux ds (3 ^ k) m).testBit (spreadPrefix bm gm (k + ds.length)) = true ↔
        m.testBit (spreadPrefix bm gm k) = true ∧
        ∀ r (hr : r < ds.length), digitAt bm gm (k + r) ∈ ds[r])
  | [], k, m, _, _, hm => ⟨hm, by simp [pmAux]⟩
  | dd :: ds, k, m, hlen, hds, hm => by
    have hdd : ∀ v ∈ dd, v < 3 := hds dd (List.mem_cons_self ..)
    have hds' : ∀ d ∈ ds, ∀ v ∈ d, v < 3 := fun d hmem => hds d (List.mem_cons_of_mem dd hmem)
    obtain ⟨hb1, hb2⟩ := pmFold_spec_aux dd (3 ^ k) m 0 hdd hm (by simp)
    have hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hb1' : ∀ j, (dd.foldl (fun a v => a ||| (m <<< (v * 3 ^ k))) 0).testBit j = true →
        j < 3 ^ (k + 1) := by
      intro j hj; rw [← hpow]; exact hb1 j hj
    have hlen' : (k + 1) + ds.length ≤ 10 := by simp at hlen; omega
    obtain ⟨ih1, ih2⟩ := pmAux_spec bm gm hd ds (k + 1)
      (dd.foldl (fun a v => a ||| (m <<< (v * 3 ^ k))) 0) hlen' hds' hb1'
    have hadd : k + (dd :: ds).length = (k + 1) + ds.length := by simp; omega
    refine ⟨?_, ?_⟩
    · intro j hj
      unfold pmAux at hj
      rw [hpow] at hj
      rw [hadd]
      exact ih1 j hj
    · unfold pmAux
      rw [hpow, hadd, ih2]
      have hsp : spreadPrefix bm gm k < 3 ^ k := spreadPrefix_lt bm gm hd k (by omega)
      have hdg : digitAt bm gm k < 3 := digitAt_lt_three (hd k (by omega))
      have hstep := hb2 (spreadPrefix bm gm k) (digitAt bm gm k) hsp hdg
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hstep
      change ((dd.foldl (fun a v => a ||| (m <<< (v * 3 ^ k))) 0).testBit
          (spreadPrefix bm gm k + digitAt bm gm k * 3 ^ k) = true ∧ _) ↔ _
      rw [hstep]
      constructor
      · rintro ⟨⟨hd0, hm0⟩, hrest⟩
        refine ⟨hm0, fun r hr => ?_⟩
        cases r with
        | zero => simpa using hd0
        | succ r =>
          have h := hrest r (by simp at hr; omega)
          have hk : k + (r + 1) = k + 1 + r := by omega
          simpa [hk] using h
      · rintro ⟨hm0, hall⟩
        refine ⟨⟨?_, hm0⟩, fun r hr => ?_⟩
        · have h0 := hall 0 (Nat.zero_lt_succ ds.length)
          simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
        · have h := hall (r + 1) (by simp; omega)
          have hk : k + (r + 1) = k + 1 + r := by omega
          simpa [hk] using h

private theorem prodMask_testBit (x : Board) (hd : Rules.disjoint x = true)
    (ds : List (List Nat)) (tu : Nat) (hlen : ds.length = 10)
    (hds : ∀ dd ∈ ds, ∀ v ∈ dd, v < 3) :
    (prodMask ds tu).testBit (idx x) = true ↔
      tn x.turn = tu ∧ ∀ k (hk : k < 10), digitAt (code x.black) (code x.gray) k ∈ ds[k]'(hlen ▸ hk) := by
  have hm1 : ∀ j, (1 : Nat).testBit j = true → j < 3 ^ 0 := by
    intro j hj
    cases j with
    | zero => decide
    | succ j =>
      have h1lt : 1 < 2 ^ (j + 1) :=
        Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le j)))
      have : (1 : Nat).testBit (j + 1) = false := Nat.testBit_lt_two_pow h1lt
      rw [this] at hj; cases hj
  obtain ⟨hbnd, hpm⟩ := pmAux_spec (code x.black) (code x.gray) (disjoint_bits hd) ds 0 1
    (by omega) hds hm1
  simp only [Nat.zero_add, hlen] at hbnd hpm
  have hbase : spread (code x.black) + 2 * spread (code x.gray) < 59049 := baseIdx_lt x hd
  unfold prodMask idx key
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hbit⟩
    have hlt : spread (code x.black) + 2 * spread (code x.gray) + 59049 * tn x.turn - 59049 * tu < 59049 :=
      hbnd _ hbit
    have htu : tn x.turn = tu := by omega
    subst htu
    have hsub : spread (code x.black) + 2 * spread (code x.gray) + 59049 * tn x.turn - 59049 * tn x.turn =
        spreadPrefix (code x.black) (code x.gray) 10 := by
      rw [← spreadPrefix_ten]; omega
    rw [hsub] at hbit
    have ⟨_, hall⟩ := hpm.mp hbit
    exact ⟨rfl, fun k hk => hall k (hlen ▸ hk)⟩
  · rintro ⟨htu, hall⟩
    subst htu
    have hsub : spread (code x.black) + 2 * spread (code x.gray) + 59049 * tn x.turn - 59049 * tn x.turn =
        spreadPrefix (code x.black) (code x.gray) 10 := by
      rw [← spreadPrefix_ten]; omega
    refine ⟨by omega, ?_⟩
    rw [hsub]
    exact hpm.mpr ⟨show (1 : Nat).testBit 0 = true by decide, fun k hk => hall k (by omega)⟩

private theorem plainDigits_testBit (x : Board) (hd : Rules.disjoint x = true) (tu : Nat)
    (htu : tu < 2) (t : Tpl) (hglt : t.g < 1024) (helt : t.e < 1024) (hge : ((t.g &&& t.e) == 0) = true) :
    bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t) tu) (idx x) = true ↔
      tn x.turn = tu ∧
        (((if tu = 0 then code x.black else code x.gray) &&& t.g) == t.g) = true ∧
        ((((if tu = 0 then code x.black else code x.gray) |||
            (if tu = 0 then code x.gray else code x.black)) &&& t.e) == 0) = true := by
  let own := if tu = 0 then code x.black else code x.gray
  let opp := if tu = 0 then code x.gray else code x.black
  have hge' := (disj_mask_iff hglt helt).mp hge
  have hown_lt : own < 1024 := by dsimp [own]; split <;> exact code_lt _
  have hopp_lt : opp < 1024 := by dsimp [opp]; split <;> exact code_lt _
  have hocc_lt : (own ||| opp) < 1024 :=
    Nat.or_lt_two_pow (show own < 2 ^ 10 from hown_lt) (show opp < 2 ^ 10 from hopp_lt)
  have hlen : (plainDigits (if tu = 0 then 1 else 2) t).length = 10 := by simp [plainDigits]
  have hds : ∀ dd ∈ plainDigits (if tu = 0 then 1 else 2) t, ∀ v ∈ dd, v < 3 := by
    intro dd hdd v hv
    simp only [plainDigits, List.mem_map, List.mem_range] at hdd
    obtain ⟨k, _, rfl⟩ := hdd
    by_cases h1 : bitAt t.g k = true
    · simp [h1] at hv; subst hv; split <;> decide
    · by_cases h2 : bitAt t.e k = true
      · simp [h1, h2] at hv; omega
      · simp [h1, h2] at hv; rcases hv with rfl | rfl | rfl <;> decide
  unfold bitAt
  change (prodMask (plainDigits (if tu = 0 then 1 else 2) t) tu).testBit (idx x) = true ↔
    tn x.turn = tu ∧ ((own &&& t.g) == t.g) = true ∧ (((own ||| opp) &&& t.e) == 0) = true
  rw [prodMask_testBit x hd _ tu hlen hds, subset_mask_iff hown_lt hglt, disj_mask_iff hocc_lt helt]
  apply and_congr_right
  intro _
  have hdig : ∀ k < 10,
      (digitAt (code x.black) (code x.gray) k = (if tu = 0 then 1 else 2) ↔ own.testBit k = true) ∧
      (digitAt (code x.black) (code x.gray) k = 0 ↔ (own ||| opp).testBit k = false) := by
    intro k hk
    have hdisj := disjoint_bits hd k hk
    dsimp [own, opp]
    unfold digitAt bitNat
    rw [Nat.testBit_or]
    have htu' : tu = 0 ∨ tu = 1 := by omega
    rcases htu' with rfl | rfl <;>
      (cases hb : (code x.black).testBit k <;> cases hg : (code x.gray).testBit k <;> simp_all)
  constructor
  · intro hall
    refine ⟨fun k hk hgk => ?_, fun k hk hek => ?_⟩
    · have h := hall k hk
      simp only [plainDigits, List.getElem_map, List.getElem_range, bitAt, hgk, ↓reduceIte,
        List.mem_singleton] at h
      exact (hdig k hk).1.mp h
    · have h := hall k hk
      have hgk : t.g.testBit k = false := hge' k hk hek
      simp only [plainDigits, List.getElem_map, List.getElem_range, bitAt, hgk, hek,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact (hdig k hk).2.mp h
  · rintro ⟨hgsub, hedisj⟩ k hk
    simp only [plainDigits, List.getElem_map, List.getElem_range, bitAt]
    cases hgk : t.g.testBit k
    · cases hek : t.e.testBit k
      · have hlt3 := digitAt_lt_three (disjoint_bits hd k hk)
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        exact (hdig k hk).2.mpr (hedisj k hk hek)
    · simp only [↓reduceIte, List.mem_singleton]
      exact (hdig k hk).1.mpr (hgsub k hk hgk)

private theorem pushDigits_testBit (x : Board) (hd : Rules.disjoint x = true) (tu : Nat)
    (htu : tu < 2) (t : Tpl) (p : Push)
    (hglt : t.g < 1024) (hnlt : p.need < 1024) (hslt : p.stop < 1024)
    (hgn : ((t.g &&& p.need) == 0) = true) (hgs : ((t.g &&& p.stop) == 0) = true)
    (hns : ((p.need &&& p.stop) == 0) = true) :
    bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p) tu)
        (idx x) = true ↔
      tn x.turn = tu ∧
        (((if tu = 0 then code x.black else code x.gray) &&& t.g) == t.g) = true ∧
        (((if tu = 0 then code x.gray else code x.black) &&& p.need) == p.need) = true ∧
        ((((if tu = 0 then code x.black else code x.gray) |||
            (if tu = 0 then code x.gray else code x.black)) &&& p.stop) == 0) = true := by
  let own := if tu = 0 then code x.black else code x.gray
  let opp := if tu = 0 then code x.gray else code x.black
  have hgn' := (disj_mask_iff hglt hnlt).mp hgn
  have hgs' := (disj_mask_iff hglt hslt).mp hgs
  have hns' := (disj_mask_iff hnlt hslt).mp hns
  have hown_lt : own < 1024 := by dsimp [own]; split <;> exact code_lt _
  have hopp_lt : opp < 1024 := by dsimp [opp]; split <;> exact code_lt _
  have hocc_lt : (own ||| opp) < 1024 :=
    Nat.or_lt_two_pow (show own < 2 ^ 10 from hown_lt) (show opp < 2 ^ 10 from hopp_lt)
  have hlen : (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p).length = 10 := by
    simp [pushDigits]
  have hds : ∀ dd ∈ pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p,
      ∀ v ∈ dd, v < 3 := by
    intro dd hdd v hv
    simp only [pushDigits, List.mem_map, List.mem_range] at hdd
    obtain ⟨k, _, rfl⟩ := hdd
    by_cases h1 : bitAt t.g k = true
    · simp [h1] at hv; subst hv; split <;> decide
    · by_cases h2 : bitAt p.need k = true
      · simp [h1, h2] at hv; subst hv; split <;> decide
      · by_cases h3 : bitAt p.stop k = true
        · simp [h1, h2, h3] at hv; omega
        · simp [h1, h2, h3] at hv; rcases hv with rfl | rfl | rfl <;> decide
  unfold bitAt
  change (prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p) tu).testBit (idx x) = true ↔
    tn x.turn = tu ∧ ((own &&& t.g) == t.g) = true ∧ ((opp &&& p.need) == p.need) = true ∧
      (((own ||| opp) &&& p.stop) == 0) = true
  rw [prodMask_testBit x hd _ tu hlen hds, subset_mask_iff hown_lt hglt,
    subset_mask_iff hopp_lt hnlt, disj_mask_iff hocc_lt hslt]
  apply and_congr_right
  intro _
  have hdig : ∀ k < 10,
      (digitAt (code x.black) (code x.gray) k = (if tu = 0 then 1 else 2) ↔ own.testBit k = true) ∧
      (digitAt (code x.black) (code x.gray) k = (if tu = 0 then 2 else 1) ↔ opp.testBit k = true) ∧
      (digitAt (code x.black) (code x.gray) k = 0 ↔ (own ||| opp).testBit k = false) := by
    intro k hk
    have hdisj := disjoint_bits hd k hk
    dsimp [own, opp]
    unfold digitAt bitNat
    rw [Nat.testBit_or]
    have htu' : tu = 0 ∨ tu = 1 := by omega
    rcases htu' with rfl | rfl <;>
      (cases hb : (code x.black).testBit k <;> cases hg : (code x.gray).testBit k <;> simp_all)
  constructor
  · intro hall
    refine ⟨fun k hk hgk => ?_, fun k hk hnk => ?_, fun k hk hsk => ?_⟩
    · have h := hall k hk
      simp only [pushDigits, List.getElem_map, List.getElem_range, bitAt, hgk, ↓reduceIte,
        List.mem_singleton] at h
      exact (hdig k hk).1.mp h
    · have h := hall k hk
      have hgk : t.g.testBit k = false := hgn' k hk hnk
      simp only [pushDigits, List.getElem_map, List.getElem_range, bitAt, hgk, hnk,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact (hdig k hk).2.1.mp h
    · have h := hall k hk
      have hgk : t.g.testBit k = false := hgs' k hk hsk
      have hnk : p.need.testBit k = false := hns' k hk hsk
      simp only [pushDigits, List.getElem_map, List.getElem_range, bitAt, hgk, hnk, hsk,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact (hdig k hk).2.2.mp h
  · rintro ⟨hgsub, hnsub, hsdisj⟩ k hk
    simp only [pushDigits, List.getElem_map, List.getElem_range, bitAt]
    cases hgk : t.g.testBit k
    · cases hnk : p.need.testBit k
      · cases hsk : p.stop.testBit k
        · have hlt3 := digitAt_lt_three (disjoint_bits hd k hk)
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          omega
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
          exact (hdig k hk).2.2.mpr (hsdisj k hk hsk)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        exact (hdig k hk).2.1.mpr (hnsub k hk hnk)
    · simp only [↓reduceIte, List.mem_singleton]
      exact (hdig k hk).1.mpr (hgsub k hk hgk)

private theorem orFold_bit (L : List Combo) (acc k : Nat) :
    (L.foldl (fun (m : Nat) (c : Combo) => m ||| c.A) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ c ∈ L, bitAt c.A k = true := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, ex_cons]
    simp [bitAt, or_assoc]

private theorem noMove_testBit (x : Board) (hd : Rules.disjoint x = true) :
    noMove.testBit (idx x) = true ↔ ¬ ∃ c ∈ moveCombos, bitAt c.A (idx x) = true := by
  have hall : ALL.testBit (idx x) = true := bitAt_ALL_of_lt (idx_lt x hd)
  unfold noMove
  rw [Nat.testBit_xor, Nat.testBit_and, hall]
  have hor := orFold_bit moveCombos 0 (idx x)
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hor
  rw [← hor]
  cases (moveCombos.foldl (fun (m : Nat) (c : Combo) => m ||| c.A) 0).testBit (idx x) <;> simp

/-! ### 222-pair static geometry check and direct `applySegment` ↔ `combos` equivalence -/

private def pushList (len : Nat) (dir : Int × Int) (inline : Bool) (entering : List Cell10) :
    List Push :=
  if !inline then [] else match entering with
    | [front] => pushes len dir front
    | _ => []

private def tplOfPair (grp : Rules.Segment) (dir : Int × Int) : Option Tpl :=
  match grp.cells.mapM (fun c => Rules.neighbor c dir) with
  | none => none
  | some dest =>
    let entering := dest.filter fun c => !grp.cells.contains c
    let inline := match grp.axis with
      | some ax => dir == ax || dir == (-ax.1, -ax.2)
      | none => false
    some ⟨cmask grp.cells, cmask dest, cmask entering, pushList grp.cells.length dir inline entering⟩

private def combosForTpl (tu : Nat) (t : Tpl) : List Combo :=
  let own := if tu = 0 then 1 else 2
  let opp := if tu = 0 then 2 else 1
  let wOwn : Int := if tu = 0 then 1 else 2
  let wOpp : Int := if tu = 0 then 2 else 1
  let flip : Int := if tu = 0 then 59049 else -59049
  let dOwn : Int := (spread t.d : Int) - spread t.g
  ⟨prodMask (plainDigits own t) tu, wOwn * dOwn + flip, false⟩ ::
    t.push.map fun p =>
      ⟨prodMask (pushDigits own opp t p) tu,
        wOwn * dOwn + wOpp * ((spread p.add : Int) - spread p.rem) + flip, p.add == 0⟩

private def goodPair (grp : Rules.Segment) (dir : Int × Int) : Bool :=
  match grp.cells.mapM (fun c => Rules.neighbor c dir) with
  | none => true
  | some dest =>
    let entering := dest.filter fun c => !grp.cells.contains c
    let inline := match grp.axis with
      | some ax => dir == ax || dir == (-ax.1, -ax.2)
      | none => false
    ((cmask grp.cells &&& cmask entering) == 0) &&
    (Cell10.all.filter grp.cells.contains).length == (Cell10.all.filter dest.contains).length &&
    dest.all (fun c => grp.cells.contains c || entering.contains c) &&
    (if inline then
      match entering with
      | [front] =>
        if 2 ≤ grp.cells.length then
          !grp.cells.contains front &&
          match Rules.neighbor front dir with
          | none => true
          | some c2 =>
            !grp.cells.contains c2 && c2 != front &&
            (Rules.neighbor c2 dir == none) && (grp.cells.length == 2)
        else false
      | _ => false
    else true)

private theorem goodPairs_ok :
    Rules.segments.all (fun grp => Rules.directions.all (fun dir => goodPair grp dir)) = true := by
  decide +kernel

private theorem filter_len_replace (l : List Cell10) (p : CellSet) (rem add : List Cell10)
    (hrem : ∀ c ∈ l, rem.contains c = true → p.has c = true)
    (hadd : ∀ c ∈ l, add.contains c = true → (p.has c && !rem.contains c) = false) :
    (l.filter (Rules.replace p rem add).has).length + (l.filter rem.contains).length =
      (l.filter p.has).length + (l.filter add.contains).length := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hrem_c := hrem c (List.mem_cons_self ..)
    have hadd_c := hadd c (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hrem x (List.mem_cons_of_mem c hx))
      (fun x hx => hadd x (List.mem_cons_of_mem c hx))
    simp only [List.filter_cons, replace_has]
    cases hp : p.has c <;> cases hr : rem.contains c <;> cases ha : add.contains c <;>
      (rw [hp, hr] at hrem_c;
       rw [hp, hr, ha] at hadd_c;
       simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
        Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.length_cons];
       try (exact absurd (hrem_c rfl) (by decide));
       try (exact absurd (hadd_c rfl) (by decide));
       try omega)

private theorem count_replace (p : CellSet) (rem add : List Cell10)
    (hrem : ∀ c, rem.contains c = true → p.has c = true)
    (hadd : ∀ c, add.contains c = true → (p.has c && !rem.contains c) = false) :
    Rules.count (Rules.replace p rem add) + (Cell10.all.filter rem.contains).length =
      Rules.count p + (Cell10.all.filter add.contains).length :=
  filter_len_replace Cell10.all p rem add (fun c _ => hrem c) (fun c _ => hadd c)

private theorem filter_singleton_len (c : Cell10) :
    (Cell10.all.filter [c].contains).length = 1 := by cases c <;> decide

private theorem all_has_iff_mask (s : CellSet) (l : List Cell10) :
    l.all s.has = true ↔ ((code s &&& cmask l) == cmask l) = true := by
  rw [subset_mask_iff (code_lt s) (cmask_lt l), List.all_eq_true]
  constructor
  · intro hall k hk hbit
    rw [← cidx_cellOfNat hk, code_testBit_cidx]
    rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hbit
    exact hall (cellOfNat k) (List.contains_iff_mem.mp hbit)
  · intro hbit c hc
    rw [← code_testBit_cidx]
    exact hbit (cidx c) (cidx_lt c) (by rw [cmask_testBit_cidx]; exact List.contains_iff_mem.mpr hc)

private theorem any_has_false_iff_mask (s : CellSet) (l : List Cell10) :
    l.any s.has = false ↔ ((code s &&& cmask l) == 0) = true := by
  rw [disj_mask_iff (code_lt s) (cmask_lt l)]
  constructor
  · intro hany k hk hbit
    rw [← cidx_cellOfNat hk, code_testBit_cidx]
    rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hbit
    have hmem := List.contains_iff_mem.mp hbit
    cases hs : s.has (cellOfNat k)
    · rfl
    · have : l.any s.has = true := List.any_eq_true.mpr ⟨cellOfNat k, hmem, hs⟩
      rw [hany] at this; cases this
  · intro hbit
    cases hany : l.any s.has
    · rfl
    · obtain ⟨c, hc, hs⟩ := List.any_eq_true.mp hany
      have hf := hbit (cidx c) (cidx_lt c) (by rw [cmask_testBit_cidx]; exact List.contains_iff_mem.mpr hc)
      rw [code_testBit_cidx, hs] at hf
      cases hf

private theorem disj_occ_iff (p w : CellSet) (l : List Cell10) :
    (((code p ||| code w) &&& cmask l) == 0) = true ↔
      l.any p.has = false ∧ l.any w.has = false := by
  have hor_lt : (code p ||| code w) < 1024 :=
    Nat.or_lt_two_pow (show code p < 2 ^ 10 from code_lt p) (show code w < 2 ^ 10 from code_lt w)
  rw [any_has_false_iff_mask, any_has_false_iff_mask,
    disj_mask_iff hor_lt (cmask_lt l),
    disj_mask_iff (code_lt p) (cmask_lt l), disj_mask_iff (code_lt w) (cmask_lt l)]
  constructor
  · intro h
    refine ⟨fun k hk hb => ?_, fun k hk hb => ?_⟩
    · have := h k hk hb; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
    · have := h k hk hb; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2
  · rintro ⟨hp, hw⟩ k hk hb
    rw [Nat.testBit_or, hp k hk hb, hw k hk hb]; rfl

private theorem own_code (x : Board) :
    code (Rules.own x) = if tn x.turn = 0 then code x.black else code x.gray := by
  cases hx : x.turn <;> simp [Rules.own, tn, hx]

private theorem opp_code (x : Board) :
    code (Rules.opponent x) = if tn x.turn = 0 then code x.gray else code x.black := by
  cases hx : x.turn <;> simp [Rules.opponent, tn, hx]

private theorem cmask_disj_of_not_contains {l : List Cell10} {c : Cell10}
    (h : l.contains c = false) : ((cmask l &&& cmask [c]) == 0) = true := by
  rw [disj_mask_iff (cmask_lt l) (cmask_lt [c])]
  intro k hk hb
  rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hb ⊢
  have hEq : cellOfNat k = c := by simpa using hb
  rw [hEq, h]

private theorem toNat_eq_of_int_eq {a : Nat} {b : Int} (h : (a : Int) = b) :
    0 ≤ b ∧ b.toNat = a := by omega

private theorem eq_of_toNat_int_eq {a j : Nat} {b : Int} (h : (a : Int) = b) (hj : b.toNat = j) :
    a = j := by omega

private theorem applySegment_iff_tpl (x : Board) (hl : Rules.liveBoard x = true)
    (grp : Rules.Segment) (dir : Int × Int) (hgood : goodPair grp dir = true) :
    let tu := tn x.turn
    match Rules.applySegment x grp dir, tplOfPair grp dir with
    | none, none => True
    | none, some t =>
      ∀ c ∈ combosForTpl tu t, bitAt c.A (idx x) = false
    | some (b', g'), some t =>
      let y : Board := ⟨b', g', x.turn.other⟩
      Rules.validBoard y = true ∧
      (∃ c ∈ combosForTpl tu t, bitAt c.A (idx x) = true) ∧
      (∀ j, (Rules.boardWinner y = none ∧ idx y = j) ↔ ∃ c ∈ combosForTpl tu t, Hit (idx x) j c) ∧
      (Rules.boardWinner y ≠ none ↔ ∃ c ∈ combosForTpl tu t, Ej (idx x) c) ∧
      (Rules.boardWinner y = none → idx y < 118098)
    | some _, none => False := by
  intro tu
  have hl' := hl
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨hd, hcb⟩, hcg⟩ := hl'
  have htu : tu < 2 := by unfold tu tn; cases x.turn <;> decide
  have hown_cnt : Rules.count (Rules.own x) = 3 := by cases hx : x.turn <;> simp [Rules.own, hx, hcb, hcg]
  have hopp_cnt : Rules.count (Rules.opponent x) = 3 := by cases hx : x.turn <;> simp [Rules.opponent, hx, hcb, hcg]
  have hdisj_pw : ∀ c, !((Rules.own x).has c && (Rules.opponent x).has c) = true := by
    intro c
    have h := List.all_eq_true.mp hd c (by cases c <;> decide)
    cases hx : x.turn
    · simpa [Rules.own, Rules.opponent, hx] using h
    · simpa [Rules.own, Rules.opponent, hx, Bool.and_comm] using h
  have hown_eq : (if tu = 0 then code x.black else code x.gray) = code (Rules.own x) := (own_code x).symm
  have hopp_eq : (if tu = 0 then code x.gray else code x.black) = code (Rules.opponent x) := (opp_code x).symm
  unfold Rules.applySegment tplOfPair goodPair at *
  cases hmap : grp.cells.mapM (fun c => Rules.neighbor c dir) with
  | none => simp
  | some dest =>
    simp only [hmap] at hgood ⊢
    generalize hentering : (dest.filter fun c => !grp.cells.contains c) = entering at hgood ⊢
    generalize hinline : (match grp.axis with
      | some ax => dir == ax || dir == (-ax.1, -ax.2)
      | none => false) = inline at hgood ⊢
    let t0 : Tpl := ⟨cmask grp.cells, cmask dest, cmask entering,
      pushList grp.cells.length dir inline entering⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hgood
    obtain ⟨⟨⟨hge_disj, hlenEq⟩, hdestCov⟩, hinlineOk⟩ := hgood
    have hge_disj' : ((cmask grp.cells &&& cmask entering) == 0) = true := beq_iff_eq.mpr hge_disj
    have hdestCov' : ∀ c, dest.contains c = true →
        grp.cells.contains c = true ∨ entering.contains c = true := by
      intro c hc
      have h := List.all_eq_true.mp hdestCov c (List.contains_iff_mem.mp hc)
      simpa [Bool.or_eq_true] using h
    have hplain_bit : bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t0) tu) (idx x) = true ↔
        grp.cells.all (Rules.own x).has = true ∧ entering.any (Rules.own x).has = false ∧
          entering.any (Rules.opponent x).has = false := by
      rw [plainDigits_testBit x hd tu htu t0 (cmask_lt _) (cmask_lt _) hge_disj']
      simp only [t0, tu, true_and, hown_eq, hopp_eq, ← all_has_iff_mask, disj_occ_iff]
    have hspread_own : grp.cells.all (Rules.own x).has = true → entering.any (Rules.own x).has = false →
        (spread (code (Rules.replace (Rules.own x) grp.cells dest)) : Int) =
          (spread (code (Rules.own x)) : Int) + ((spread (cmask dest) : Int) - spread (cmask grp.cells)) := by
      intro hallp hentp'
      rw [code_replace]
      apply spread_replace_int
      · intro k hk hb
        rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hb
        rw [← cidx_cellOfNat hk, code_testBit_cidx]
        exact List.all_eq_true.mp hallp _ (List.contains_iff_mem.mp hb)
      · intro k hk hb
        have hck := cidx_cellOfNat hk
        rw [← hck, cmask_testBit_cidx] at hb
        rw [← hck, code_testBit_cidx, cmask_testBit_cidx]
        rcases hdestCov' _ hb with hg | he
        · rw [hg]; simp
        · have hp0 : (Rules.own x).has (cellOfNat k) = false := by
            cases h : (Rules.own x).has (cellOfNat k)
            · rfl
            · have : entering.any (Rules.own x).has = true :=
                List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp he, h⟩
              rw [hentp'] at this; cases this
          rw [hp0]; rfl
    have hpush_empty_of_not_inline : inline = false → t0.push = [] := by
      intro h; simp [t0, pushList, h]
    have hpush_fire_imp : ∀ p ∈ t0.push,
        bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t0 p) tu)
          (idx x) = true →
        grp.cells.all (Rules.own x).has = true ∧ entering.any (Rules.opponent x).has = true ∧
          entering.any (Rules.own x).has = false := by
      intro p hp hpa
      cases hlin : inline
      · simp only [t0, pushList, hlin, Bool.not_false, ↓reduceIte, List.not_mem_nil] at hp
      · rw [hlin] at hinlineOk
        simp only [t0, pushList, hlin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hent : entering with
        | nil => rw [hent] at hinlineOk; simp at hinlineOk
        | cons front rest =>
          cases rest with
          | cons _ _ => rw [hent] at hinlineOk; simp at hinlineOk
          | nil =>
            rw [hent] at hinlineOk hp
            by_cases hlen2 : 2 ≤ grp.cells.length
            · simp only [hlen2, ↓reduceIte, Bool.and_eq_true] at hinlineOk
              obtain ⟨hfg, hr2ok⟩ := hinlineOk
              have hfg' : grp.cells.contains front = false := by simpa using hfg
              have hpushes : pushes grp.cells.length dir front =
                  [⟨cmask [front], omask (Rules.neighbor front dir),
                    cmask [front], omask (Rules.neighbor front dir)⟩] := by
                cases hr2 : Rules.neighbor front dir with
                | none => simp [pushes, hlen2, hr2]
                | some c2 =>
                  rw [hr2] at hr2ok
                  simp only [Bool.and_eq_true, beq_iff_eq] at hr2ok
                  have hne3 : grp.cells.length ≠ 3 := by omega
                  simp [pushes, hlen2, hr2, hne3]
              dsimp only at hp
              rw [hpushes, List.mem_singleton] at hp; subst hp
              have hslt : omask (Rules.neighbor front dir) < 1024 := by
                cases Rules.neighbor front dir <;> simp [omask, cmask_lt]
              have hgn : ((cmask grp.cells &&& cmask [front]) == 0) = true :=
                cmask_disj_of_not_contains hfg'
              have hgs : ((cmask grp.cells &&& omask (Rules.neighbor front dir)) == 0) = true := by
                cases hr2 : Rules.neighbor front dir with
                | none => simp [omask]
                | some c2 =>
                  rw [hr2] at hr2ok
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr2ok
                  exact cmask_disj_of_not_contains hr2ok.1.1.1
              have hns : ((cmask [front] &&& omask (Rules.neighbor front dir)) == 0) = true := by
                cases hr2 : Rules.neighbor front dir with
                | none => simp [omask]
                | some c2 =>
                  rw [hr2] at hr2ok
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hr2ok
                  exact cmask_disj_of_not_contains (by simp [hr2ok.1.1.2])
              have hpu := (pushDigits_testBit x hd tu htu t0 _ (cmask_lt _) (cmask_lt _)
                hslt hgn hgs hns).mp hpa
              have hga : grp.cells.all (Rules.own x).has = true := by
                have := hpu.2.1; rw [hown_eq, ← all_has_iff_mask] at this; exact this
              have hfw : (Rules.opponent x).has front = true := by
                have := hpu.2.2.1; rw [hopp_eq, ← all_has_iff_mask] at this; simpa using this
              have hfp : (Rules.own x).has front = false := by
                have h := hdisj_pw front; rw [hfw] at h; simpa using h
              exact ⟨hga, by simp [hfw], by simp [hfp]⟩
            · simp [hlen2] at hinlineOk
    by_cases hallp : grp.cells.all (Rules.own x).has = true
    · simp only [hallp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
      simp only [hentering]
      by_cases hentp : entering.any (Rules.own x).has = true
      · simp only [hentp, ↓reduceIte]
        intro c hc
        cases hca : bitAt c.A (idx x)
        · rfl
        · simp only [combosForTpl, List.mem_cons, List.mem_map] at hc
          rcases hc with rfl | ⟨p, hp, rfl⟩
          · have hpl := hplain_bit.mp hca
            rw [hentp] at hpl; cases hpl.2.1
          · have hpi := hpush_fire_imp p hp hca
            rw [hentp] at hpi; cases hpi.2.2
      · have hentp' : entering.any (Rules.own x).has = false := by
          cases h : entering.any (Rules.own x).has <;> simp_all
        simp only [hentp', Bool.false_eq_true, ↓reduceIte]
        have hown'_cnt : Rules.count (Rules.replace (Rules.own x) grp.cells dest) = 3 := by
          have hcr := count_replace (Rules.own x) grp.cells dest
            (fun c hc => List.all_eq_true.mp hallp c (List.contains_iff_mem.mp hc))
            (fun c hc => by
              rcases hdestCov' c hc with hg | he
              · rw [hg]; simp
              · have hp0 : (Rules.own x).has c = false := by
                  cases h : (Rules.own x).has c
                  · rfl
                  · have : entering.any (Rules.own x).has = true :=
                      List.any_eq_true.mpr ⟨c, List.contains_iff_mem.mp he, h⟩
                    rw [hentp'] at this; cases this
                rw [hp0]; rfl)
          omega
        have hidx_step : ∀ (w' : CellSet) (dOpp : Int),
            (spread (code w') : Int) = (spread (code (Rules.opponent x)) : Int) + dOpp →
            (idx ⟨(if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, w')
                   else (w', Rules.replace (Rules.own x) grp.cells dest)).1,
                  (if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, w')
                   else (w', Rules.replace (Rules.own x) grp.cells dest)).2,
                  x.turn.other⟩ : Int) =
              (idx x : Int) + (if tu = 0 then (1 : Int) else 2) *
                ((spread (cmask dest) : Int) - spread (cmask grp.cells)) +
                (if tu = 0 then (2 : Int) else 1) * dOpp +
                (if tu = 0 then (59049 : Int) else -59049) := by
          intro w' dOpp hdw
          have hdo := hspread_own hallp hentp'
          cases hx : x.turn
          · simp only [idx, key, tu, tn, hx, Rules.own, Rules.opponent, Player.other,
              beq_self_eq_true, ↓reduceIte] at hdo hdw ⊢
            change (spread (code (Rules.replace x.black grp.cells dest)) + 2 * spread (code w') + 59049 * 1 : Int) =
              (spread (code x.black) + 2 * spread (code x.gray) + 59049 * 0 : Int) +
              1 * ((spread (cmask dest) : Int) - spread (cmask grp.cells)) + 2 * dOpp + 59049
            omega
          · simp [idx, key, tu, tn, hx, Rules.own, Rules.opponent, Player.other] at hdo hdw ⊢
            omega
        by_cases hentw : entering.any (Rules.opponent x).has = false
        · simp only [hentw, Bool.not_false, ↓reduceIte]
          have hdisj' : Rules.disjoint
              ⟨(if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).1,
               (if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).2,
               x.turn.other⟩ = true := by
            apply List.all_eq_true.mpr
            intro c _
            have hpw : !((Rules.replace (Rules.own x) grp.cells dest).has c &&
                (Rules.opponent x).has c) = true := by
              rw [replace_has]
              cases hw : (Rules.opponent x).has c
              · simp
              · have hp0 : (Rules.own x).has c = false := by
                  have h := hdisj_pw c; rw [hw] at h; simpa using h
                have hd0 : dest.contains c = false := by
                  cases hdc : dest.contains c
                  · rfl
                  · rcases hdestCov' c hdc with hgc | hec
                    · have := List.all_eq_true.mp hallp c (List.contains_iff_mem.mp hgc)
                      rw [hp0] at this; cases this
                    · have : entering.any (Rules.opponent x).has = true :=
                        List.any_eq_true.mpr ⟨c, List.contains_iff_mem.mp hec, hw⟩
                      rw [hentw] at this; cases this
                rw [hp0, hd0]; rfl
            cases hx : x.turn
            · simpa [hx] using hpw
            · simpa [hx, Bool.and_comm] using hpw
          have hlive' : Rules.liveBoard
              ⟨(if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).1,
               (if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).2,
               x.turn.other⟩ = true := by
            cases hx : x.turn <;>
              simp [Rules.liveBoard, hx, hown'_cnt, hopp_cnt] at hdisj' ⊢ <;> exact hdisj'
          have hwin0 := Rules.live_board_no_winner _ hlive'
          have hplain_on : bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t0) tu) (idx x) = true :=
            hplain_bit.mpr ⟨hallp, hentp', hentw⟩
          have hno_push_fire : ∀ p ∈ t0.push,
              bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t0 p) tu)
                (idx x) = false := by
            intro p hp
            cases hpa : bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t0 p) tu) (idx x)
            · rfl
            · have hpi := hpush_fire_imp p hp hpa
              rw [hentw] at hpi; cases hpi.2.1
          have hidx_eq : (idx ⟨(if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).1,
               (if x.turn == .first then (Rules.replace (Rules.own x) grp.cells dest, Rules.opponent x)
                else (Rules.opponent x, Rules.replace (Rules.own x) grp.cells dest)).2,
               x.turn.other⟩ : Int) =
              (idx x : Int) +
                ((if tu = 0 then (1 : Int) else 2) * ((spread t0.d : Int) - spread t0.g) +
                 (if tu = 0 then (59049 : Int) else -59049)) := by
            have h := hidx_step (Rules.opponent x) 0 (by omega)
            dsimp only [t0]
            rw [Int.mul_zero, Int.add_zero, Int.add_assoc] at h
            exact h
          have ⟨hidx_ge, hidx_toNat⟩ := toNat_eq_of_int_eq hidx_eq
          refine ⟨by unfold Rules.validBoard; rw [hlive']; rfl,
            ⟨_, List.mem_cons_self .., hplain_on⟩, ?_, ?_, fun _ => idx_lt _ hdisj'⟩
          · intro j
            simp only [hwin0, true_and]
            constructor
            · rintro rfl
              exact ⟨_, List.mem_cons_self .., hplain_on, rfl, hidx_ge, hidx_toNat⟩
            · rintro ⟨c, hc, ha, _, _, htgt⟩
              simp only [combosForTpl, List.mem_cons, List.mem_map] at hc
              rcases hc with rfl | ⟨p, hp, rfl⟩
              · exact eq_of_toNat_int_eq hidx_eq htgt
              · rw [hno_push_fire p hp] at ha; cases ha
          · simp only [hwin0, ne_eq, not_true_eq_false, false_iff]
            rintro ⟨c, hc, ha, hej⟩
            simp only [combosForTpl, List.mem_cons, List.mem_map] at hc
            rcases hc with rfl | ⟨p, hp, rfl⟩
            · cases hej
            · rw [hno_push_fire p hp] at ha; cases ha
        · have hentw' : entering.any (Rules.opponent x).has = true := by
            cases h : entering.any (Rules.opponent x).has <;> simp_all
          simp only [hentw', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hplain_off : bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t0) tu) (idx x) = false := by
            cases h : bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t0) tu) (idx x)
            · rfl
            · have := hplain_bit.mp h; rw [hentw'] at this; cases this.2.2
          cases hax : grp.axis with
          | none =>
            have hlin : inline = false := by rw [← hinline, hax]
            intro c hc
            simp only [combosForTpl, pushList, hlin, Bool.not_false, ↓reduceIte,
              List.map_nil, List.mem_singleton] at hc
            subst hc; exact hplain_off
          | some ax =>
            by_cases hdir : (dir == ax || dir == (-ax.1, -ax.2)) = true
            · have hlin : inline = true := by rw [← hinline, hax]; exact hdir
              rw [hlin] at hinlineOk
              simp only [hdir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hent : entering with
              | nil => simp [hent] at hinlineOk
              | cons front rest =>
                cases rest with
                | cons _ _ => simp [hent] at hinlineOk
                | nil =>
                  simp only [hent] at hentp' hentw' hinlineOk ⊢
                  have hfw : (Rules.opponent x).has front = true := by simpa using hentw'
                  have hfp : (Rules.own x).has front = false := by simpa using hentp'
                  by_cases hlen2 : 2 ≤ grp.cells.length
                  · simp only [hlen2, ↓reduceIte, Bool.and_eq_true] at hinlineOk
                    obtain ⟨hfg, hr2ok⟩ := hinlineOk
                    have hfg' : grp.cells.contains front = false := by simpa using hfg
                    have hpushes : pushList grp.cells.length dir inline [front] =
                        [⟨cmask [front], omask (Rules.neighbor front dir),
                          cmask [front], omask (Rules.neighbor front dir)⟩] := by
                      cases hr2 : Rules.neighbor front dir with
                      | none => simp [pushList, hlin, pushes, hlen2, hr2]
                      | some c2 =>
                        rw [hr2] at hr2ok
                        simp only [Bool.and_eq_true, beq_iff_eq] at hr2ok
                        have hne3 : grp.cells.length ≠ 3 := by omega
                        simp [pushList, hlin, pushes, hlen2, hr2, hne3]
                    have hslt : omask (Rules.neighbor front dir) < 1024 := by
                      cases Rules.neighbor front dir <;> simp [omask, cmask_lt]
                    have hgn : ((cmask grp.cells &&& cmask [front]) == 0) = true :=
                      cmask_disj_of_not_contains hfg'
                    have hgs : ((cmask grp.cells &&& omask (Rules.neighbor front dir)) == 0) = true := by
                      cases hr2 : Rules.neighbor front dir with
                      | none => simp [omask]
                      | some c2 =>
                        rw [hr2] at hr2ok
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr2ok
                        exact cmask_disj_of_not_contains hr2ok.1.1.1
                    have hns : ((cmask [front] &&& omask (Rules.neighbor front dir)) == 0) = true := by
                      cases hr2 : Rules.neighbor front dir with
                      | none => simp [omask]
                      | some c2 =>
                        rw [hr2] at hr2ok
                        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hr2ok
                        exact cmask_disj_of_not_contains (by simp [hr2ok.1.1.2])
                    let p0 : Push := ⟨cmask [front], omask (Rules.neighbor front dir),
                      cmask [front], omask (Rules.neighbor front dir)⟩
                    let t1 : Tpl := ⟨cmask grp.cells, cmask dest, cmask [front],
                      pushList grp.cells.length dir inline [front]⟩
                    have ht1_eq : t1 = t0 := by simp [t1, t0, hent]
                    have hplain_off1 : bitAt (prodMask (plainDigits (if tu = 0 then 1 else 2) t1) tu) (idx x) = false := by
                      rw [ht1_eq]; exact hplain_off
                    have hpush_bit : bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2)
                        (if tu = 0 then 2 else 1) t1 p0) tu) (idx x) = true ↔
                        (((code (Rules.own x) ||| code (Rules.opponent x)) &&&
                          omask (Rules.neighbor front dir)) == 0) = true := by
                      rw [pushDigits_testBit x hd tu htu t1 p0 (cmask_lt _) (cmask_lt _) hslt hgn hgs hns]
                      have hfm : ([front].all (Rules.opponent x).has) = true := by simp [hfw]
                      simp only [t1, p0, tu, true_and, hown_eq, hopp_eq, ← all_has_iff_mask, hallp, hfm]
                    have hscan_none : ∀ (n : Nat),
                        Rules.scan (Rules.opponent x) dir (n + 1) none = some ([], none) :=
                      fun _ => rfl
                    have hscan_some : ∀ (n : Nat) (c : Cell10),
                        Rules.scan (Rules.opponent x) dir (n + 1) (some c) =
                          if (Rules.opponent x).has c then
                            (Rules.scan (Rules.opponent x) dir n (Rules.neighbor c dir)).map
                              fun (xs, last) => (c :: xs, last)
                          else some ([], some c) :=
                      fun _ _ => rfl
                    cases hr2 : Rules.neighbor front dir with
                    | none =>
                      have hscan : Rules.scan (Rules.opponent x) dir 10 (some front) = some ([front], none) := by
                        rw [hscan_some 9 front, hfw, hr2, hscan_none 8]
                        simp only [↓reduceIte, Option.map_some]
                      have hltlen : ¬ (1 ≥ grp.cells.length) := by omega
                      simp only [hscan, List.isEmpty_cons, List.length_cons, List.length_nil,
                        Bool.false_or, decide_eq_true_eq, hltlen, ↓reduceIte, Option.any_none,
                        List.filterMap_cons, hr2, List.filterMap_nil]
                      have hw'_cnt : Rules.count (Rules.replace (Rules.opponent x) [front] []) = 2 := by
                        have hcr := count_replace (Rules.opponent x) [front] []
                          (fun c hc => by
                            have : c = front := by simpa using hc
                            subst this; exact hfw)
                          (fun _ hc => by simp at hc)
                        have hf1 := filter_singleton_len front
                        have hnil : (Cell10.all.filter ([] : List Cell10).contains).length = 0 := by decide
                        omega
                      have hdisj' : Rules.disjoint
                          ⟨(if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).1,
                           (if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).2,
                           x.turn.other⟩ = true := by
                        apply List.all_eq_true.mpr
                        intro c _
                        have hpw : !((Rules.replace (Rules.own x) grp.cells dest).has c &&
                            (Rules.replace (Rules.opponent x) [front] []).has c) = true := by
                          rw [replace_has, replace_has]
                          by_cases hcf : c = front
                          · rw [hcf]; simp
                          · cases hw : (Rules.opponent x).has c
                            · simp
                            · have hp0 : (Rules.own x).has c = false := by
                                have h := hdisj_pw c; rw [hw] at h; simpa using h
                              have hd0 : dest.contains c = false := by
                                cases hdc : dest.contains c
                                · rfl
                                · rcases hdestCov' c hdc with hgc | hec
                                  · have := List.all_eq_true.mp hallp c (List.contains_iff_mem.mp hgc)
                                    rw [hp0] at this; cases this
                                  · rw [hent] at hec; simp [hcf] at hec
                              rw [hp0, hd0]; rfl
                        cases hx : x.turn
                        · simpa [hx] using hpw
                        · simpa [hx, Bool.and_comm] using hpw
                      have hval' : Rules.validBoard
                          ⟨(if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).1,
                           (if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).2,
                           x.turn.other⟩ = true := by
                        cases hx : x.turn <;>
                          simp [Rules.validBoard, hx, Player.other, hown'_cnt, hw'_cnt] at hdisj' ⊢ <;>
                          exact Or.inr hdisj'
                      have hwin' : Rules.boardWinner
                          ⟨(if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).1,
                           (if x.turn == .first
                              then (Rules.replace (Rules.own x) grp.cells dest,
                                    Rules.replace (Rules.opponent x) [front] [])
                              else (Rules.replace (Rules.opponent x) [front] [],
                                    Rules.replace (Rules.own x) grp.cells dest)).2,
                           x.turn.other⟩ ≠ none := by
                        cases hx : x.turn <;> simp [Rules.boardWinner, hown'_cnt, hw'_cnt]
                      have hpush_on : bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2)
                          (if tu = 0 then 2 else 1) t1 p0) tu) (idx x) = true := by
                        rw [hpush_bit, hr2]; simp [omask]
                      have hcomb_eq : combosForTpl tu t1 =
                          [⟨prodMask (plainDigits (if tu = 0 then 1 else 2) t1) tu,
                              (if tu = 0 then (1 : Int) else 2) * ((spread t1.d : Int) - spread t1.g) +
                                (if tu = 0 then 59049 else -59049), false⟩,
                           ⟨prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t1 p0) tu,
                              (if tu = 0 then (1 : Int) else 2) * ((spread t1.d : Int) - spread t1.g) +
                                (if tu = 0 then (2 : Int) else 1) * ((spread p0.add : Int) - spread p0.rem) +
                                (if tu = 0 then 59049 else -59049), true⟩] := by
                        simp [combosForTpl, t1, hpushes, p0, hr2, omask]
                      refine ⟨hval', ?_, ?_, ?_, fun h => absurd h hwin'⟩
                      · change ∃ c ∈ combosForTpl tu t1, bitAt c.A (idx x) = true
                        rw [hcomb_eq]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpush_on⟩
                      · intro j
                        rw [show combosForTpl tu ⟨cmask grp.cells, cmask dest, cmask [front],
                            pushList grp.cells.length dir inline [front]⟩ = combosForTpl tu t1 from rfl,
                          hcomb_eq]
                        constructor
                        · rintro ⟨hw, _⟩; exact absurd hw hwin'
                        · rintro ⟨c, hc, ha, hej, _⟩
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                          rcases hc with rfl | rfl
                          · rw [hplain_off1] at ha; cases ha
                          · cases hej
                      · rw [show combosForTpl tu ⟨cmask grp.cells, cmask dest, cmask [front],
                            pushList grp.cells.length dir inline [front]⟩ = combosForTpl tu t1 from rfl,
                          hcomb_eq]
                        exact ⟨fun _ => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpush_on, rfl⟩,
                          fun _ => hwin'⟩
                    | some c2 =>
                      simp only [hr2, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
                        beq_iff_eq] at hr2ok
                      obtain ⟨⟨⟨hc2_not_g, hc2_ne_f⟩, hr3⟩, hlen_eq2⟩ := hr2ok
                      have hcm2_ne0 : (cmask [c2] == 0) = false := by cases c2 <;> decide
                      have hcomb_eq : combosForTpl tu t1 =
                          [⟨prodMask (plainDigits (if tu = 0 then 1 else 2) t1) tu,
                              (if tu = 0 then (1 : Int) else 2) * ((spread t1.d : Int) - spread t1.g) +
                                (if tu = 0 then 59049 else -59049), false⟩,
                           ⟨prodMask (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t1 p0) tu,
                              (if tu = 0 then (1 : Int) else 2) * ((spread t1.d : Int) - spread t1.g) +
                                (if tu = 0 then (2 : Int) else 1) * ((spread p0.add : Int) - spread p0.rem) +
                                (if tu = 0 then 59049 else -59049), false⟩] := by
                        simp [combosForTpl, t1, hpushes, p0, hr2, omask, hcm2_ne0]
                      by_cases hc2w : (Rules.opponent x).has c2 = true
                      · have hscan : Rules.scan (Rules.opponent x) dir 10 (some front) =
                            some ([front, c2], none) := by
                          rw [hscan_some 9 front, hfw, hr2, hscan_some 8 c2, hc2w, hr3, hscan_none 7]
                          simp only [↓reduceIte, Option.map_some]
                        simp only [hscan, List.isEmpty_cons, List.length_cons, List.length_nil,
                          Bool.false_or, hlen_eq2, Nat.le_refl, decide_true, ↓reduceIte]
                        intro c hc
                        have hc' : c ∈ combosForTpl tu t1 := by simpa [t1, hlen_eq2] using hc
                        rw [hcomb_eq] at hc'
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
                        rcases hc' with rfl | rfl
                        · exact hplain_off1
                        · cases hpa : bitAt _ (idx x)
                          · rfl
                          · rw [hpush_bit, hr2, omask, disj_occ_iff] at hpa
                            simp [hc2w] at hpa
                      · have hc2w' : (Rules.opponent x).has c2 = false := by
                          cases h : (Rules.opponent x).has c2 <;> simp_all
                        have hscan : Rules.scan (Rules.opponent x) dir 10 (some front) =
                            some ([front], some c2) := by
                          rw [hscan_some 9 front, hfw, hr2, hscan_some 8 c2, hc2w']
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
                        have hltlen : ¬ (1 ≥ grp.cells.length) := by omega
                        simp only [hscan, List.isEmpty_cons, List.length_cons, List.length_nil,
                          Bool.false_or, decide_eq_true_eq, hltlen, ↓reduceIte, Option.any_some]
                        by_cases hc2p : (Rules.own x).has c2 = true
                        · simp only [hc2p, ↓reduceIte]
                          intro c hc
                          change c ∈ combosForTpl tu t1 at hc
                          rw [hcomb_eq] at hc
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                          rcases hc with rfl | rfl
                          · exact hplain_off1
                          · cases hpa : bitAt _ (idx x)
                            · rfl
                            · rw [hpush_bit, hr2, omask, disj_occ_iff] at hpa
                              simp [hc2p] at hpa
                        · have hc2p' : (Rules.own x).has c2 = false := by
                            cases h : (Rules.own x).has c2 <;> simp_all
                          simp only [hc2p', Bool.false_eq_true, ↓reduceIte,
                            List.filterMap_cons, hr2, List.filterMap_nil]
                          have hw'_cnt : Rules.count (Rules.replace (Rules.opponent x) [front] [c2]) = 3 := by
                            have hcr := count_replace (Rules.opponent x) [front] [c2]
                              (fun c hc => by
                                have : c = front := by simpa using hc
                                subst this; exact hfw)
                              (fun c hc => by
                                have : c = c2 := by simpa using hc
                                subst this; simp [hc2w'])
                            have hf1 := filter_singleton_len front
                            have hc1 := filter_singleton_len c2
                            omega
                          have hdisj' : Rules.disjoint
                              ⟨(if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).1,
                               (if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).2,
                               x.turn.other⟩ = true := by
                            apply List.all_eq_true.mpr
                            intro c _
                            have hpw : !((Rules.replace (Rules.own x) grp.cells dest).has c &&
                                (Rules.replace (Rules.opponent x) [front] [c2]).has c) = true := by
                              rw [replace_has, replace_has]
                              by_cases hcf : c = front
                              · rw [hcf]
                                have hnc2 : ([c2].contains front) = false := by simp [Ne.symm hc2_ne_f]
                                rw [hnc2]; simp
                              · by_cases hcc2 : c = c2
                                · rw [hcc2]
                                  have hd0 : dest.contains c2 = false := by
                                    cases hdc : dest.contains c2
                                    · rfl
                                    · rcases hdestCov' c2 hdc with hgc | hec
                                      · rw [hc2_not_g] at hgc; cases hgc
                                      · rw [hent] at hec; simp [hc2_ne_f] at hec
                                  rw [hc2p', hd0]; rfl
                                · have hnc2 : ([c2].contains c) = false := by simp [hcc2]
                                  cases hw : (Rules.opponent x).has c
                                  · rw [hnc2]; simp
                                  · have hp0 : (Rules.own x).has c = false := by
                                      have h := hdisj_pw c; rw [hw] at h; simpa using h
                                    have hd0 : dest.contains c = false := by
                                      cases hdc : dest.contains c
                                      · rfl
                                      · rcases hdestCov' c hdc with hgc | hec
                                        · have := List.all_eq_true.mp hallp c (List.contains_iff_mem.mp hgc)
                                          rw [hp0] at this; cases this
                                        · rw [hent] at hec; simp [hcf] at hec
                                    rw [hp0, hd0]; rfl
                            cases hx : x.turn
                            · simpa [hx] using hpw
                            · simpa [hx, Bool.and_comm] using hpw
                          have hlive' : Rules.liveBoard
                              ⟨(if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).1,
                               (if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).2,
                               x.turn.other⟩ = true := by
                            cases hx : x.turn <;>
                              simp [Rules.liveBoard, hx, hown'_cnt, hw'_cnt] at hdisj' ⊢ <;> exact hdisj'
                          have hwin0 := Rules.live_board_no_winner _ hlive'
                          have hpush_on : bitAt (prodMask (pushDigits (if tu = 0 then 1 else 2)
                              (if tu = 0 then 2 else 1) t1 p0) tu) (idx x) = true := by
                            rw [hpush_bit, hr2, omask, disj_occ_iff]
                            simp [hc2p', hc2w']
                          have hspread_w : (spread (code (Rules.replace (Rules.opponent x) [front] [c2])) : Int) =
                              (spread (code (Rules.opponent x)) : Int) +
                                ((spread (cmask [c2]) : Int) - spread (cmask [front])) := by
                            rw [code_replace]
                            apply spread_replace_int
                            · intro k hk hb
                              rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hb
                              rw [← cidx_cellOfNat hk, code_testBit_cidx]
                              have : cellOfNat k = front := by simpa using hb
                              rw [this, hfw]
                            · intro k hk hb
                              rw [← cidx_cellOfNat hk, cmask_testBit_cidx] at hb
                              rw [← cidx_cellOfNat hk, code_testBit_cidx, cmask_testBit_cidx]
                              have : cellOfNat k = c2 := by simpa using hb
                              rw [this, hc2w']; rfl
                          have hidx_eq : (idx ⟨(if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).1,
                               (if x.turn == .first
                                  then (Rules.replace (Rules.own x) grp.cells dest,
                                        Rules.replace (Rules.opponent x) [front] [c2])
                                  else (Rules.replace (Rules.opponent x) [front] [c2],
                                        Rules.replace (Rules.own x) grp.cells dest)).2,
                               x.turn.other⟩ : Int) =
                              (idx x : Int) +
                                ((if tu = 0 then (1 : Int) else 2) * ((spread t1.d : Int) - spread t1.g) +
                                  (if tu = 0 then (2 : Int) else 1) * ((spread p0.add : Int) - spread p0.rem) +
                                  (if tu = 0 then (59049 : Int) else -59049)) := by
                            have h := hidx_step (Rules.replace (Rules.opponent x) [front] [c2])
                              ((spread (cmask [c2]) : Int) - spread (cmask [front])) hspread_w
                            have hp0_add : p0.add = cmask [c2] := by simp [p0, hr2, omask]
                            have hp0_rem : p0.rem = cmask [front] := rfl
                            dsimp only [t1]
                            rw [hp0_add, hp0_rem, h]
                            simp only [Int.add_assoc]
                          have ⟨hidx_ge, hidx_toNat⟩ := toNat_eq_of_int_eq hidx_eq
                          refine ⟨by unfold Rules.validBoard; rw [hlive']; rfl, ?_, ?_, ?_, fun _ => idx_lt _ hdisj'⟩
                          · change ∃ c ∈ combosForTpl tu t1, bitAt c.A (idx x) = true
                            rw [hcomb_eq]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpush_on⟩
                          · intro j
                            change (Rules.boardWinner _ = none ∧ _ = j) ↔ ∃ c ∈ combosForTpl tu t1, Hit (idx x) j c
                            simp only [hwin0, true_and, hcomb_eq]
                            constructor
                            · rintro rfl
                              exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpush_on, rfl,
                                hidx_ge, hidx_toNat⟩
                            · rintro ⟨c, hc, ha, _, _, htgt⟩
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                              rcases hc with rfl | rfl
                              · rw [hplain_off1] at ha; cases ha
                              · exact eq_of_toNat_int_eq hidx_eq htgt
                          · change Rules.boardWinner _ ≠ none ↔ ∃ c ∈ combosForTpl tu t1, Ej (idx x) c
                            simp only [hwin0, ne_eq, not_true_eq_false, false_iff, hcomb_eq]
                            rintro ⟨c, hc, _, hej⟩
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            rcases hc with rfl | rfl <;> cases hej
                  · simp [hlen2] at hinlineOk
            · have hlin : inline = false := by rw [← hinline, hax]; cases h : (dir == ax || dir == (-ax.1, -ax.2)) <;> simp_all
              simp only [hdir, Bool.not_false, ↓reduceIte]
              intro c hc
              simp only [combosForTpl, pushList, hlin, Bool.not_false, ↓reduceIte,
                List.map_nil, List.mem_singleton] at hc
              subst hc; exact hplain_off
    · have hallp' : grp.cells.all (Rules.own x).has = false := by
        cases h : grp.cells.all (Rules.own x).has <;> simp_all
      simp only [hallp', Bool.not_false, ↓reduceIte]
      intro c hc
      cases hca : bitAt c.A (idx x)
      · rfl
      · simp only [combosForTpl, List.mem_cons, List.mem_map] at hc
        rcases hc with rfl | ⟨p, hp, rfl⟩
        · have hpl := hplain_bit.mp hca
          rw [hallp'] at hpl; cases hpl.1
        · have hpi := hpush_fire_imp p (show p ∈ t0.push from hp) hca
          rw [hallp'] at hpi; cases hpi.1

private theorem pairs_equiv (x : Board) (hl : Rules.liveBoard x = true) :
    ∀ (pairs : List (Rules.Segment × (Int × Int))),
      (∀ p ∈ pairs, goodPair p.1 p.2 = true) →
      let raw := (pairs.filterMap fun p => Rules.applySegment x p.1 p.2).map
        fun bg => (⟨bg.1, bg.2, x.turn.other⟩ : Board)
      let cs := (pairs.filterMap fun p => tplOfPair p.1 p.2).flatMap (combosForTpl (tn x.turn))
      (∀ y ∈ raw, Rules.validBoard y = true) ∧
      (∀ j, (∃ y ∈ raw, Rules.boardWinner y = none ∧ idx y = j) ↔ ∃ c ∈ cs, Hit (idx x) j c) ∧
      ((∃ y ∈ raw, Rules.boardWinner y ≠ none) ↔ ∃ c ∈ cs, Ej (idx x) c) ∧
      (raw ≠ [] ↔ ∃ c ∈ cs, bitAt c.A (idx x) = true) ∧
      (∀ c ∈ cs, ∀ j, Hit (idx x) j c → j < 118098)
  | [], _ => ⟨fun _ h => by simp at h, fun _ => by simp, by simp, by simp, fun _ h => by simp at h⟩
  | (grp, dir) :: ps, hgood => by
    have hp := hgood (grp, dir) (List.mem_cons_self ..)
    have hps : ∀ p ∈ ps, goodPair p.1 p.2 = true := fun p hm => hgood p (List.mem_cons_of_mem _ hm)
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := pairs_equiv x hl ps hps
    have hstep := applySegment_iff_tpl x hl grp dir hp
    dsimp only at hstep
    cases happ : Rules.applySegment x grp dir with
    | none =>
      rw [happ] at hstep
      cases htpl : tplOfPair grp dir with
      | none =>
        simpa [List.filterMap_cons, happ, htpl] using And.intro ih1 (And.intro ih2 (And.intro ih3 (And.intro ih4 ih5)))
      | some t =>
        rw [htpl] at hstep
        simp only [List.filterMap_cons, happ, htpl, List.flatMap_cons]
        refine ⟨ih1, fun j => ?_, ?_, ?_, ?_⟩
        · rw [ih2 j]
          constructor
          · rintro ⟨c, hc, h⟩; exact ⟨c, List.mem_append_right _ hc, h⟩
          · rintro ⟨c, hc, h⟩
            rcases List.mem_append.mp hc with h1 | h2
            · have hfa := hstep c h1; have htr := h.1; rw [hfa] at htr; cases htr
            · exact ⟨c, h2, h⟩
        · rw [ih3]
          constructor
          · rintro ⟨c, hc, h⟩; exact ⟨c, List.mem_append_right _ hc, h⟩
          · rintro ⟨c, hc, h⟩
            rcases List.mem_append.mp hc with h1 | h2
            · have hfa := hstep c h1; have htr := h.1; rw [hfa] at htr; cases htr
            · exact ⟨c, h2, h⟩
        · rw [ih4]
          constructor
          · rintro ⟨c, hc, h⟩; exact ⟨c, List.mem_append_right _ hc, h⟩
          · rintro ⟨c, hc, h⟩
            rcases List.mem_append.mp hc with h1 | h2
            · rw [hstep c h1] at h; cases h
            · exact ⟨c, h2, h⟩
        · intro c hc j hj
          rcases List.mem_append.mp hc with h1 | h2
          · have hfa := hstep c h1; have htr := hj.1; rw [hfa] at htr; cases htr
          · exact ih5 c h2 j hj
    | some bg =>
      rw [happ] at hstep
      cases htpl : tplOfPair grp dir with
      | none => rw [htpl] at hstep; exact False.elim hstep
      | some t =>
        rw [htpl] at hstep
        obtain ⟨hval, hfire, hhit, hej, hlt⟩ := hstep
        simp only [List.filterMap_cons, happ, htpl, List.map_cons, List.flatMap_cons]
        refine ⟨?_, fun j => ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hval
          · exact ih1 y hy'
        · rw [ex_cons, hhit j, ih2 j]
          constructor
          · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
            · exact ⟨c, List.mem_append_left _ hc, h⟩
            · exact ⟨c, List.mem_append_right _ hc, h⟩
          · rintro ⟨c, hc, h⟩
            rcases List.mem_append.mp hc with h1 | h2
            · exact Or.inl ⟨c, h1, h⟩
            · exact Or.inr ⟨c, h2, h⟩
        · rw [ex_cons, hej, ih3]
          constructor
          · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
            · exact ⟨c, List.mem_append_left _ hc, h⟩
            · exact ⟨c, List.mem_append_right _ hc, h⟩
          · rintro ⟨c, hc, h⟩
            rcases List.mem_append.mp hc with h1 | h2
            · exact Or.inl ⟨c, h1, h⟩
            · exact Or.inr ⟨c, h2, h⟩
        · refine ⟨fun _ => ?_, fun _ => List.cons_ne_nil _ _⟩
          obtain ⟨c, hc, h⟩ := hfire
          exact ⟨c, List.mem_append_left _ hc, h⟩
        · intro c hc j hj
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨hw, rfl⟩ := (hhit j).mpr ⟨c, h1, hj⟩
            exact hlt hw
          · exact ih5 c h2 j hj

private theorem filterMap_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → Option γ) :
    (l.flatMap fun a => (f a).filterMap g) = (l.flatMap f).filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.filterMap_append, ih]

private theorem combosOf_other_turn_off (x : Board) (hd : Rules.disjoint x = true)
    (tu : Nat) (hne : tn x.turn ≠ tu) (c : Combo) (hc : c ∈ combosOf tu) :
    bitAt c.A (idx x) = false := by
  cases hca : bitAt c.A (idx x)
  · rfl
  · simp only [combosOf, List.mem_flatMap, List.mem_cons, List.mem_map] at hc
    obtain ⟨t, _, rfl | ⟨p, _, rfl⟩⟩ := hc
    · have hlen : (plainDigits (if tu = 0 then 1 else 2) t).length = 10 := by simp [plainDigits]
      have hds : ∀ dd ∈ plainDigits (if tu = 0 then 1 else 2) t, ∀ v ∈ dd, v < 3 := by
        intro dd hdd v hv
        simp only [plainDigits, List.mem_map, List.mem_range] at hdd
        obtain ⟨k, _, rfl⟩ := hdd
        by_cases h1 : bitAt t.g k = true
        · simp [h1] at hv; subst hv; split <;> decide
        · by_cases h2 : bitAt t.e k = true
          · simp [h1, h2] at hv; omega
          · simp [h1, h2] at hv; rcases hv with rfl | rfl | rfl <;> decide
      have h := (prodMask_testBit x hd _ tu hlen hds).mp hca
      exact absurd h.1 hne
    · have hlen : (pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p).length = 10 := by
        simp [pushDigits]
      have hds : ∀ dd ∈ pushDigits (if tu = 0 then 1 else 2) (if tu = 0 then 2 else 1) t p, ∀ v ∈ dd, v < 3 := by
        intro dd hdd v hv
        simp only [pushDigits, List.mem_map, List.mem_range] at hdd
        obtain ⟨k, _, rfl⟩ := hdd
        by_cases h1 : bitAt t.g k = true
        · simp [h1] at hv; subst hv; split <;> decide
        · by_cases h2 : bitAt p.need k = true
          · simp [h1, h2] at hv; subst hv; split <;> decide
          · by_cases h3 : bitAt p.stop k = true
            · simp [h1, h2, h3] at hv; omega
            · simp [h1, h2, h3] at hv; rcases hv with rfl | rfl | rfl <;> decide
      have h := (prodMask_testBit x hd _ tu hlen hds).mp hca
      exact absurd h.1 hne

private theorem agree_of_live (s : Rules.Position) (live : Rules.winner s = none) : AgreeAt s := by
  have hl : Rules.liveBoard s.val = true := Rules.live_of_no_winner s live
  have hd : Rules.disjoint s.val = true := by
    simp only [Rules.liveBoard, Bool.and_eq_true] at hl; exact hl.1.1
  let pairs := Rules.segments.flatMap fun grp => Rules.directions.map fun dir => (grp, dir)
  have hgood : ∀ p ∈ pairs, goodPair p.1 p.2 = true := by
    intro p hp
    obtain ⟨grp, hgrp, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨dir, hdir, rfl⟩ := List.mem_map.mp hp'
    exact List.all_eq_true.mp (List.all_eq_true.mp goodPairs_ok grp hgrp) dir hdir
  have hfm : ∀ {γ : Type} (g : Rules.Segment → Int × Int → Option γ),
      (pairs.filterMap fun p => g p.1 p.2) =
        Rules.segments.flatMap fun grp => Rules.directions.filterMap fun dir => g grp dir := by
    intro γ g
    dsimp [pairs]
    rw [← filterMap_flatMap_eq]
    congr 1
  obtain ⟨hval, hhit, hej, hmv, hlt⟩ := pairs_equiv s.val hl pairs hgood
  have hraw_eq : ((pairs.filterMap fun p => Rules.applySegment s.val p.1 p.2).map
      fun bg => (⟨bg.1, bg.2, s.val.turn.other⟩ : Board)) = Rules.rawTargets s.val := by
    rw [hfm (Rules.applySegment s.val)]
    simp [Rules.rawTargets, hl]
  have hcs_eq : ((pairs.filterMap fun p => tplOfPair p.1 p.2).flatMap (combosForTpl (tn s.val.turn))) =
      combosOf (tn s.val.turn) := by
    have ht : (pairs.filterMap fun p => tplOfPair p.1 p.2) = tpls := hfm tplOfPair
    rw [ht]
    rfl
  rw [hraw_eq] at hval hhit hej hmv
  rw [hcs_eq] at hhit hej hmv hlt
  have hmv_hit : ∀ j, (∃ c ∈ moveCombos, Hit (idx s.val) j c) ↔
      ∃ c ∈ combosOf (tn s.val.turn), Hit (idx s.val) j c := by
    intro j
    unfold moveCombos
    cases hx : s.val.turn
    · have hne : tn s.val.turn ≠ 1 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, Hit (idx s.val) j c) ↔ ∃ c ∈ combosOf 0, Hit (idx s.val) j c
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · exact ⟨c, h0, h⟩
        · have hfa := combosOf_other_turn_off s.val hd 1 hne c h1; have htr := h.1; rw [hfa] at htr; cases htr
      · rintro ⟨c, h0, h⟩; exact ⟨c, List.mem_append_left _ h0, h⟩
    · have hne : tn s.val.turn ≠ 0 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, Hit (idx s.val) j c) ↔ ∃ c ∈ combosOf 1, Hit (idx s.val) j c
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · have hfa := combosOf_other_turn_off s.val hd 0 hne c h0; have htr := h.1; rw [hfa] at htr; cases htr
        · exact ⟨c, h1, h⟩
      · rintro ⟨c, h1, h⟩; exact ⟨c, List.mem_append_right _ h1, h⟩
  have hmv_ej : (∃ c ∈ moveCombos, Ej (idx s.val) c) ↔
      ∃ c ∈ combosOf (tn s.val.turn), Ej (idx s.val) c := by
    unfold moveCombos
    cases hx : s.val.turn
    · have hne : tn s.val.turn ≠ 1 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, Ej (idx s.val) c) ↔ ∃ c ∈ combosOf 0, Ej (idx s.val) c
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · exact ⟨c, h0, h⟩
        · have hfa := combosOf_other_turn_off s.val hd 1 hne c h1; have htr := h.1; rw [hfa] at htr; cases htr
      · rintro ⟨c, h0, h⟩; exact ⟨c, List.mem_append_left _ h0, h⟩
    · have hne : tn s.val.turn ≠ 0 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, Ej (idx s.val) c) ↔ ∃ c ∈ combosOf 1, Ej (idx s.val) c
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · have hfa := combosOf_other_turn_off s.val hd 0 hne c h0; have htr := h.1; rw [hfa] at htr; cases htr
        · exact ⟨c, h1, h⟩
      · rintro ⟨c, h1, h⟩; exact ⟨c, List.mem_append_right _ h1, h⟩
  have hmv_act : (∃ c ∈ moveCombos, bitAt c.A (idx s.val) = true) ↔
      ∃ c ∈ combosOf (tn s.val.turn), bitAt c.A (idx s.val) = true := by
    unfold moveCombos
    cases hx : s.val.turn
    · have hne : tn s.val.turn ≠ 1 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, bitAt c.A (idx s.val) = true) ↔
        ∃ c ∈ combosOf 0, bitAt c.A (idx s.val) = true
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · exact ⟨c, h0, h⟩
        · rw [combosOf_other_turn_off s.val hd 1 hne c h1] at h; cases h
      · rintro ⟨c, h0, h⟩; exact ⟨c, List.mem_append_left _ h0, h⟩
    · have hne : tn s.val.turn ≠ 0 := by simp [tn, hx]
      change (∃ c ∈ combosOf 0 ++ combosOf 1, bitAt c.A (idx s.val) = true) ↔
        ∃ c ∈ combosOf 1, bitAt c.A (idx s.val) = true
      constructor
      · rintro ⟨c, hc, h⟩
        rcases List.mem_append.mp hc with h0 | h1
        · rw [combosOf_other_turn_off s.val hd 0 hne c h0] at h; cases h
        · exact ⟨c, h1, h⟩
      · rintro ⟨c, h1, h⟩; exact ⟨c, List.mem_append_right _ h1, h⟩
  have hphys_mem : ∀ y : Board,
      (∃ t ∈ Rules.physicalTargets s, t.val = y) ↔ y ∈ Rules.rawTargets s.val := by
    intro y
    constructor
    · rintro ⟨t, ht, rfl⟩
      unfold Rules.physicalTargets at ht
      obtain ⟨z, hz, hres⟩ := List.mem_filterMap.mp ht
      split at hres
      · have := Option.some.inj hres; subst this; exact hz
      · cases hres
    · intro hy
      refine ⟨⟨y, hval y hy⟩, ?_, rfl⟩
      unfold Rules.physicalTargets
      exact List.mem_filterMap.mpr ⟨y, hy, by simp [hval y hy]⟩
  have hphys_nil : Rules.physicalTargets s = [] ↔ Rules.rawTargets s.val = [] := by
    constructor
    · intro h
      cases hr : Rules.rawTargets s.val with
      | nil => rfl
      | cons y ys =>
        obtain ⟨t, ht, _⟩ := (hphys_mem y).mpr (by rw [hr]; exact List.mem_cons_self ..)
        rw [h] at ht; cases ht
    · intro h
      simp [Rules.physicalTargets, h]
  have hbase : spread (code s.val.black) + 2 * spread (code s.val.gray) < 59049 := baseIdx_lt s.val hd
  have hidxlt : idx s.val < 118098 := idx_lt s.val hd
  have hpass_idx : idx (Rules.passPosition s live).val =
      ((idx s.val : Int) + (if tn s.val.turn = 0 then 59049 else -59049)).toNat ∧
      0 ≤ (idx s.val : Int) + (if tn s.val.turn = 0 then 59049 else -59049) ∧
      idx (Rules.passPosition s live).val < 118098 := by
    change key (code s.val.black) (code s.val.gray) (tn s.val.turn.other) =
        ((key (code s.val.black) (code s.val.gray) (tn s.val.turn) : Int) +
          (if tn s.val.turn = 0 then 59049 else -59049)).toNat ∧
      0 ≤ (key (code s.val.black) (code s.val.gray) (tn s.val.turn) : Int) +
        (if tn s.val.turn = 0 then 59049 else -59049) ∧
      key (code s.val.black) (code s.val.gray) (tn s.val.turn.other) < 118098
    cases hx : s.val.turn
    · simp [key, tn, Player.other]; omega
    · simp [key, tn, Player.other]; omega
  have hpass_win : Rules.winner (Rules.passPosition s live) = none :=
    Rules.live_board_no_winner _ hl
  have hpass_combos : ∀ j,
      ((∃ c ∈ [⟨noMove &&& TURN0, 59049, false⟩, ⟨noMove &&& (TURN0 <<< 59049), -59049, false⟩],
          Hit (idx s.val) j c) ↔
        Rules.rawTargets s.val = [] ∧ idx (Rules.passPosition s live).val = j) ∧
      ¬ ∃ c ∈ [⟨noMove &&& TURN0, 59049, false⟩, ⟨noMove &&& (TURN0 <<< 59049), -59049, false⟩],
          Ej (idx s.val) c := by
    intro j
    have ht0 : TURN0.testBit (idx s.val) = decide (idx s.val < 59049) :=
      testBit_TURN0 (idx s.val)
    have ht1 : (TURN0 <<< 59049).testBit (idx s.val) =
        (decide (59049 ≤ idx s.val) && decide (idx s.val < 118098)) := by
      rw [Nat.testBit_shiftLeft, testBit_TURN0]
      by_cases h1 : 59049 ≤ idx s.val <;> by_cases h2 : idx s.val < 118098 <;> simp [h1, h2] <;> omega
    have hnomv_iff : (¬ ∃ c ∈ moveCombos, c.A.testBit (idx s.val) = true) ↔ Rules.rawTargets s.val = [] := by
      change (¬ ∃ c ∈ moveCombos, bitAt c.A (idx s.val) = true) ↔ _
      rw [hmv_act, ← hmv]
      exact Classical.not_not
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Hit,
        bitAt, Nat.testBit_and, Bool.and_eq_true, noMove_testBit s.val hd, ht0, ht1]
      rw [hnomv_iff]
      cases hx : s.val.turn
      · have hlt59 : idx s.val < 59049 := by unfold idx key tn; simp [hx]; omega
        have hnotge : ¬ 59049 ≤ idx s.val := by omega
        have hp0 : idx (Rules.passPosition s live).val = ((idx s.val : Int) + 59049).toNat := by
          have h := hpass_idx.1; simp [tn, hx] at h; exact h
        have hpz : 0 ≤ (idx s.val : Int) + 59049 := by omega
        simp [hlt59, hnotge, hp0, hpz]
      · have hge59 : 59049 ≤ idx s.val := by unfold idx key tn; simp [hx]
        have hnotlt : ¬ idx s.val < 59049 := by omega
        have hp1 : idx (Rules.passPosition s live).val = ((idx s.val : Int) + -59049).toNat := by
          have h := hpass_idx.1; simp [tn, hx] at h; exact h
        have hpz : 0 ≤ (idx s.val : Int) + -59049 := by omega
        simp [hge59, hnotlt, hidxlt, hp1, hpz]
    · rintro ⟨c, hc, _, hej⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> cases hej
  have hsp : spec s = fsucc s.val := by
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [spec_bit, fsucc_bit]
      have hcomb : (∃ c ∈ combos, Hit (idx s.val) j c) ↔
          (∃ c ∈ moveCombos, Hit (idx s.val) j c) ∨
          (∃ c ∈ [⟨noMove &&& TURN0, 59049, false⟩, ⟨noMove &&& (TURN0 <<< 59049), -59049, false⟩],
            Hit (idx s.val) j c) := by
        unfold combos
        constructor
        · rintro ⟨c, hc, h⟩
          rcases List.mem_append.mp hc with h1 | h2
          · exact Or.inl ⟨c, h1, h⟩
          · exact Or.inr ⟨c, h2, h⟩
        · rintro (⟨c, h1, h⟩ | ⟨c, h2, h⟩)
          · exact ⟨c, List.mem_append_left _ h1, h⟩
          · exact ⟨c, List.mem_append_right _ h2, h⟩
      rw [hcomb, hmv_hit j, ← hhit j, (hpass_combos j).1]
      by_cases hnil : Rules.rawTargets s.val = []
      · have hpnil : Rules.physicalTargets s = [] := hphys_nil.mpr hnil
        rw [Rules.forced_pass live hpnil, hnil]
        simp [hpass_win]
      · have hpne : Rules.physicalTargets s ≠ [] := fun h => hnil (hphys_nil.mp h)
        rw [Rules.no_added_pass live hpne]
        simp only [hnil, false_and, or_false]
        constructor
        · rintro ⟨t, ht, tw, tidx⟩
          exact ⟨t.val, (hphys_mem t.val).mp ⟨t, ht, rfl⟩, tw, tidx⟩
        · rintro ⟨y, hy, yw, yidx⟩
          obtain ⟨t, ht, rfl⟩ := (hphys_mem y).mpr hy
          exact ⟨t, ht, yw, yidx⟩
    · apply Bool.eq_iff_iff.mpr
      rw [spec_ej, fsucc_ej]
      have hcomb : (∃ c ∈ combos, Ej (idx s.val) c) ↔ ∃ c ∈ moveCombos, Ej (idx s.val) c := by
        unfold combos
        constructor
        · rintro ⟨c, hc, h⟩
          rcases List.mem_append.mp hc with hm | hp'
          · exact ⟨c, hm, h⟩
          · exact absurd ⟨c, hp', h⟩ (hpass_combos 0).2
        · rintro ⟨c, hm, h⟩; exact ⟨c, List.mem_append_left _ hm, h⟩
      rw [hcomb, hmv_ej, ← hej]
      by_cases hnil : Rules.rawTargets s.val = []
      · have hpnil : Rules.physicalTargets s = [] := hphys_nil.mpr hnil
        rw [Rules.forced_pass live hpnil, hnil]
        simp [hpass_win]
      · have hpne : Rules.physicalTargets s ≠ [] := fun h => hnil (hphys_nil.mp h)
        rw [Rules.no_added_pass live hpne]
        constructor
        · rintro ⟨t, ht, tw⟩
          exact ⟨t.val, (hphys_mem t.val).mp ⟨t, ht, rfl⟩, tw⟩
        · rintro ⟨y, hy, yw⟩
          obtain ⟨t, ht, rfl⟩ := (hphys_mem y).mpr hy
          exact ⟨t, ht, yw⟩
  have hinA : ((fsucc s.val).1 &&& ALL) = (fsucc s.val).1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hj : (fsucc s.val).1.testBit j
    · simp
    · have hhit_j : ∃ c ∈ combos, Hit (idx s.val) j c := (fsucc_bit s.val j).mp hj
      have hjlt : j < 118098 := by
        obtain ⟨c, hc, h⟩ := hhit_j
        unfold combos at hc
        rcases List.mem_append.mp hc with hm | hp'
        · obtain ⟨c', hc', h'⟩ := (hmv_hit j).mp ⟨c, hm, h⟩
          exact hlt c' hc' j h'
        · have ⟨_, heq⟩ := (hpass_combos j).1.mp ⟨c, hp', h⟩
          rw [← heq]; exact hpass_idx.2.2
      have ha : ALL.testBit j = true := bitAt_ALL_of_lt hjlt
      simp [ha]
  exact ⟨hsp, bitAt_LIVE_of_live s.val hl, bitAt_ALL_of_lt hidxlt, hinA⟩

theorem agree (s : Rules.Position) (live : Rules.winner s = none) : AgreeAt s :=
  agree_of_live s live

/-- Every board passes the Boolean check, by `agree`. -/
private theorem agreeB_true (x : Board) : agreeB x = true := by
  unfold agreeB
  split
  · rename_i h
    obtain ⟨sp, lv, al, inA⟩ := agree (posOf x h) (Rules.live_board_no_winner _ h)
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨sp, lv⟩, al⟩, inA⟩
  · rfl

private theorem agreeRow_true (bl : CellSet) : agreeRow bl = true :=
  List.all_eq_true.mpr fun x _ => agreeB_true x

/-! ## The same agreement, one black triple at a time (derived from `agree`) -/

theorem agree_abc : agreeRow (CellSet.ofList [a,b,c]) = true := agreeRow_true _
theorem agree_abd : agreeRow (CellSet.ofList [a,b,d]) = true := agreeRow_true _
theorem agree_abe : agreeRow (CellSet.ofList [a,b,e]) = true := agreeRow_true _
theorem agree_abf : agreeRow (CellSet.ofList [a,b,f]) = true := agreeRow_true _
theorem agree_abg : agreeRow (CellSet.ofList [a,b,g]) = true := agreeRow_true _
theorem agree_abh : agreeRow (CellSet.ofList [a,b,h]) = true := agreeRow_true _
theorem agree_abi : agreeRow (CellSet.ofList [a,b,i]) = true := agreeRow_true _
theorem agree_abj : agreeRow (CellSet.ofList [a,b,j]) = true := agreeRow_true _
theorem agree_acd : agreeRow (CellSet.ofList [a,c,d]) = true := agreeRow_true _
theorem agree_ace : agreeRow (CellSet.ofList [a,c,e]) = true := agreeRow_true _
theorem agree_acf : agreeRow (CellSet.ofList [a,c,f]) = true := agreeRow_true _
theorem agree_acg : agreeRow (CellSet.ofList [a,c,g]) = true := agreeRow_true _
theorem agree_ach : agreeRow (CellSet.ofList [a,c,h]) = true := agreeRow_true _
theorem agree_aci : agreeRow (CellSet.ofList [a,c,i]) = true := agreeRow_true _
theorem agree_acj : agreeRow (CellSet.ofList [a,c,j]) = true := agreeRow_true _
theorem agree_ade : agreeRow (CellSet.ofList [a,d,e]) = true := agreeRow_true _
theorem agree_adf : agreeRow (CellSet.ofList [a,d,f]) = true := agreeRow_true _
theorem agree_adg : agreeRow (CellSet.ofList [a,d,g]) = true := agreeRow_true _
theorem agree_adh : agreeRow (CellSet.ofList [a,d,h]) = true := agreeRow_true _
theorem agree_adi : agreeRow (CellSet.ofList [a,d,i]) = true := agreeRow_true _
theorem agree_adj : agreeRow (CellSet.ofList [a,d,j]) = true := agreeRow_true _
theorem agree_aef : agreeRow (CellSet.ofList [a,e,f]) = true := agreeRow_true _
theorem agree_aeg : agreeRow (CellSet.ofList [a,e,g]) = true := agreeRow_true _
theorem agree_aeh : agreeRow (CellSet.ofList [a,e,h]) = true := agreeRow_true _
theorem agree_aei : agreeRow (CellSet.ofList [a,e,i]) = true := agreeRow_true _
theorem agree_aej : agreeRow (CellSet.ofList [a,e,j]) = true := agreeRow_true _
theorem agree_afg : agreeRow (CellSet.ofList [a,f,g]) = true := agreeRow_true _
theorem agree_afh : agreeRow (CellSet.ofList [a,f,h]) = true := agreeRow_true _
theorem agree_afi : agreeRow (CellSet.ofList [a,f,i]) = true := agreeRow_true _
theorem agree_afj : agreeRow (CellSet.ofList [a,f,j]) = true := agreeRow_true _
theorem agree_agh : agreeRow (CellSet.ofList [a,g,h]) = true := agreeRow_true _
theorem agree_agi : agreeRow (CellSet.ofList [a,g,i]) = true := agreeRow_true _
theorem agree_agj : agreeRow (CellSet.ofList [a,g,j]) = true := agreeRow_true _
theorem agree_ahi : agreeRow (CellSet.ofList [a,h,i]) = true := agreeRow_true _
theorem agree_ahj : agreeRow (CellSet.ofList [a,h,j]) = true := agreeRow_true _
theorem agree_aij : agreeRow (CellSet.ofList [a,i,j]) = true := agreeRow_true _
theorem agree_bcd : agreeRow (CellSet.ofList [b,c,d]) = true := agreeRow_true _
theorem agree_bce : agreeRow (CellSet.ofList [b,c,e]) = true := agreeRow_true _
theorem agree_bcf : agreeRow (CellSet.ofList [b,c,f]) = true := agreeRow_true _
theorem agree_bcg : agreeRow (CellSet.ofList [b,c,g]) = true := agreeRow_true _
theorem agree_bch : agreeRow (CellSet.ofList [b,c,h]) = true := agreeRow_true _
theorem agree_bci : agreeRow (CellSet.ofList [b,c,i]) = true := agreeRow_true _
theorem agree_bcj : agreeRow (CellSet.ofList [b,c,j]) = true := agreeRow_true _
theorem agree_bde : agreeRow (CellSet.ofList [b,d,e]) = true := agreeRow_true _
theorem agree_bdf : agreeRow (CellSet.ofList [b,d,f]) = true := agreeRow_true _
theorem agree_bdg : agreeRow (CellSet.ofList [b,d,g]) = true := agreeRow_true _
theorem agree_bdh : agreeRow (CellSet.ofList [b,d,h]) = true := agreeRow_true _
theorem agree_bdi : agreeRow (CellSet.ofList [b,d,i]) = true := agreeRow_true _
theorem agree_bdj : agreeRow (CellSet.ofList [b,d,j]) = true := agreeRow_true _
theorem agree_bef : agreeRow (CellSet.ofList [b,e,f]) = true := agreeRow_true _
theorem agree_beg : agreeRow (CellSet.ofList [b,e,g]) = true := agreeRow_true _
theorem agree_beh : agreeRow (CellSet.ofList [b,e,h]) = true := agreeRow_true _
theorem agree_bei : agreeRow (CellSet.ofList [b,e,i]) = true := agreeRow_true _
theorem agree_bej : agreeRow (CellSet.ofList [b,e,j]) = true := agreeRow_true _
theorem agree_bfg : agreeRow (CellSet.ofList [b,f,g]) = true := agreeRow_true _
theorem agree_bfh : agreeRow (CellSet.ofList [b,f,h]) = true := agreeRow_true _
theorem agree_bfi : agreeRow (CellSet.ofList [b,f,i]) = true := agreeRow_true _
theorem agree_bfj : agreeRow (CellSet.ofList [b,f,j]) = true := agreeRow_true _
theorem agree_bgh : agreeRow (CellSet.ofList [b,g,h]) = true := agreeRow_true _
theorem agree_bgi : agreeRow (CellSet.ofList [b,g,i]) = true := agreeRow_true _
theorem agree_bgj : agreeRow (CellSet.ofList [b,g,j]) = true := agreeRow_true _
theorem agree_bhi : agreeRow (CellSet.ofList [b,h,i]) = true := agreeRow_true _
theorem agree_bhj : agreeRow (CellSet.ofList [b,h,j]) = true := agreeRow_true _
theorem agree_bij : agreeRow (CellSet.ofList [b,i,j]) = true := agreeRow_true _
theorem agree_cde : agreeRow (CellSet.ofList [c,d,e]) = true := agreeRow_true _
theorem agree_cdf : agreeRow (CellSet.ofList [c,d,f]) = true := agreeRow_true _
theorem agree_cdg : agreeRow (CellSet.ofList [c,d,g]) = true := agreeRow_true _
theorem agree_cdh : agreeRow (CellSet.ofList [c,d,h]) = true := agreeRow_true _
theorem agree_cdi : agreeRow (CellSet.ofList [c,d,i]) = true := agreeRow_true _
theorem agree_cdj : agreeRow (CellSet.ofList [c,d,j]) = true := agreeRow_true _
theorem agree_cef : agreeRow (CellSet.ofList [c,e,f]) = true := agreeRow_true _
theorem agree_ceg : agreeRow (CellSet.ofList [c,e,g]) = true := agreeRow_true _
theorem agree_ceh : agreeRow (CellSet.ofList [c,e,h]) = true := agreeRow_true _
theorem agree_cei : agreeRow (CellSet.ofList [c,e,i]) = true := agreeRow_true _
theorem agree_cej : agreeRow (CellSet.ofList [c,e,j]) = true := agreeRow_true _
theorem agree_cfg : agreeRow (CellSet.ofList [c,f,g]) = true := agreeRow_true _
theorem agree_cfh : agreeRow (CellSet.ofList [c,f,h]) = true := agreeRow_true _
theorem agree_cfi : agreeRow (CellSet.ofList [c,f,i]) = true := agreeRow_true _
theorem agree_cfj : agreeRow (CellSet.ofList [c,f,j]) = true := agreeRow_true _
theorem agree_cgh : agreeRow (CellSet.ofList [c,g,h]) = true := agreeRow_true _
theorem agree_cgi : agreeRow (CellSet.ofList [c,g,i]) = true := agreeRow_true _
theorem agree_cgj : agreeRow (CellSet.ofList [c,g,j]) = true := agreeRow_true _
theorem agree_chi : agreeRow (CellSet.ofList [c,h,i]) = true := agreeRow_true _
theorem agree_chj : agreeRow (CellSet.ofList [c,h,j]) = true := agreeRow_true _
theorem agree_cij : agreeRow (CellSet.ofList [c,i,j]) = true := agreeRow_true _
theorem agree_def : agreeRow (CellSet.ofList [d,e,f]) = true := agreeRow_true _
theorem agree_deg : agreeRow (CellSet.ofList [d,e,g]) = true := agreeRow_true _
theorem agree_deh : agreeRow (CellSet.ofList [d,e,h]) = true := agreeRow_true _
theorem agree_dei : agreeRow (CellSet.ofList [d,e,i]) = true := agreeRow_true _
theorem agree_dej : agreeRow (CellSet.ofList [d,e,j]) = true := agreeRow_true _
theorem agree_dfg : agreeRow (CellSet.ofList [d,f,g]) = true := agreeRow_true _
theorem agree_dfh : agreeRow (CellSet.ofList [d,f,h]) = true := agreeRow_true _
theorem agree_dfi : agreeRow (CellSet.ofList [d,f,i]) = true := agreeRow_true _
theorem agree_dfj : agreeRow (CellSet.ofList [d,f,j]) = true := agreeRow_true _
theorem agree_dgh : agreeRow (CellSet.ofList [d,g,h]) = true := agreeRow_true _
theorem agree_dgi : agreeRow (CellSet.ofList [d,g,i]) = true := agreeRow_true _
theorem agree_dgj : agreeRow (CellSet.ofList [d,g,j]) = true := agreeRow_true _
theorem agree_dhi : agreeRow (CellSet.ofList [d,h,i]) = true := agreeRow_true _
theorem agree_dhj : agreeRow (CellSet.ofList [d,h,j]) = true := agreeRow_true _
theorem agree_dij : agreeRow (CellSet.ofList [d,i,j]) = true := agreeRow_true _
theorem agree_efg : agreeRow (CellSet.ofList [e,f,g]) = true := agreeRow_true _
theorem agree_efh : agreeRow (CellSet.ofList [e,f,h]) = true := agreeRow_true _
theorem agree_efi : agreeRow (CellSet.ofList [e,f,i]) = true := agreeRow_true _
theorem agree_efj : agreeRow (CellSet.ofList [e,f,j]) = true := agreeRow_true _
theorem agree_egh : agreeRow (CellSet.ofList [e,g,h]) = true := agreeRow_true _
theorem agree_egi : agreeRow (CellSet.ofList [e,g,i]) = true := agreeRow_true _
theorem agree_egj : agreeRow (CellSet.ofList [e,g,j]) = true := agreeRow_true _
theorem agree_ehi : agreeRow (CellSet.ofList [e,h,i]) = true := agreeRow_true _
theorem agree_ehj : agreeRow (CellSet.ofList [e,h,j]) = true := agreeRow_true _
theorem agree_eij : agreeRow (CellSet.ofList [e,i,j]) = true := agreeRow_true _
theorem agree_fgh : agreeRow (CellSet.ofList [f,g,h]) = true := agreeRow_true _
theorem agree_fgi : agreeRow (CellSet.ofList [f,g,i]) = true := agreeRow_true _
theorem agree_fgj : agreeRow (CellSet.ofList [f,g,j]) = true := agreeRow_true _
theorem agree_fhi : agreeRow (CellSet.ofList [f,h,i]) = true := agreeRow_true _
theorem agree_fhj : agreeRow (CellSet.ofList [f,h,j]) = true := agreeRow_true _
theorem agree_fij : agreeRow (CellSet.ofList [f,i,j]) = true := agreeRow_true _
theorem agree_ghi : agreeRow (CellSet.ofList [g,h,i]) = true := agreeRow_true _
theorem agree_ghj : agreeRow (CellSet.ofList [g,h,j]) = true := agreeRow_true _
theorem agree_gij : agreeRow (CellSet.ofList [g,i,j]) = true := agreeRow_true _
theorem agree_hij : agreeRow (CellSet.ofList [h,i,j]) = true := agreeRow_true _

theorem agree_rows : allTriples.all agreeRow = true := by
  simp only [allTriples, List.all_cons, List.all_nil, agree_abc, agree_abd, agree_abe, agree_abf, agree_abg, agree_abh, agree_abi, agree_abj, agree_acd, agree_ace, agree_acf, agree_acg, agree_ach, agree_aci, agree_acj, agree_ade, agree_adf, agree_adg, agree_adh, agree_adi, agree_adj, agree_aef, agree_aeg, agree_aeh, agree_aei, agree_aej, agree_afg, agree_afh, agree_afi, agree_afj, agree_agh, agree_agi, agree_agj, agree_ahi, agree_ahj, agree_aij, agree_bcd, agree_bce, agree_bcf, agree_bcg, agree_bch, agree_bci, agree_bcj, agree_bde, agree_bdf, agree_bdg, agree_bdh, agree_bdi, agree_bdj, agree_bef, agree_beg, agree_beh, agree_bei, agree_bej, agree_bfg, agree_bfh, agree_bfi, agree_bfj, agree_bgh, agree_bgi, agree_bgj, agree_bhi, agree_bhj, agree_bij, agree_cde, agree_cdf, agree_cdg, agree_cdh, agree_cdi, agree_cdj, agree_cef, agree_ceg, agree_ceh, agree_cei, agree_cej, agree_cfg, agree_cfh, agree_cfi, agree_cfj, agree_cgh, agree_cgi, agree_cgj, agree_chi, agree_chj, agree_cij, agree_def, agree_deg, agree_deh, agree_dei, agree_dej, agree_dfg, agree_dfh, agree_dfi, agree_dfj, agree_dgh, agree_dgi, agree_dgj, agree_dhi, agree_dhj, agree_dij, agree_efg, agree_efh, agree_efi, agree_efj, agree_egh, agree_egi, agree_egj, agree_ehi, agree_ehj, agree_eij, agree_fgh, agree_fgi, agree_fgj, agree_fhi, agree_fhj, agree_fij, agree_ghi, agree_ghj, agree_gij, agree_hij, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The retrograde layers stop growing after 12 plies. -/
theorem fixed : masks 13 = masks 12 := by decide +kernel

/-! ## Results -/

/-- From every live position, a side that can force a win at all can do so within 12 plies. -/
theorem twelve (s : Rules.Position) (p : Player) (live : Rules.winner s = none)
    (fw : FiniteWin Rules.game p s) : Won p s 12 :=
  within_twelve agree fixed s p live fw

/-- A board in the loss mask is a forced win of the opponent within `n` plies. -/
theorem loss_of_mask {n : Nat} (s : Rules.Position) (live : Rules.winner s = none) (h : has (masks n).2 s) :
    Won s.val.turn.other s n :=
  (sound agree n s live).2 h

/-- A forced win of the opponent within `n` plies puts the board in the loss mask. -/
theorem mask_of_loss {n : Nat} (s : Rules.Position) (live : Rules.winner s = none)
    (w : Won s.val.turn.other s n) : has (masks n).2 s :=
  (complete agree n _ s live w).2 (Player.other_ne _).symm

end Abalone.UpperSearch
