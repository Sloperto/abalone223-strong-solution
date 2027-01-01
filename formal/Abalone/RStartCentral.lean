import Abalone.RBaseGates
import Abalone.RSource

/-!
# R's central starts: the first move (2026-11-26)

The Lean side of sections 1–4 of `proofs_v2/R_START_ENTRIES.ko.md`. An R start (`RSource.admitted`,
the chapter's R₀ ∪ C) is **central** when Black holds exactly one centre or has a W1. For these
starts the chapter names one Black move, and the kernel looks at that move only.

| chapter | Lean |
|---|---|
| 1.1, R start | `RSource.admitted` (the definition of `LEMMA_R_INVARIANT`; a hypothesis here) |
| 1.3, central start | `central`, `Start` |
| 1.4, the e-frame and its nine shapes | `nineShapes` (frame: first of I, L, H, R, `RBaseGates.frameOf`) |
| 2.1, braced Black: BR3 with its W1 rows | `RBaseGates.braceRule` |
| 2.2, W1 without a brace | `w1Rule`, `rowShapes` |
| 3.1, SE | `seRule` |
| 3.2, SP | `spRule` |
| the first move on the board | `startRule`, `startMove`, `startTarget` |
| Theorem S (central starts) | `theorem_S` |
| Corollary R (central starts) | `strategy`, `first_move`, `nonloss`, `handoff_by_seven` |

`startCheck x`: if `x` is a central R start, then `startTarget x` is one of the actual moves of
`x` and it is a W1 arrival or a board of level at most 3 (`RBaseGates.level`: 0 the base, 1–3 a
gate), and Black has no immediate ejection at `x` (R leaves W0 out; this part is used only to
show that the strategy's first move is the rule's move). The kernel computes `startCheck` on every live board, one block per Black triple
(`s_abc` … `s_hij`). The move is never searched: the rule names it and the kernel confirms that
it is an actual move. `RSource.admitted` is computed as it is defined (threats, and the number
of surviving answers: Black's move, Gray's centre grab, Black's immediate reply); it is the
theorem's hypothesis, not a way to find a move. Where the rule's move is good, `admitted` is
not computed at all.

The strategy has two stages, as in the chapter: the first move by `startRule`, then the
strategy of Theorem G (`RBaseGates.gateRegion`: the gate rule's moves, then `RBaseGates.arrival`,
a non-loss strategy from the base or from a W0 or W1 board, which Theorem B and the two wins
provide; its moves are not fixed here). `handoff_by_seven`: after 7 plies both handoffs have
happened.

Not used: R's existing non-loss theorems (`RWhole…`, `RColorNonloss`, the old base and gate
modules), the search, the chapter, level and distance tables. Not proved here: starts where
Black holds no centre and has no W1 (the next unit).
-/

namespace Abalone.RStartCentral
open AbstractGame Abalone Cell10 RBaseGates

/-! ## 1.4, 2.2, 3. The rules, in the frame of each rule -/

/-- 1.4: the nine shapes of the e-frame (Black's centre on e, no brace). -/
def nineShapes : List (List Cell10) :=
  [[a,b,e], [a,c,e], [a,e,h], [a,e,i], [a,e,j], [b,c,e], [b,e,i], [b,e,j], [c,e,j]]

/-- 2.2: Black without a centre holding a and b. -/
def rowShapes : List (List Cell10) :=
  [[a,b,c], [a,b,d], [a,b,g], [a,b,h], [a,b,i], [a,b,j]]

/-- 2.2: W1 without a brace. With one centre a marble next to f steps into the empty f; without
a centre the pair ab steps onto e and f. `none`: this list has no W1 here. -/
def w1Rule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if G e || G f then none
  else if isWord bl [a,b,e] then some (go [b] [f])
  else if isWord bl [a,c,e] then some (go [c] [f])
  else if isWord bl [a,e,i] then (if G b && G c then none else some (go [i] [f]))
  else if isWord bl [a,e,j] then (if G b && G c then none else some (go [j] [f]))
  else if isWord bl [b,c,e] then some (go [c] [f])
  else if isWord bl [b,e,i] then some (go [b] [f])
  else if isWord bl [b,e,j] then some (go [j] [f])
  else if isWord bl [c,e,j] then some (if G h && G i then go [j] [f] else go [c] [f])
  else if rowShapes.any (isWord bl) then some (go [a,b] [e,f])
  else none

/-- 3.1, SE: f is empty and the W1 list gave nothing (aeh, and aei, aej against Gray's bc). -/
def seRule (bl gr : CellSet) : Option Step :=
  if isWord bl [a,e,h] || isWord bl [a,e,i] || isWord bl [a,e,j] then
    some (if !gr.has d then go [a] [d] else go [a,e] [e,i])
  else none

/-- 3.2, SP: Gray holds f. -/
def spRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [a,b,e] then some (go [b] [c])
  else if isWord bl [a,c,e] then some <|
    if !G g then go [c] [g] else if !G d then go [a] [d] else go [c] [b]
  else if isWord bl [a,e,h] then some <|
    if !G d then go [a] [d] else if G j then go [a,e] [e,i] else go [e,h] [b,e]
  else if isWord bl [a,e,i] then some <|
    if !G c && !G d then go [a] [d] else if !G h then go [i] [h] else go [i] [j]
  else if isWord bl [a,e,j] then some <|
    if !G g then go [j] [g] else if G c then go [e] [b] else go [a,e] [e,i]
  else if isWord bl [b,c,e] then some (if G i then go [c] [g] else go [b] [a])
  else if isWord bl [b,e,i] then some (if G j then go [b,e] [e,h] else go [e,i] [a,e])
  else if isWord bl [b,e,j] then some (go [b,e] [e,h])
  else if isWord bl [c,e,j] then some (if G b then go [j] [i] else go [c] [b])
  else none

/-- The first move: BR3 for a braced Black, else the W1 list, else SP or SE. -/
def startRule (bl gr : CellSet) : Option Step :=
  match braceRule bl gr with
  | some m => some m
  | none =>
    match w1Rule bl gr with
    | some m => some m
    | none => if gr.has f then spRule bl gr else seRule bl gr

def startShapes : List (List Cell10) := sevenShapes ++ nineShapes ++ rowShapes

/-- Carry the board into the first frame whose Black shape has a rule, play the rule's move there,
and carry the result back (every frame is its own inverse). -/
def startMove (x : Board) : Option Board :=
  match frameOf startShapes x.black with
  | none => none
  | some fr =>
    let u := transform fr x
    match startRule u.black u.gray with
    | none => none
    | some m => some (transform fr (m.play u))

/-- The board the rule names (or `x` itself when no rule applies; the check then fails). -/
def startTarget (x : Board) : Board := (startMove x).getD x

/-! ## The check -/

/-- 1.3: Black holds exactly one centre, or has a W1. -/
def central (x : Board) : Bool := RMemory.oneCenter x.black || RSource.safeCenter x

/-- The rule's move is an actual move and lands on a W1 arrival or on a level at most 3. -/
def good (x : Board) : Bool :=
  (RSource.targets x).contains (startTarget x) &&
    (centerSafe (startTarget x) || decide (level (startTarget x) < outside))

/-- On a central R start the rule's move is good and Black has no immediate ejection. The turn
test comes first only to skip Gray's turns quickly (`RSource.admitted` asks for Black's turn). -/
def startCheck (x : Board) : Bool :=
  !(x.turn == .first) || (good x && !RMemory.immediate x) || !central x || !RSource.admitted x

/-! ## Fast 10-bit equivalence for the kernel check -/

private theorem isWord_eq (s : CellSet) (xs : List Cell10) :
    isWord s xs = (s.encode == XFoundation.Fast10.cellsMask xs) := by
  unfold isWord
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← XFoundation.Fast10.encode_ofList]
  exact ⟨congrArg CellSet.encode, CellSet.encode_injective⟩

private theorem has_eq_mask (s : CellSet) (x : Cell10) (k : Nat) (hk : 1 <<< x.index = k) :
    s.has x = (s.encode &&& k != 0) := by
  rw [← hk]
  simpa [XFoundation.Fast10.hasCell10] using XFoundation.Fast10.hasCell10_eq s x

private def stepEnc (m : Step) : Nat × Nat × Nat × Nat :=
  (XFoundation.Fast10.cellsMask m.leave, XFoundation.Fast10.cellsMask m.enter,
   XFoundation.Fast10.cellsMask m.grayLeave, XFoundation.Fast10.cellsMask m.grayEnter)

private def play10 (m : Nat × Nat × Nat × Nat) (bm gm : Nat) : Nat × Nat :=
  (XFoundation.Fast10.replace10 bm m.1 m.2.1, XFoundation.Fast10.replace10 gm m.2.2.1 m.2.2.2)

private theorem play10_eq (m : Step) (u : Board) :
    ((m.play u).black.encode, (m.play u).gray.encode) =
      play10 (stepEnc m) u.black.encode u.gray.encode := by
  simp only [Step.play, play10, stepEnc, XFoundation.Fast10.replace_encode]

private def frameOf10 (shapes : List Nat) (bm : Nat) : Option Frame4 :=
  Frame4.all.find? fun fr => shapes.any fun w => XFoundation.Fast10.transform10 fr bm == w

private theorem find?_congr_list {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x (List.Mem.head _)]
    cases q x
    · exact ih (fun y hy => h y (List.Mem.tail _ hy))
    · rfl

private theorem frameOf_eq (shapes : List (List Cell10)) (s : CellSet) :
    frameOf shapes s = frameOf10 (shapes.map XFoundation.Fast10.cellsMask) s.encode := by
  unfold frameOf frameOf10
  apply find?_congr_list Frame4.all
  intro fr _
  rw [List.any_map]
  apply List.any_congr rfl; intro xs
  dsimp only [Function.comp_def]
  rw [isWord_eq, XFoundation.Fast10.transform_encode]

private theorem step_map_ite (c : Bool) (a b : Option Step) :
    (if c then a else b).map stepEnc = if c then a.map stepEnc else b.map stepEnc := by
  cases c <;> rfl

private theorem stepEnc_ite (c : Bool) (a b : Step) :
    stepEnc (if c then a else b) = if c then stepEnc a else stepEnc b := by
  cases c <;> rfl

private def braceRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 88 then some (
    if !(gm &&& 32 != 0) then (64, 32, 0, 0)
    else if !(gm &&& 1 != 0) && !(gm &&& 2 != 0 && gm &&& 4 != 0) then (8, 1, 0, 0)
    else if !(gm &&& 128 != 0) then (8, 128, 0, 0) else (64, 4, 0, 0))
  else if bm == 26 then some (
    if !(gm &&& 32 != 0) then (24, 48, 0, 0)
    else if !(gm &&& 64 != 0) then (24, 48, 32, 64)
    else if gm &&& 1 != 0 then (18, 144, 0, 0) else (2, 1, 0, 0))
  else if bm == 42 then some (
    if !(gm &&& 16 != 0) then (2, 16, 0, 0)
    else if gm &&& 128 != 0 && gm &&& 256 != 0 then (2, 4, 0, 0) else (34, 544, 0, 0))
  else if bm == 44 then some (
    if gm &&& 1 != 0 && gm &&& 16 != 0 then
      (if gm &&& 64 != 0 then (4, 2, 0, 0) else (4, 64, 0, 0))
    else (36, 288, 0, 0))
  else if bm == 25 then some (
    if gm &&& 4 != 0 && gm &&& 32 != 0 then
      (if !(gm &&& 64 != 0) then (24, 48, 32, 64) else (1, 2, 0, 0))
    else (17, 272, 0, 0))
  else if bm == 41 then some (
    if !(gm &&& 16 != 0) then (1, 16, 0, 0) else (1, 2, 0, 0))
  else if bm == 28 then some (
    if !(gm &&& 32 != 0) then (4, 32, 0, 0)
    else if !(gm &&& 64 != 0) && !(gm &&& 1 != 0 && gm &&& 2 != 0) then (24, 48, 32, 64)
    else if gm &&& 2 != 0 then (4, 64, 0, 0)
    else if gm == 608 then (24, 384, 0, 0)
    else (4, 2, 0, 0))
  else none

private theorem braceRule_eq (bl gr : CellSet) :
    (braceRule bl gr).map stepEnc = braceRule10 bl.encode gr.encode := by
  unfold braceRule braceRule10
  simp only [isWord_eq,
    has_eq_mask gr a 1 (by decide), has_eq_mask gr b 2 (by decide),
    has_eq_mask gr c 4 (by decide),
    has_eq_mask gr e 16 (by decide), has_eq_mask gr f 32 (by decide),
    has_eq_mask gr g 64 (by decide), has_eq_mask gr h 128 (by decide),
    has_eq_mask gr i 256 (by decide),
    show XFoundation.Fast10.cellsMask [d,e,g] = 88 by decide,
    show XFoundation.Fast10.cellsMask [b,d,e] = 26 by decide,
    show XFoundation.Fast10.cellsMask [b,d,f] = 42 by decide,
    show XFoundation.Fast10.cellsMask [c,d,f] = 44 by decide,
    show XFoundation.Fast10.cellsMask [a,d,e] = 25 by decide,
    show XFoundation.Fast10.cellsMask [a,d,f] = 41 by decide,
    show XFoundation.Fast10.cellsMask [c,d,e] = 28 by decide,
    show XFoundation.Fast10.cellsMask [f,g,j] = 608 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go, pushFG]
  simp only [show XFoundation.Fast10.cellsMask [a] = 1 by decide,
    show XFoundation.Fast10.cellsMask [b] = 2 by decide,
    show XFoundation.Fast10.cellsMask [c] = 4 by decide,
    show XFoundation.Fast10.cellsMask [d] = 8 by decide,
    show XFoundation.Fast10.cellsMask [e] = 16 by decide,
    show XFoundation.Fast10.cellsMask [f] = 32 by decide,
    show XFoundation.Fast10.cellsMask [g] = 64 by decide,
    show XFoundation.Fast10.cellsMask [h] = 128 by decide,
    show XFoundation.Fast10.cellsMask [d,e] = 24 by decide,
    show XFoundation.Fast10.cellsMask [e,f] = 48 by decide,
    show XFoundation.Fast10.cellsMask [b,e] = 18 by decide,
    show XFoundation.Fast10.cellsMask [e,h] = 144 by decide,
    show XFoundation.Fast10.cellsMask [b,f] = 34 by decide,
    show XFoundation.Fast10.cellsMask [f,j] = 544 by decide,
    show XFoundation.Fast10.cellsMask [c,f] = 36 by decide,
    show XFoundation.Fast10.cellsMask [f,i] = 288 by decide,
    show XFoundation.Fast10.cellsMask [a,e] = 17 by decide,
    show XFoundation.Fast10.cellsMask [e,i] = 272 by decide,
    show XFoundation.Fast10.cellsMask [h,i] = 384 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def rowShapes10 : List Nat := [7, 11, 67, 131, 259, 515]

private def w1Rule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if gm &&& 16 != 0 || gm &&& 32 != 0 then none
  else if bm == 19 then some (2, 32, 0, 0)
  else if bm == 21 then some (4, 32, 0, 0)
  else if bm == 273 then (if gm &&& 2 != 0 && gm &&& 4 != 0 then none else some (256, 32, 0, 0))
  else if bm == 529 then (if gm &&& 2 != 0 && gm &&& 4 != 0 then none else some (512, 32, 0, 0))
  else if bm == 22 then some (4, 32, 0, 0)
  else if bm == 274 then some (2, 32, 0, 0)
  else if bm == 530 then some (512, 32, 0, 0)
  else if bm == 532 then some (if gm &&& 128 != 0 && gm &&& 256 != 0 then (512, 32, 0, 0) else (4, 32, 0, 0))
  else if rowShapes10.any (fun w => bm == w) then some (3, 48, 0, 0)
  else none

private theorem w1Rule_eq (bl gr : CellSet) :
    (w1Rule bl gr).map stepEnc = w1Rule10 bl.encode gr.encode := by
  unfold w1Rule w1Rule10
  have hrow : rowShapes.any (isWord bl) = rowShapes10.any (fun w => bl.encode == w) := by
    have hm : rowShapes.map XFoundation.Fast10.cellsMask = rowShapes10 := by decide
    rw [← hm, List.any_map]
    apply List.any_congr rfl; intro xs; exact isWord_eq bl xs
  simp only [hrow, isWord_eq,
    has_eq_mask gr b 2 (by decide), has_eq_mask gr c 4 (by decide),
    has_eq_mask gr e 16 (by decide), has_eq_mask gr f 32 (by decide),
    has_eq_mask gr h 128 (by decide), has_eq_mask gr i 256 (by decide),
    show XFoundation.Fast10.cellsMask [a,b,e] = 19 by decide,
    show XFoundation.Fast10.cellsMask [a,c,e] = 21 by decide,
    show XFoundation.Fast10.cellsMask [a,e,i] = 273 by decide,
    show XFoundation.Fast10.cellsMask [a,e,j] = 529 by decide,
    show XFoundation.Fast10.cellsMask [b,c,e] = 22 by decide,
    show XFoundation.Fast10.cellsMask [b,e,i] = 274 by decide,
    show XFoundation.Fast10.cellsMask [b,e,j] = 530 by decide,
    show XFoundation.Fast10.cellsMask [c,e,j] = 532 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go]
  simp only [show XFoundation.Fast10.cellsMask [b] = 2 by decide,
    show XFoundation.Fast10.cellsMask [c] = 4 by decide,
    show XFoundation.Fast10.cellsMask [f] = 32 by decide,
    show XFoundation.Fast10.cellsMask [i] = 256 by decide,
    show XFoundation.Fast10.cellsMask [j] = 512 by decide,
    show XFoundation.Fast10.cellsMask [a,b] = 3 by decide,
    show XFoundation.Fast10.cellsMask [e,f] = 48 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def seRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 145 || bm == 273 || bm == 529 then
    some (if !(gm &&& 8 != 0) then (1, 8, 0, 0) else (17, 272, 0, 0))
  else none

private theorem seRule_eq (bl gr : CellSet) :
    (seRule bl gr).map stepEnc = seRule10 bl.encode gr.encode := by
  unfold seRule seRule10
  simp only [isWord_eq, has_eq_mask gr d 8 (by decide),
    show XFoundation.Fast10.cellsMask [a,e,h] = 145 by decide,
    show XFoundation.Fast10.cellsMask [a,e,i] = 273 by decide,
    show XFoundation.Fast10.cellsMask [a,e,j] = 529 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go]
  simp only [show XFoundation.Fast10.cellsMask [a] = 1 by decide,
    show XFoundation.Fast10.cellsMask [d] = 8 by decide,
    show XFoundation.Fast10.cellsMask [a,e] = 17 by decide,
    show XFoundation.Fast10.cellsMask [e,i] = 272 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def spRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 19 then some (2, 4, 0, 0)
  else if bm == 21 then some (
    if !(gm &&& 64 != 0) then (4, 64, 0, 0)
    else if !(gm &&& 8 != 0) then (1, 8, 0, 0) else (4, 2, 0, 0))
  else if bm == 145 then some (
    if !(gm &&& 8 != 0) then (1, 8, 0, 0)
    else if gm &&& 512 != 0 then (17, 272, 0, 0) else (144, 18, 0, 0))
  else if bm == 273 then some (
    if !(gm &&& 4 != 0) && !(gm &&& 8 != 0) then (1, 8, 0, 0)
    else if !(gm &&& 128 != 0) then (256, 128, 0, 0) else (256, 512, 0, 0))
  else if bm == 529 then some (
    if !(gm &&& 64 != 0) then (512, 64, 0, 0)
    else if gm &&& 4 != 0 then (16, 2, 0, 0) else (17, 272, 0, 0))
  else if bm == 22 then some (if gm &&& 256 != 0 then (4, 64, 0, 0) else (2, 1, 0, 0))
  else if bm == 274 then some (if gm &&& 512 != 0 then (18, 144, 0, 0) else (272, 17, 0, 0))
  else if bm == 530 then some (18, 144, 0, 0)
  else if bm == 532 then some (if gm &&& 2 != 0 then (512, 256, 0, 0) else (4, 2, 0, 0))
  else none

private theorem spRule_eq (bl gr : CellSet) :
    (spRule bl gr).map stepEnc = spRule10 bl.encode gr.encode := by
  unfold spRule spRule10
  simp only [isWord_eq,
    has_eq_mask gr b 2 (by decide), has_eq_mask gr c 4 (by decide),
    has_eq_mask gr d 8 (by decide), has_eq_mask gr g 64 (by decide),
    has_eq_mask gr h 128 (by decide), has_eq_mask gr i 256 (by decide),
    has_eq_mask gr j 512 (by decide),
    show XFoundation.Fast10.cellsMask [a,b,e] = 19 by decide,
    show XFoundation.Fast10.cellsMask [a,c,e] = 21 by decide,
    show XFoundation.Fast10.cellsMask [a,e,h] = 145 by decide,
    show XFoundation.Fast10.cellsMask [a,e,i] = 273 by decide,
    show XFoundation.Fast10.cellsMask [a,e,j] = 529 by decide,
    show XFoundation.Fast10.cellsMask [b,c,e] = 22 by decide,
    show XFoundation.Fast10.cellsMask [b,e,i] = 274 by decide,
    show XFoundation.Fast10.cellsMask [b,e,j] = 530 by decide,
    show XFoundation.Fast10.cellsMask [c,e,j] = 532 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go]
  simp only [show XFoundation.Fast10.cellsMask [a] = 1 by decide,
    show XFoundation.Fast10.cellsMask [b] = 2 by decide,
    show XFoundation.Fast10.cellsMask [c] = 4 by decide,
    show XFoundation.Fast10.cellsMask [d] = 8 by decide,
    show XFoundation.Fast10.cellsMask [e] = 16 by decide,
    show XFoundation.Fast10.cellsMask [g] = 64 by decide,
    show XFoundation.Fast10.cellsMask [h] = 128 by decide,
    show XFoundation.Fast10.cellsMask [i] = 256 by decide,
    show XFoundation.Fast10.cellsMask [j] = 512 by decide,
    show XFoundation.Fast10.cellsMask [a,e] = 17 by decide,
    show XFoundation.Fast10.cellsMask [b,e] = 18 by decide,
    show XFoundation.Fast10.cellsMask [e,h] = 144 by decide,
    show XFoundation.Fast10.cellsMask [e,i] = 272 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def startRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match braceRule10 bm gm with
  | some m => some m
  | none =>
    match w1Rule10 bm gm with
    | some m => some m
    | none => if gm &&& 32 != 0 then spRule10 bm gm else seRule10 bm gm

private theorem startRule_eq (bl gr : CellSet) :
    (startRule bl gr).map stepEnc = startRule10 bl.encode gr.encode := by
  unfold startRule startRule10
  rw [← braceRule_eq, ← w1Rule_eq, ← spRule_eq, ← seRule_eq, has_eq_mask gr f 32 (by decide)]
  cases braceRule bl gr with
  | some m => rfl
  | none =>
    cases w1Rule bl gr with
    | some m => rfl
    | none => cases (gr.encode &&& 32 != 0) <;> rfl

private def startShapes10 : List Nat :=
  [88, 26, 42, 44, 25, 41, 28,
   19, 21, 145, 273, 529, 22, 274, 530, 532,
   7, 11, 67, 131, 259, 515]

private def startMove10 (bm gm : Nat) : Option (Nat × Nat) :=
  match frameOf10 startShapes10 bm with
  | none => none
  | some fr =>
    let ub := XFoundation.Fast10.transform10 fr bm
    let ug := XFoundation.Fast10.transform10 fr gm
    match startRule10 ub ug with
    | none => none
    | some m =>
      let (nb, ng) := play10 m ub ug
      some (XFoundation.Fast10.transform10 fr nb, XFoundation.Fast10.transform10 fr ng)

private theorem startMove_eq (x : Board) :
    (startMove x).map (fun y => (y.black.encode, y.gray.encode, y.turn)) =
      (startMove10 x.black.encode x.gray.encode).map (fun p => (p.1, p.2, Player.second)) := by
  unfold startMove startMove10
  have hsh : startShapes.map XFoundation.Fast10.cellsMask = startShapes10 := by decide
  rw [frameOf_eq, hsh]
  cases frameOf10 startShapes10 x.black.encode with
  | none => rfl
  | some fr =>
    dsimp only [transform]
    have hr := startRule_eq (x.black.transform fr) (x.gray.transform fr)
    rw [XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode] at hr
    rw [← hr]
    cases startRule (x.black.transform fr) (x.gray.transform fr) with
    | none => rfl
    | some m =>
      simp only [Option.map_some, XFoundation.Fast10.transform_encode]
      have hp := play10_eq m ⟨x.black.transform fr, x.gray.transform fr, x.turn⟩
      dsimp only at hp
      rw [XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode] at hp
      simp only [Step.play] at hp ⊢
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      dsimp only [play10] at h1 h2 ⊢
      rw [h1, h2]

private def sevenShapes10 : List Nat := [88, 26, 42, 44, 25, 41, 28]

private def preBlockRows10 : List (Nat × List Nat) :=
  [(25, [98, 290, 578, 548]),
   (28, [97, 546, 322, 578, 770, 608]),
   (41, [82, 146, 530, 84, 148, 532, 208, 656, 194, 322, 386, 642, 770, 388, 448, 896])]

private def preBlock10 (bm gm : Nat) : Bool :=
  match frameOf10 sevenShapes10 bm with
  | none => false
  | some fr =>
    let ub := XFoundation.Fast10.transform10 fr bm
    let ug := XFoundation.Fast10.transform10 fr gm
    preBlockRows10.any fun row => ub == row.1 && row.2.any (fun w => ug == w)

private theorem preBlock_eq (x : Board) :
    preBlock x = preBlock10 x.black.encode x.gray.encode := by
  unfold preBlock preBlock10
  have hsh : sevenShapes.map XFoundation.Fast10.cellsMask = sevenShapes10 := by decide
  rw [frameOf_eq, hsh]
  cases frameOf10 sevenShapes10 x.black.encode with
  | none => rfl
  | some fr =>
    dsimp only [transform]
    have hrows : preBlockRows.map (fun r => (XFoundation.Fast10.cellsMask r.1, r.2.map XFoundation.Fast10.cellsMask)) = preBlockRows10 := by decide
    rw [← hrows, List.any_map]
    apply List.any_congr rfl; intro row
    dsimp only [Function.comp_def]
    rw [isWord_eq, XFoundation.Fast10.transform_encode, List.any_map]
    congr 1
    apply List.any_congr rfl; intro xs
    dsimp only [Function.comp_def]
    rw [isWord_eq, XFoundation.Fast10.transform_encode]

private def centerPush10 (bm gm : Nat) : Option (Nat × Nat) :=
  if (bm &&& 16 != 0) && (gm &&& 32 != 0) && (gm &&& 64 != 0) && !(bm &&& 8 != 0) && !(gm &&& 8 != 0) then
    some (XFoundation.Fast10.replace10 bm 16 8, XFoundation.Fast10.replace10 gm 64 16)
  else if (bm &&& 32 != 0) && (gm &&& 8 != 0) && (gm &&& 16 != 0) && !(bm &&& 64 != 0) && !(gm &&& 64 != 0) then
    some (XFoundation.Fast10.replace10 bm 32 64, XFoundation.Fast10.replace10 gm 8 32)
  else none

private def permittedSecond10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm && !XFoundation.Fast10.imm10 gm bm &&
    !XFoundation.Fast10.bothCenters10 gm &&
    (match centerPush10 bm gm with
     | none => true
     | some (nb, ng) => XFoundation.Fast10.imm10 nb ng)

private theorem permitted_eq (x : Board) (ht : x.turn = .second) :
    permitted x = permittedSecond10 x.black.encode x.gray.encode := by
  unfold permitted permittedSecond10
  rcases x with ⟨bl, gr, tu⟩
  dsimp only at ht ⊢; subst ht
  simp only [beq_self_eq_true, Bool.and_true, XFoundation.Fast10.liveBoard_eq,
    XFoundation.Fast10.immediate_second_eq, XFoundation.Fast10.bothCenters_eq]
  have hcp : (centerPush ⟨bl, gr, .second⟩).map (fun y => (y.black.encode, y.gray.encode, y.turn)) =
      (centerPush10 bl.encode gr.encode).map (fun p => (p.1, p.2, Player.first)) := by
    unfold centerPush centerPush10
    simp only [has_eq_mask bl e 16 (by decide), has_eq_mask gr f 32 (by decide),
      has_eq_mask gr g 64 (by decide), has_eq_mask bl d 8 (by decide),
      has_eq_mask gr d 8 (by decide), has_eq_mask bl f 32 (by decide),
      has_eq_mask bl g 64 (by decide), has_eq_mask gr e 16 (by decide)]
    cases ((bl.encode &&& 16 != 0) && (gr.encode &&& 32 != 0) && (gr.encode &&& 64 != 0) &&
        !(bl.encode &&& 8 != 0) && !(gr.encode &&& 8 != 0)) with
    | true =>
      simp only [↓reduceIte, Option.map_some, XFoundation.Fast10.replace_encode]
      simp only [show XFoundation.Fast10.cellsMask [e] = 16 by decide,
        show XFoundation.Fast10.cellsMask [d] = 8 by decide,
        show XFoundation.Fast10.cellsMask [g] = 64 by decide]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ((bl.encode &&& 32 != 0) && (gr.encode &&& 8 != 0) && (gr.encode &&& 16 != 0) &&
          !(bl.encode &&& 64 != 0) && !(gr.encode &&& 64 != 0)) with
      | true =>
        simp only [↓reduceIte, Option.map_some, XFoundation.Fast10.replace_encode]
        simp only [show XFoundation.Fast10.cellsMask [f] = 32 by decide,
          show XFoundation.Fast10.cellsMask [g] = 64 by decide,
          show XFoundation.Fast10.cellsMask [d] = 8 by decide]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
  congr 1
  cases h : centerPush ⟨bl, gr, .second⟩ with
  | none =>
    rw [h] at hcp
    cases h10 : centerPush10 bl.encode gr.encode with
    | none => rfl
    | some p => rw [h10] at hcp; simp at hcp
  | some y =>
    rw [h] at hcp
    cases h10 : centerPush10 bl.encode gr.encode with
    | none => rw [h10] at hcp; simp at hcp
    | some p =>
      rw [h10] at hcp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcp
      dsimp only
      rw [XFoundation.Fast10.immediate_eq, hcp.2.2]
      simp only [beq_self_eq_true, ↓reduceIte, hcp.1, hcp.2.1]

private def cycles10 : List (Nat × Nat) := [(769, 152), (97, 26), (769, 146), (21, 552), (19, 104)]

private def cycleSecond10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm &&
    Frame4.all.any fun fr =>
      let ub := XFoundation.Fast10.transform10 fr bm
      let ug := XFoundation.Fast10.transform10 fr gm
      cycles10.any fun row => ub == row.1 && ug == row.2

private theorem cycle_eq (x : Board) (ht : x.turn = .second) :
    cycle x = cycleSecond10 x.black.encode x.gray.encode := by
  unfold cycle cycleSecond10
  rcases x with ⟨bl, gr, tu⟩
  dsimp only at ht ⊢; subst ht
  simp only [beq_self_eq_true, Bool.and_true, XFoundation.Fast10.liveBoard_eq]
  congr 1
  apply List.any_congr rfl; intro fr
  have hcy : cycles.map (fun r => (XFoundation.Fast10.cellsMask r.1, XFoundation.Fast10.cellsMask r.2)) = cycles10 := by decide
  rw [← hcy, List.any_map]
  apply List.any_congr rfl; intro row
  dsimp only [Function.comp_def, transform]
  rw [isWord_eq, isWord_eq, XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode]

private def anyGate10 (bm gm : Nat) : Bool :=
  Frame4.all.any fun fr =>
    let ub := XFoundation.Fast10.transform10 fr bm
    let ug := XFoundation.Fast10.transform10 fr gm
    (ub == 21 && !(ug == 578 || ug == 832)) ||
    (ub == 289 && (ug &&& 16 != 0 && !(ug &&& 8 != 0) && !(ug &&& 128 != 0))) ||
    (ub == 35 && (ug &&& 4 != 0 || ug &&& 64 != 0)) ||
    (ub == 19 && (ug &&& 8 != 0 || ug == 100)) ||
    (ub == 529 && !(ug == 322)) ||
    (ub == 145 && !(ug == 546 || ug == 292 || ug == 580)) ||
    (ub == 274 && !(ug == 580))

private theorem anyGate_eq (x : Board) :
    gates.any (gateAt x) = anyGate10 x.black.encode x.gray.encode := by
  have hfr_eq (fr : Frame4) :
      (gates.any fun gt => isWord (x.black.transform fr) gt.shape && gt.cond (x.gray.transform fr)) =
      let ub := XFoundation.Fast10.transform10 fr x.black.encode
      let ug := XFoundation.Fast10.transform10 fr x.gray.encode
      (ub == 21 && !(ug == 578 || ug == 832)) ||
      (ub == 289 && (ug &&& 16 != 0 && !(ug &&& 8 != 0) && !(ug &&& 128 != 0))) ||
      (ub == 35 && (ug &&& 4 != 0 || ug &&& 64 != 0)) ||
      (ub == 19 && (ug &&& 8 != 0 || ug == 100)) ||
      (ub == 529 && !(ug == 322)) ||
      (ub == 145 && !(ug == 546 || ug == 292 || ug == 580)) ||
      (ub == 274 && !(ug == 580)) := by
    simp only [gates, List.any_cons, List.any_nil, Bool.or_false, isWord_eq,
      XFoundation.Fast10.transform_encode,
      has_eq_mask (x.gray.transform fr) c 4 (by decide),
      has_eq_mask (x.gray.transform fr) d 8 (by decide),
      has_eq_mask (x.gray.transform fr) e 16 (by decide),
      has_eq_mask (x.gray.transform fr) g 64 (by decide),
      has_eq_mask (x.gray.transform fr) h 128 (by decide),
      show XFoundation.Fast10.cellsMask [a,c,e] = 21 by decide,
      show XFoundation.Fast10.cellsMask [b,g,j] = 578 by decide,
      show XFoundation.Fast10.cellsMask [g,i,j] = 832 by decide,
      show XFoundation.Fast10.cellsMask [a,f,i] = 289 by decide,
      show XFoundation.Fast10.cellsMask [a,b,f] = 35 by decide,
      show XFoundation.Fast10.cellsMask [a,b,e] = 19 by decide,
      show XFoundation.Fast10.cellsMask [c,f,g] = 100 by decide,
      show XFoundation.Fast10.cellsMask [a,e,j] = 529 by decide,
      show XFoundation.Fast10.cellsMask [b,g,i] = 322 by decide,
      show XFoundation.Fast10.cellsMask [a,e,h] = 145 by decide,
      show XFoundation.Fast10.cellsMask [b,f,j] = 546 by decide,
      show XFoundation.Fast10.cellsMask [c,f,i] = 292 by decide,
      show XFoundation.Fast10.cellsMask [c,g,j] = 580 by decide,
      show XFoundation.Fast10.cellsMask [b,e,i] = 274 by decide,
      Bool.or_assoc]
  unfold anyGate10
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, gateAt]
  constructor
  · rintro ⟨gt, hgt, fr, hfr, hm⟩
    exact ⟨fr, hfr, by rw [← hfr_eq fr]; exact List.any_eq_true.mpr ⟨gt, hgt, hm⟩⟩
  · rintro ⟨fr, hfr, hm⟩
    rw [← hfr_eq fr] at hm
    obtain ⟨gt, hgt, hgm⟩ := List.any_eq_true.mp hm
    exact ⟨gt, hgt, fr, hfr, hgm⟩

private def centerSafe10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm && XFoundation.Fast10.bothCenters10 bm && !XFoundation.Fast10.imm10 gm bm

private theorem centerSafe_eq (x : Board) (ht : x.turn = .second) :
    centerSafe x = centerSafe10 x.black.encode x.gray.encode := by
  unfold centerSafe centerSafe10
  rcases x with ⟨bl, gr, tu⟩
  dsimp only at ht ⊢; subst ht
  simp only [beq_self_eq_true, Bool.and_true, XFoundation.Fast10.liveBoard_eq,
    XFoundation.Fast10.bothCenters_eq, XFoundation.Fast10.immediate_second_eq]

private def levelLt410 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm &&
    (cycleSecond10 bm gm ||
      (permittedSecond10 bm gm &&
        ((XFoundation.Fast10.oneCenter10 bm && XFoundation.Fast10.supported10 bm && !preBlock10 bm gm) ||
          anyGate10 bm gm)))

private theorem level_lt_outside_eq (x : Board) (ht : x.turn = .second) :
    decide (level x < outside) = levelLt410 x.black.encode x.gray.encode := by
  unfold level outside levelLt410
  have hl : Rules.liveBoard x = XFoundation.Fast10.live10 x.black.encode x.gray.encode :=
    XFoundation.Fast10.liveBoard_eq x
  simp only [ht, beq_self_eq_true, Bool.and_true, hl]
  cases hl10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    unfold base braceBase braced
    rw [permitted_eq x ht, cycle_eq x ht, preBlock_eq x,
      XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.supported_eq]
    cases hc : cycleSecond10 x.black.encode x.gray.encode with
    | true => simp
    | false =>
      simp only [Bool.or_false, Bool.false_or]
      cases hp : permittedSecond10 x.black.encode x.gray.encode with
      | false => simp
      | true =>
        simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hb : (XFoundation.Fast10.oneCenter10 x.black.encode &&
            XFoundation.Fast10.supported10 x.black.encode && !preBlock10 x.black.encode x.gray.encode) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          have hfold : ∀ (gs : List Gate) (acc : Nat), (∀ g ∈ gs, g.height < 4) →
              decide (gs.foldl (fun m gt => if gateAt x gt then min m gt.height else m) acc < 4) =
                (decide (acc < 4) || gs.any (gateAt x)) := by
            intro gs
            induction gs with
            | nil => intro acc _; simp only [List.foldl_nil, List.any_nil, Bool.or_false]; rfl
            | cons g rest ih =>
              intro acc hgs
              rw [List.foldl_cons, ih _ (fun q hq => hgs q (List.Mem.tail _ hq)), List.any_cons]
              have hg4 : g.height < 4 := hgs g (List.Mem.head _)
              cases gateAt x g with
              | false => simp
              | true =>
                simp only [↓reduceIte, Bool.true_or, Bool.or_true]
                have hmin : min acc g.height < 4 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hg4
                simp [hmin]
          have h4 := hfold gates 4 (by intro g hg; simp [gates] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          rw [h4, anyGate_eq x]; simp

private def excSeeds10 : List (Nat × Nat) := [(265, 548), (145, 548), (161, 88)]
private def bridgeSeeds10 : List (Nat × Nat) := [(21, 98), (21, 224), (515, 352)]

private def rSourceAdmitted10 (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.inOrbit10 bridgeSeeds10 bm gm then true
  else if XFoundation.Fast10.imm10 bm gm || XFoundation.Fast10.bothCenters10 bm ||
      XFoundation.Fast10.bothCenters10 gm then false
  else
    let vc := XFoundation.Fast10.victimsCount10 bm gm
    let scG := XFoundation.Fast10.safeCenter10 gm bm
    if 2 ≤ vc then false
    else if vc != 0 then
      if scG then decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
      else !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm && XFoundation.Fast10.hasAnswer10 bm gm
    else if scG then decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
    else !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm && XFoundation.Fast10.hasAnswer10 bm gm

private theorem rSource_admitted_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (ht : s.val.turn = .first) :
    RSource.admitted s.val = rSourceAdmitted10 s.val.black.encode s.val.gray.encode := by
  have hsafe (t : Board) (htlive : Rules.liveBoard t = true) :
      RSource.safeCenter t = XFoundation.Fast10.safeCenter10 (Rules.own t).encode (Rules.opponent t).encode := by
    unfold RSource.safeCenter RSource.targets RSource.moverCenters
    simp only [dite_eq_left htlive]
    exact XFoundation.Fast10.safeCenter10_eq
      ⟨t, by simp only [Rules.validBoard, htlive, Bool.true_or]⟩ htlive
  have hscG : RSource.safeCenter (Rules.flipBoard s.val) =
      XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode := by
    have hfl : Rules.liveBoard (Rules.flipBoard s.val) = true := hlive
    rw [hsafe _ hfl]
    simp [Rules.flipBoard, Rules.own, Rules.opponent, ht, Player.other]
  have hvac : (RSource.victims s.val).length =
      XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode :=
    XFoundation.Fast10.victimsCount10_eq s.val.black s.val.gray
  have hanc : RSource.answerCount s.val =
      XFoundation.Fast10.answerCount10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.answerCount RSource.answers RSource.targets
    simp only [dite_eq_left hlive]
    exact XFoundation.Fast10.answerCount10_eq s hlive ht RSource.safeCenter hsafe
  have hexc : RSource.isException s.val =
      XFoundation.Fast10.inOrbit10 excSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.isException RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.exceptionSeeds s.val (by
      intro sd hsd; simp [RSource.exceptionSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.exceptionSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        excSeeds10 := by decide
    rw [hseeds]
  have hbr : RSource.bridge s.val =
      XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.bridge RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.bridgeSeeds s.val (by
      intro sd hsd; simp [RSource.bridgeSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.bridgeSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        bridgeSeeds10 := by decide
    rw [hseeds]
  unfold RSource.admitted rSourceAdmitted10
  simp only [hlive, ht, beq_self_eq_true, Bool.true_and, hbr]
  cases XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode with
  | true => simp
  | false =>
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    unfold RSource.r0 RSource.category RSource.w0 RSource.l0
    simp only [hlive, ht, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, XFoundation.Fast10.immediate_eq, XFoundation.Fast10.bothCenters_eq]
    cases (XFoundation.Fast10.imm10 s.val.black.encode s.val.gray.encode ||
        XFoundation.Fast10.bothCenters10 s.val.black.encode) with
    | true => simp
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases XFoundation.Fast10.bothCenters10 s.val.gray.encode with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (!(RSource.victims s.val).isEmpty) =
            (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) := by
          rw [← hvac]
          cases RSource.victims s.val <;> rfl
        rw [hvac, hne, hscG]
        by_cases h2 : 2 ≤ XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) <;>
          cases XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode <;>
          simp only [↓reduceIte, Bool.false_eq_true, hexc, hanc, XFoundation.Fast10.one_le_answerCount10_eq]

private def central10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 bm || XFoundation.Fast10.safeCenter10 bm gm

private def good10 (bm gm : Nat) : Bool :=
  match startMove10 bm gm with
  | none => false
  | some (tb, tg) =>
    XFoundation.Fast10.hasTarget10 bm gm tb tg && (centerSafe10 tb tg || levelLt410 tb tg)

private def startCheck10 (bm gm : Nat) : Bool :=
  if !XFoundation.Fast10.live10 bm gm then true
  else (good10 bm gm && !XFoundation.Fast10.imm10 bm gm) || !central10 bm gm || !rSourceAdmitted10 bm gm

private theorem startCheck_eq (bl gr : CellSet) :
    startCheck ⟨bl, gr, .first⟩ = startCheck10 bl.encode gr.encode := by
  unfold startCheck startCheck10
  by_cases hlive : Rules.liveBoard ⟨bl, gr, .first⟩ = true
  · have hl10 : XFoundation.Fast10.live10 bl.encode gr.encode = true := by
      rwa [XFoundation.Fast10.liveBoard_eq] at hlive
    let p : Rules.Position := ⟨⟨bl, gr, .first⟩, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩
    have hsc : RSource.safeCenter ⟨bl, gr, .first⟩ = XFoundation.Fast10.safeCenter10 bl.encode gr.encode := by
      unfold RSource.safeCenter RSource.targets RSource.moverCenters
      simp only [dite_eq_left hlive]
      exact XFoundation.Fast10.safeCenter10_eq p hlive
    have hcen : central ⟨bl, gr, .first⟩ = central10 bl.encode gr.encode := by
      unfold central central10; rw [XFoundation.Fast10.oneCenter_eq, hsc]
    have hgood : good ⟨bl, gr, .first⟩ = good10 bl.encode gr.encode := by
      unfold good good10 startTarget
      have hsm := startMove_eq ⟨bl, gr, .first⟩
      cases hm : startMove ⟨bl, gr, .first⟩ with
      | none =>
        rw [hm] at hsm
        cases h10 : startMove10 bl.encode gr.encode with
        | some pr => rw [h10] at hsm; simp at hsm
        | none =>
          simp only [Option.getD_none, centerSafe, level, ↓reduceIte,
            show (Player.first == Player.second) = false from rfl, Bool.and_false,
            Bool.false_and, Bool.not_false,
            decide_eq_false (Nat.lt_irrefl outside), Bool.or_false]
      | some y =>
        rw [hm] at hsm
        cases h10 : startMove10 bl.encode gr.encode with
        | none => rw [h10] at hsm; simp at hsm
        | some pr =>
          rw [h10] at hsm
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsm
          simp only [Option.getD_some]
          have hmem : (RSource.targets ⟨bl, gr, .first⟩).contains y =
              XFoundation.Fast10.hasTarget10 bl.encode gr.encode pr.1 pr.2 := by
            unfold RSource.targets
            simp only [dite_eq_left hlive]
            rw [XFoundation.Fast10.contains_eraseDups_successors_eq p hlive y]
            simp [p, Rules.own, Rules.opponent, Player.other, hsm.1, hsm.2.1, hsm.2.2]
          rw [hmem, centerSafe_eq y hsm.2.2, level_lt_outside_eq y hsm.2.2, hsm.1, hsm.2.1]
    have hadm := rSource_admitted_eq p hlive rfl
    dsimp only [p] at hadm
    simp only [hl10, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.not_true, Bool.false_or, hgood, hcen, XFoundation.Fast10.immediate_first_eq, hadm]
  · have hl10 : XFoundation.Fast10.live10 bl.encode gr.encode = false := by
      cases h : XFoundation.Fast10.live10 bl.encode gr.encode
      · rfl
      · exfalso; apply hlive; rwa [XFoundation.Fast10.liveBoard_eq]
    have hna : RSource.admitted ⟨bl, gr, .first⟩ = false := by
      cases h : Rules.liveBoard ⟨bl, gr, .first⟩
      · simp [RSource.admitted, h]
      · exact absurd h hlive
    simp [hl10, hna]

private def rowAllStart10 (bm : Nat) : Bool :=
  XFoundation.Fast10.tripleMasks.all (startCheck10 bm)

private theorem rowAllStart10_eq (bl : CellSet) :
    rowAll startCheck bl = rowAllStart10 bl.encode := by
  unfold rowAll rowAllStart10
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  suffices ∀ (l : List Nat), (∀ gm ∈ l, gm ∈ XFoundation.Fast10.tripleMasks) →
      (l.all fun gm => ([Player.first, Player.second].all fun tn => startCheck ⟨bl, CellSet.decode gm, tn⟩)) =
      (l.all fun gm => startCheck10 bl.encode gm) from
    this XFoundation.Fast10.tripleMasks (fun _ h => h)
  intro l hl
  induction l with
  | nil => rfl
  | cons gm rest ih =>
    rw [List.all_cons, List.all_cons, ih (fun g hg => hl g (List.Mem.tail _ hg))]
    congr 1
    have hlt := XFoundation.Fast10.tripleMasks_lt (hl gm (List.Mem.head _))
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have hsec : startCheck ⟨bl, CellSet.decode gm, .second⟩ = true := by rfl
    rw [hsec, Bool.and_true, startCheck_eq, XFoundation.Fast10.encode_decode gm hlt]

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private theorem chunk0 : ((XFoundation.Fast10.tripleMasks.take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk1 : (((XFoundation.Fast10.tripleMasks.drop 10).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk2 : (((XFoundation.Fast10.tripleMasks.drop 20).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk3 : (((XFoundation.Fast10.tripleMasks.drop 30).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk4 : (((XFoundation.Fast10.tripleMasks.drop 40).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk5 : (((XFoundation.Fast10.tripleMasks.drop 50).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk6 : (((XFoundation.Fast10.tripleMasks.drop 60).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk7 : (((XFoundation.Fast10.tripleMasks.drop 70).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk8 : (((XFoundation.Fast10.tripleMasks.drop 80).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk9 : (((XFoundation.Fast10.tripleMasks.drop 90).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk10 : (((XFoundation.Fast10.tripleMasks.drop 100).take 10).all rowAllStart10) = true := by decide +kernel
private theorem chunk11 : (((XFoundation.Fast10.tripleMasks.drop 110).take 10).all rowAllStart10) = true := by decide +kernel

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

private theorem all_start10_ok : XFoundation.Fast10.tripleMasks.all rowAllStart10 = true :=
  all_of_chunks rowAllStart10 XFoundation.Fast10.tripleMasks (by decide)
    chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 chunk8 chunk9 chunk10 chunk11

private theorem s_fast (xs : List Cell10) (bm : Nat)
    (hm : XFoundation.Fast10.cellsMask xs = bm)
    (hc : XFoundation.Fast10.tripleMasks.contains bm = true) :
    rowAll startCheck (CellSet.ofList xs) = true := by
  rw [rowAllStart10_eq, XFoundation.Fast10.encode_ofList, hm]
  exact List.all_eq_true.mp all_start10_ok bm (List.contains_iff_mem.mp hc)

/-! ## The kernel check, one block per Black triple -/

theorem s_abc : rowAll startCheck (CellSet.ofList [a,b,c]) = true := s_fast [a,b,c] 7 (by decide +kernel) (by decide +kernel)
theorem s_abd : rowAll startCheck (CellSet.ofList [a,b,d]) = true := s_fast [a,b,d] 11 (by decide +kernel) (by decide +kernel)
theorem s_abe : rowAll startCheck (CellSet.ofList [a,b,e]) = true := s_fast [a,b,e] 19 (by decide +kernel) (by decide +kernel)
theorem s_abf : rowAll startCheck (CellSet.ofList [a,b,f]) = true := s_fast [a,b,f] 35 (by decide +kernel) (by decide +kernel)
theorem s_abg : rowAll startCheck (CellSet.ofList [a,b,g]) = true := s_fast [a,b,g] 67 (by decide +kernel) (by decide +kernel)
theorem s_abh : rowAll startCheck (CellSet.ofList [a,b,h]) = true := s_fast [a,b,h] 131 (by decide +kernel) (by decide +kernel)
theorem s_abi : rowAll startCheck (CellSet.ofList [a,b,i]) = true := s_fast [a,b,i] 259 (by decide +kernel) (by decide +kernel)
theorem s_abj : rowAll startCheck (CellSet.ofList [a,b,j]) = true := s_fast [a,b,j] 515 (by decide +kernel) (by decide +kernel)
theorem s_acd : rowAll startCheck (CellSet.ofList [a,c,d]) = true := s_fast [a,c,d] 13 (by decide +kernel) (by decide +kernel)
theorem s_ace : rowAll startCheck (CellSet.ofList [a,c,e]) = true := s_fast [a,c,e] 21 (by decide +kernel) (by decide +kernel)
theorem s_acf : rowAll startCheck (CellSet.ofList [a,c,f]) = true := s_fast [a,c,f] 37 (by decide +kernel) (by decide +kernel)
theorem s_acg : rowAll startCheck (CellSet.ofList [a,c,g]) = true := s_fast [a,c,g] 69 (by decide +kernel) (by decide +kernel)
theorem s_ach : rowAll startCheck (CellSet.ofList [a,c,h]) = true := s_fast [a,c,h] 133 (by decide +kernel) (by decide +kernel)
theorem s_aci : rowAll startCheck (CellSet.ofList [a,c,i]) = true := s_fast [a,c,i] 261 (by decide +kernel) (by decide +kernel)
theorem s_acj : rowAll startCheck (CellSet.ofList [a,c,j]) = true := s_fast [a,c,j] 517 (by decide +kernel) (by decide +kernel)
theorem s_ade : rowAll startCheck (CellSet.ofList [a,d,e]) = true := s_fast [a,d,e] 25 (by decide +kernel) (by decide +kernel)
theorem s_adf : rowAll startCheck (CellSet.ofList [a,d,f]) = true := s_fast [a,d,f] 41 (by decide +kernel) (by decide +kernel)
theorem s_adg : rowAll startCheck (CellSet.ofList [a,d,g]) = true := s_fast [a,d,g] 73 (by decide +kernel) (by decide +kernel)
theorem s_adh : rowAll startCheck (CellSet.ofList [a,d,h]) = true := s_fast [a,d,h] 137 (by decide +kernel) (by decide +kernel)
theorem s_adi : rowAll startCheck (CellSet.ofList [a,d,i]) = true := s_fast [a,d,i] 265 (by decide +kernel) (by decide +kernel)
theorem s_adj : rowAll startCheck (CellSet.ofList [a,d,j]) = true := s_fast [a,d,j] 521 (by decide +kernel) (by decide +kernel)
theorem s_aef : rowAll startCheck (CellSet.ofList [a,e,f]) = true := s_fast [a,e,f] 49 (by decide +kernel) (by decide +kernel)
theorem s_aeg : rowAll startCheck (CellSet.ofList [a,e,g]) = true := s_fast [a,e,g] 81 (by decide +kernel) (by decide +kernel)
theorem s_aeh : rowAll startCheck (CellSet.ofList [a,e,h]) = true := s_fast [a,e,h] 145 (by decide +kernel) (by decide +kernel)
theorem s_aei : rowAll startCheck (CellSet.ofList [a,e,i]) = true := s_fast [a,e,i] 273 (by decide +kernel) (by decide +kernel)
theorem s_aej : rowAll startCheck (CellSet.ofList [a,e,j]) = true := s_fast [a,e,j] 529 (by decide +kernel) (by decide +kernel)
theorem s_afg : rowAll startCheck (CellSet.ofList [a,f,g]) = true := s_fast [a,f,g] 97 (by decide +kernel) (by decide +kernel)
theorem s_afh : rowAll startCheck (CellSet.ofList [a,f,h]) = true := s_fast [a,f,h] 161 (by decide +kernel) (by decide +kernel)
theorem s_afi : rowAll startCheck (CellSet.ofList [a,f,i]) = true := s_fast [a,f,i] 289 (by decide +kernel) (by decide +kernel)
theorem s_afj : rowAll startCheck (CellSet.ofList [a,f,j]) = true := s_fast [a,f,j] 545 (by decide +kernel) (by decide +kernel)
theorem s_agh : rowAll startCheck (CellSet.ofList [a,g,h]) = true := s_fast [a,g,h] 193 (by decide +kernel) (by decide +kernel)
theorem s_agi : rowAll startCheck (CellSet.ofList [a,g,i]) = true := s_fast [a,g,i] 321 (by decide +kernel) (by decide +kernel)
theorem s_agj : rowAll startCheck (CellSet.ofList [a,g,j]) = true := s_fast [a,g,j] 577 (by decide +kernel) (by decide +kernel)
theorem s_ahi : rowAll startCheck (CellSet.ofList [a,h,i]) = true := s_fast [a,h,i] 385 (by decide +kernel) (by decide +kernel)
theorem s_ahj : rowAll startCheck (CellSet.ofList [a,h,j]) = true := s_fast [a,h,j] 641 (by decide +kernel) (by decide +kernel)
theorem s_aij : rowAll startCheck (CellSet.ofList [a,i,j]) = true := s_fast [a,i,j] 769 (by decide +kernel) (by decide +kernel)
theorem s_bcd : rowAll startCheck (CellSet.ofList [b,c,d]) = true := s_fast [b,c,d] 14 (by decide +kernel) (by decide +kernel)
theorem s_bce : rowAll startCheck (CellSet.ofList [b,c,e]) = true := s_fast [b,c,e] 22 (by decide +kernel) (by decide +kernel)
theorem s_bcf : rowAll startCheck (CellSet.ofList [b,c,f]) = true := s_fast [b,c,f] 38 (by decide +kernel) (by decide +kernel)
theorem s_bcg : rowAll startCheck (CellSet.ofList [b,c,g]) = true := s_fast [b,c,g] 70 (by decide +kernel) (by decide +kernel)
theorem s_bch : rowAll startCheck (CellSet.ofList [b,c,h]) = true := s_fast [b,c,h] 134 (by decide +kernel) (by decide +kernel)
theorem s_bci : rowAll startCheck (CellSet.ofList [b,c,i]) = true := s_fast [b,c,i] 262 (by decide +kernel) (by decide +kernel)
theorem s_bcj : rowAll startCheck (CellSet.ofList [b,c,j]) = true := s_fast [b,c,j] 518 (by decide +kernel) (by decide +kernel)
theorem s_bde : rowAll startCheck (CellSet.ofList [b,d,e]) = true := s_fast [b,d,e] 26 (by decide +kernel) (by decide +kernel)
theorem s_bdf : rowAll startCheck (CellSet.ofList [b,d,f]) = true := s_fast [b,d,f] 42 (by decide +kernel) (by decide +kernel)
theorem s_bdg : rowAll startCheck (CellSet.ofList [b,d,g]) = true := s_fast [b,d,g] 74 (by decide +kernel) (by decide +kernel)
theorem s_bdh : rowAll startCheck (CellSet.ofList [b,d,h]) = true := s_fast [b,d,h] 138 (by decide +kernel) (by decide +kernel)
theorem s_bdi : rowAll startCheck (CellSet.ofList [b,d,i]) = true := s_fast [b,d,i] 266 (by decide +kernel) (by decide +kernel)
theorem s_bdj : rowAll startCheck (CellSet.ofList [b,d,j]) = true := s_fast [b,d,j] 522 (by decide +kernel) (by decide +kernel)
theorem s_bef : rowAll startCheck (CellSet.ofList [b,e,f]) = true := s_fast [b,e,f] 50 (by decide +kernel) (by decide +kernel)
theorem s_beg : rowAll startCheck (CellSet.ofList [b,e,g]) = true := s_fast [b,e,g] 82 (by decide +kernel) (by decide +kernel)
theorem s_beh : rowAll startCheck (CellSet.ofList [b,e,h]) = true := s_fast [b,e,h] 146 (by decide +kernel) (by decide +kernel)
theorem s_bei : rowAll startCheck (CellSet.ofList [b,e,i]) = true := s_fast [b,e,i] 274 (by decide +kernel) (by decide +kernel)
theorem s_bej : rowAll startCheck (CellSet.ofList [b,e,j]) = true := s_fast [b,e,j] 530 (by decide +kernel) (by decide +kernel)
theorem s_bfg : rowAll startCheck (CellSet.ofList [b,f,g]) = true := s_fast [b,f,g] 98 (by decide +kernel) (by decide +kernel)
theorem s_bfh : rowAll startCheck (CellSet.ofList [b,f,h]) = true := s_fast [b,f,h] 162 (by decide +kernel) (by decide +kernel)
theorem s_bfi : rowAll startCheck (CellSet.ofList [b,f,i]) = true := s_fast [b,f,i] 290 (by decide +kernel) (by decide +kernel)
theorem s_bfj : rowAll startCheck (CellSet.ofList [b,f,j]) = true := s_fast [b,f,j] 546 (by decide +kernel) (by decide +kernel)
theorem s_bgh : rowAll startCheck (CellSet.ofList [b,g,h]) = true := s_fast [b,g,h] 194 (by decide +kernel) (by decide +kernel)
theorem s_bgi : rowAll startCheck (CellSet.ofList [b,g,i]) = true := s_fast [b,g,i] 322 (by decide +kernel) (by decide +kernel)
theorem s_bgj : rowAll startCheck (CellSet.ofList [b,g,j]) = true := s_fast [b,g,j] 578 (by decide +kernel) (by decide +kernel)
theorem s_bhi : rowAll startCheck (CellSet.ofList [b,h,i]) = true := s_fast [b,h,i] 386 (by decide +kernel) (by decide +kernel)
theorem s_bhj : rowAll startCheck (CellSet.ofList [b,h,j]) = true := s_fast [b,h,j] 642 (by decide +kernel) (by decide +kernel)
theorem s_bij : rowAll startCheck (CellSet.ofList [b,i,j]) = true := s_fast [b,i,j] 770 (by decide +kernel) (by decide +kernel)
theorem s_cde : rowAll startCheck (CellSet.ofList [c,d,e]) = true := s_fast [c,d,e] 28 (by decide +kernel) (by decide +kernel)
theorem s_cdf : rowAll startCheck (CellSet.ofList [c,d,f]) = true := s_fast [c,d,f] 44 (by decide +kernel) (by decide +kernel)
theorem s_cdg : rowAll startCheck (CellSet.ofList [c,d,g]) = true := s_fast [c,d,g] 76 (by decide +kernel) (by decide +kernel)
theorem s_cdh : rowAll startCheck (CellSet.ofList [c,d,h]) = true := s_fast [c,d,h] 140 (by decide +kernel) (by decide +kernel)
theorem s_cdi : rowAll startCheck (CellSet.ofList [c,d,i]) = true := s_fast [c,d,i] 268 (by decide +kernel) (by decide +kernel)
theorem s_cdj : rowAll startCheck (CellSet.ofList [c,d,j]) = true := s_fast [c,d,j] 524 (by decide +kernel) (by decide +kernel)
theorem s_cef : rowAll startCheck (CellSet.ofList [c,e,f]) = true := s_fast [c,e,f] 52 (by decide +kernel) (by decide +kernel)
theorem s_ceg : rowAll startCheck (CellSet.ofList [c,e,g]) = true := s_fast [c,e,g] 84 (by decide +kernel) (by decide +kernel)
theorem s_ceh : rowAll startCheck (CellSet.ofList [c,e,h]) = true := s_fast [c,e,h] 148 (by decide +kernel) (by decide +kernel)
theorem s_cei : rowAll startCheck (CellSet.ofList [c,e,i]) = true := s_fast [c,e,i] 276 (by decide +kernel) (by decide +kernel)
theorem s_cej : rowAll startCheck (CellSet.ofList [c,e,j]) = true := s_fast [c,e,j] 532 (by decide +kernel) (by decide +kernel)
theorem s_cfg : rowAll startCheck (CellSet.ofList [c,f,g]) = true := s_fast [c,f,g] 100 (by decide +kernel) (by decide +kernel)
theorem s_cfh : rowAll startCheck (CellSet.ofList [c,f,h]) = true := s_fast [c,f,h] 164 (by decide +kernel) (by decide +kernel)
theorem s_cfi : rowAll startCheck (CellSet.ofList [c,f,i]) = true := s_fast [c,f,i] 292 (by decide +kernel) (by decide +kernel)
theorem s_cfj : rowAll startCheck (CellSet.ofList [c,f,j]) = true := s_fast [c,f,j] 548 (by decide +kernel) (by decide +kernel)
theorem s_cgh : rowAll startCheck (CellSet.ofList [c,g,h]) = true := s_fast [c,g,h] 196 (by decide +kernel) (by decide +kernel)
theorem s_cgi : rowAll startCheck (CellSet.ofList [c,g,i]) = true := s_fast [c,g,i] 324 (by decide +kernel) (by decide +kernel)
theorem s_cgj : rowAll startCheck (CellSet.ofList [c,g,j]) = true := s_fast [c,g,j] 580 (by decide +kernel) (by decide +kernel)
theorem s_chi : rowAll startCheck (CellSet.ofList [c,h,i]) = true := s_fast [c,h,i] 388 (by decide +kernel) (by decide +kernel)
theorem s_chj : rowAll startCheck (CellSet.ofList [c,h,j]) = true := s_fast [c,h,j] 644 (by decide +kernel) (by decide +kernel)
theorem s_cij : rowAll startCheck (CellSet.ofList [c,i,j]) = true := s_fast [c,i,j] 772 (by decide +kernel) (by decide +kernel)
theorem s_def : rowAll startCheck (CellSet.ofList [d,e,f]) = true := s_fast [d,e,f] 56 (by decide +kernel) (by decide +kernel)
theorem s_deg : rowAll startCheck (CellSet.ofList [d,e,g]) = true := s_fast [d,e,g] 88 (by decide +kernel) (by decide +kernel)
theorem s_deh : rowAll startCheck (CellSet.ofList [d,e,h]) = true := s_fast [d,e,h] 152 (by decide +kernel) (by decide +kernel)
theorem s_dei : rowAll startCheck (CellSet.ofList [d,e,i]) = true := s_fast [d,e,i] 280 (by decide +kernel) (by decide +kernel)
theorem s_dej : rowAll startCheck (CellSet.ofList [d,e,j]) = true := s_fast [d,e,j] 536 (by decide +kernel) (by decide +kernel)
theorem s_dfg : rowAll startCheck (CellSet.ofList [d,f,g]) = true := s_fast [d,f,g] 104 (by decide +kernel) (by decide +kernel)
theorem s_dfh : rowAll startCheck (CellSet.ofList [d,f,h]) = true := s_fast [d,f,h] 168 (by decide +kernel) (by decide +kernel)
theorem s_dfi : rowAll startCheck (CellSet.ofList [d,f,i]) = true := s_fast [d,f,i] 296 (by decide +kernel) (by decide +kernel)
theorem s_dfj : rowAll startCheck (CellSet.ofList [d,f,j]) = true := s_fast [d,f,j] 552 (by decide +kernel) (by decide +kernel)
theorem s_dgh : rowAll startCheck (CellSet.ofList [d,g,h]) = true := s_fast [d,g,h] 200 (by decide +kernel) (by decide +kernel)
theorem s_dgi : rowAll startCheck (CellSet.ofList [d,g,i]) = true := s_fast [d,g,i] 328 (by decide +kernel) (by decide +kernel)
theorem s_dgj : rowAll startCheck (CellSet.ofList [d,g,j]) = true := s_fast [d,g,j] 584 (by decide +kernel) (by decide +kernel)
theorem s_dhi : rowAll startCheck (CellSet.ofList [d,h,i]) = true := s_fast [d,h,i] 392 (by decide +kernel) (by decide +kernel)
theorem s_dhj : rowAll startCheck (CellSet.ofList [d,h,j]) = true := s_fast [d,h,j] 648 (by decide +kernel) (by decide +kernel)
theorem s_dij : rowAll startCheck (CellSet.ofList [d,i,j]) = true := s_fast [d,i,j] 776 (by decide +kernel) (by decide +kernel)
theorem s_efg : rowAll startCheck (CellSet.ofList [e,f,g]) = true := s_fast [e,f,g] 112 (by decide +kernel) (by decide +kernel)
theorem s_efh : rowAll startCheck (CellSet.ofList [e,f,h]) = true := s_fast [e,f,h] 176 (by decide +kernel) (by decide +kernel)
theorem s_efi : rowAll startCheck (CellSet.ofList [e,f,i]) = true := s_fast [e,f,i] 304 (by decide +kernel) (by decide +kernel)
theorem s_efj : rowAll startCheck (CellSet.ofList [e,f,j]) = true := s_fast [e,f,j] 560 (by decide +kernel) (by decide +kernel)
theorem s_egh : rowAll startCheck (CellSet.ofList [e,g,h]) = true := s_fast [e,g,h] 208 (by decide +kernel) (by decide +kernel)
theorem s_egi : rowAll startCheck (CellSet.ofList [e,g,i]) = true := s_fast [e,g,i] 336 (by decide +kernel) (by decide +kernel)
theorem s_egj : rowAll startCheck (CellSet.ofList [e,g,j]) = true := s_fast [e,g,j] 592 (by decide +kernel) (by decide +kernel)
theorem s_ehi : rowAll startCheck (CellSet.ofList [e,h,i]) = true := s_fast [e,h,i] 400 (by decide +kernel) (by decide +kernel)
theorem s_ehj : rowAll startCheck (CellSet.ofList [e,h,j]) = true := s_fast [e,h,j] 656 (by decide +kernel) (by decide +kernel)
theorem s_eij : rowAll startCheck (CellSet.ofList [e,i,j]) = true := s_fast [e,i,j] 784 (by decide +kernel) (by decide +kernel)
theorem s_fgh : rowAll startCheck (CellSet.ofList [f,g,h]) = true := s_fast [f,g,h] 224 (by decide +kernel) (by decide +kernel)
theorem s_fgi : rowAll startCheck (CellSet.ofList [f,g,i]) = true := s_fast [f,g,i] 352 (by decide +kernel) (by decide +kernel)
theorem s_fgj : rowAll startCheck (CellSet.ofList [f,g,j]) = true := s_fast [f,g,j] 608 (by decide +kernel) (by decide +kernel)
theorem s_fhi : rowAll startCheck (CellSet.ofList [f,h,i]) = true := s_fast [f,h,i] 416 (by decide +kernel) (by decide +kernel)
theorem s_fhj : rowAll startCheck (CellSet.ofList [f,h,j]) = true := s_fast [f,h,j] 672 (by decide +kernel) (by decide +kernel)
theorem s_fij : rowAll startCheck (CellSet.ofList [f,i,j]) = true := s_fast [f,i,j] 800 (by decide +kernel) (by decide +kernel)
theorem s_ghi : rowAll startCheck (CellSet.ofList [g,h,i]) = true := s_fast [g,h,i] 448 (by decide +kernel) (by decide +kernel)
theorem s_ghj : rowAll startCheck (CellSet.ofList [g,h,j]) = true := s_fast [g,h,j] 704 (by decide +kernel) (by decide +kernel)
theorem s_gij : rowAll startCheck (CellSet.ofList [g,i,j]) = true := s_fast [g,i,j] 832 (by decide +kernel) (by decide +kernel)
theorem s_hij : rowAll startCheck (CellSet.ofList [h,i,j]) = true := s_fast [h,i,j] 896 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `startCheck` holds on every live board. -/
theorem startCheck_all : everyBoard startCheck = true := by
  show XFoundation.triples.all (rowAll startCheck) = true
  rw [XFoundation.triples, tripleWords_eq]
  simp only [blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    s_abc, s_abd, s_abe, s_abf, s_abg, s_abh, s_abi, s_abj, s_acd, s_ace, s_acf, s_acg, s_ach, s_aci, s_acj, s_ade, s_adf, s_adg, s_adh, s_adi, s_adj, s_aef, s_aeg, s_aeh, s_aei, s_aej, s_afg, s_afh, s_afi, s_afj, s_agh, s_agi, s_agj, s_ahi, s_ahj, s_aij, s_bcd, s_bce, s_bcf, s_bcg, s_bch, s_bci, s_bcj, s_bde, s_bdf, s_bdg, s_bdh, s_bdi, s_bdj, s_bef, s_beg, s_beh, s_bei, s_bej, s_bfg, s_bfh, s_bfi, s_bfj, s_bgh, s_bgi, s_bgj, s_bhi, s_bhj, s_bij, s_cde, s_cdf, s_cdg, s_cdh, s_cdi, s_cdj, s_cef, s_ceg, s_ceh, s_cei, s_cej, s_cfg, s_cfh, s_cfi, s_cfj, s_cgh, s_cgi, s_cgj, s_chi, s_chj, s_cij, s_def, s_deg, s_deh, s_dei, s_dej, s_dfg, s_dfh, s_dfi, s_dfj, s_dgh, s_dgi, s_dgj, s_dhi, s_dhj, s_dij, s_efg, s_efh, s_efi, s_efj, s_egh, s_egi, s_egj, s_ehi, s_ehj, s_eij, s_fgh, s_fgi, s_fgj, s_fhi, s_fhj, s_fij, s_ghi, s_ghj, s_gij, s_hij, Bool.true_and]

/-! ## What the check gives -/

/-- A central R start (the chapter's "중앙 출발"). -/
def Start (s : Pos) : Prop := RSource.admitted s.val = true ∧ central s.val = true

theorem start_checked {s : Pos} (h : Start s) :
    good s.val = true ∧ RMemory.immediate s.val = false := by
  have c := everyBoard_at startCheck_all s.val (RSource.admitted_live h.1)
  have t : (s.val.turn == Player.first) = true := by simp [RSource.admitted_turn h.1]
  simpa [startCheck, t, h.1, h.2] using c

theorem start_good {s : Pos} (h : Start s) : good s.val = true := (start_checked h).1

/-- An R start is not W0. -/
theorem start_quiet {s : Pos} (h : Start s) : RMemory.immediate s.val = false :=
  (start_checked h).2

/-- The rule's move is one of the actual moves. -/
theorem start_move {s : Pos} (h : Start s) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = startTarget s.val := by
  have g := start_good h
  simp only [good, Bool.and_eq_true] at g
  have mem : startTarget s.val ∈ RSource.targets s.val := by simpa using g.1
  exact (RSource.mem_targets_iff (RSource.admitted_live h.1) _).mp mem

theorem start_target {s : Pos} (h : Start s) :
    centerSafe (startTarget s.val) = true ∨ level (startTarget s.val) < outside := by
  have g := start_good h
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at g
  exact g.2

/-- **Theorem S (central starts).** The rule's move is a legal move, and it lands on a W1 arrival
or on the base or a gate of height at most 3. -/
theorem theorem_S (s : Pos) (h : Start s) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = startTarget s.val ∧
      (W1 q ∨ level q.val < outside) := by
  obtain ⟨q, legal, eq⟩ := start_move h
  refine ⟨q, legal, eq, ?_⟩
  unfold W1
  rw [eq]
  exact start_target h

/-- Black's first move: the board the rule names, as a position. -/
def startChosen (s : Pos) (h : Start s) : Pos :=
  ⟨startTarget s.val, by
    obtain ⟨q, _, eq⟩ := start_move h
    exact eq ▸ q.property⟩

theorem startChosen_legal {s : Pos} (h : Start s) : Rules.game.Move s (startChosen s h) := by
  obtain ⟨q, legal, eq⟩ := start_move h
  have same : q = startChosen s h := Subtype.ext eq
  exact same ▸ legal

/-! ## Corollary R: two stages -/

/-- After the first move: a gate (Gray to move), or the base or a win. -/
def After (t : Pos) : Prop := (1 ≤ level t.val ∧ level t.val < outside) ∨ Arrive t

theorem start_after {s : Pos} (h : Start s) : After (startChosen s h) := by
  rcases start_target h with cs | lt
  · exact Or.inr (Or.inr (Or.inr cs))
  · by_cases z : level (startTarget s.val) = 0
    · exact Or.inr (Or.inl z)
    · exact Or.inl ⟨Nat.one_le_iff_ne_zero.mpr z, lt⟩

/-- A start is a Black turn without an immediate ejection, so it is not yet "after". -/
theorem start_not_after {s : Pos} (h : Start s) : ¬ After s := by
  have turn := RSource.admitted_turn h.1
  have gray : level s.val < outside → False := by
    intro lt
    have g := (level_guard lt).2
    rw [turn] at g
    cases g
  rintro (⟨_, lt⟩ | z | w0 | w1)
  · exact gray lt
  · exact gray (zero_lt z)
  · have q := start_quiet h
    rw [w0.2.2] at q
    cases q
  · unfold W1 centerSafe at w1
    simp [turn] at w1

/-- Stage one: the single ply of the first move. -/
noncomputable def startRegion : RegionData Rules.game .first Start After where
  live _ h := Rules.live_board_no_winner _ (RSource.admitted_live h.1)
  own s h _ := ⟨startChosen s h, startChosen_legal h, Or.inr (start_after h)⟩
  opponent _ _ h turn _ := absurd (RSource.admitted_turn h.1) turn
  selection s h _ := ⟨startChosen s h, startChosen_legal h, Or.inr (start_after h)⟩

/-- At a central start Black plays the rule's move. -/
theorem start_plays_rule {s : Pos} (h : Start s) :
    (startRegion.move s).val = startTarget s.val := by
  have hp : Rules.game.turn s = .first := RSource.admitted_turn h.1
  simp only [RegionData.move, dite_eq_left h, dite_eq_left hp]
  rfl

/-- Stage one lasts one ply. -/
theorem start_ranked : RankData startRegion (fun _ => 1) where
  positive _ _ := Nat.one_pos
  decrease s t h legal follows notAfter := by
    rcases startRegion.closed h legal follows with st | after
    · have tturn : t.val.turn = .second := by
        have m := Rules.move_turn legal
        change t.val.turn = s.val.turn.other at m
        rw [m, RSource.admitted_turn h.1]
        rfl
      have bturn := RSource.admitted_turn st.1
      rw [tturn] at bturn
      cases bturn
    · exact absurd after notAfter

theorem arrival_safe (b : {s : Pos // Arrive s}) : SafeFrom (arrival b) b.val :=
  Classical.choose_spec (arrive_nonloss b.property)

/-- Stage two: Theorem G's strategy from the board after the first move (the gate rule's moves,
then `arrival`, a non-loss strategy from the base or from a W0 or W1 board; started on such a
board, `arrival` at once). -/
noncomputable def later (b : {t : Pos // After t}) : Strategy Rules.game .first :=
  handoffStrategy gateRegion arrival b.val

/-- Started on the base or on a W0 or W1 board, stage two is `arrival` from its first ply. -/
theorem reach_arrived {t : Pos} (arr : Arrive t) {n : Nat}
    {memory : HandoffMemory Arrive arrival} {x : Pos}
    (reach : Reach (handoffStrategy gateRegion arrival t) t n memory x) :
    ∃ m, memory = HandoffMemory.base ⟨t, arr⟩ m ∧ Reach (arrival ⟨t, arr⟩) t n m x := by
  classical
  refine Reach.rec (σ := handoffStrategy gateRegion arrival t) (start := t)
    (motive := fun n memory x _ => ∃ m,
      memory = HandoffMemory.base ⟨t, arr⟩ m ∧ Reach (arrival ⟨t, arr⟩) t n m x) ?_ ?_ reach
  · refine ⟨(arrival ⟨t, arr⟩).init, ?_, Reach.root⟩
    simp only [handoffStrategy, enterBase, dite_eq_left arr]
  · intro n memory x y _ legal follows ih
    obtain ⟨m, eq, prior⟩ := ih
    subst memory
    exact ⟨_, rfl, Reach.step prior legal follows⟩

theorem later_safe (b : {t : Pos // After t}) : SafeFrom (later b) b.val := by
  rcases b.property with gate | arr
  · exact handoff_safe gateRegion arrival arrival_safe (Or.inl gate)
  · intro n memory x reach
    obtain ⟨m, _, prior⟩ := reach_arrived arr reach
    exact arrival_safe ⟨b.val, arr⟩ n m x prior

/-- Black's strategy from a central start: the rule's first move, then stage two. -/
noncomputable def strategy (s : Pos) : Strategy Rules.game .first :=
  handoffStrategy startRegion later s

theorem strategy_safe (s : Pos) (h : Start s) : SafeFrom (strategy s) s :=
  handoff_safe startRegion later later_safe h

/-- The strategy's first move is the rule's move. -/
theorem first_move (s : Pos) (h : Start s) :
    ((strategy s).choose (strategy s).init s).val = startTarget s.val := by
  have init : (strategy s).init = HandoffMemory.pending := by
    simp only [strategy, handoffStrategy, enterBase, dite_eq_right (start_not_after h)]
  rw [init]
  exact start_plays_rule h

/-- **Corollary R (central starts), non-loss.** -/
theorem nonloss (s : Pos) (h : Start s) : Nonloss Rules.game .first s :=
  ⟨strategy s, strategy_safe s h⟩

/-- **Corollary R (central starts), 7 plies.** On every play of 7 plies or more that follows the
strategy, both handoffs have happened: the first move is behind (`base b`), and stage two has
handed over to `arrival b'`, a non-loss strategy from the base or from a W0 or W1 board
(`base b' m`). 7 = 1 + 2·3 bounds the handover, not the length of the game. -/
theorem handoff_by_seven (s : Pos) (h : Start s) {n : Nat} {memory : HandoffMemory After later}
    {x : Pos} (reach : Reach (strategy s) s n memory x) (elapsed : 7 ≤ n) :
    ∃ (b : {t : Pos // After t}) (b' : {t : Pos // Arrive t}) (m : (arrival b').Memory),
      memory = HandoffMemory.base b (HandoffMemory.base b' m) := by
  have one : (fun _ : Pos => 1) s ≤ n := by show 1 ≤ n; omega
  obtain ⟨b, inner, eq⟩ := fr_handoff_by_rank startRegion start_ranked later h reach one
  subst eq
  have budget := handoff_budget startRegion start_ranked later h reach
  obtain ⟨k, le, after⟩ := budget
  have six : 6 ≤ k := by
    have le' : n ≤ 1 + k := le
    omega
  rcases b.property with gate | arr
  · have r : rank b.val = 2 * level b.val.val := rank_gray (level_guard gate.2).2
    have lt : level b.val.val < 4 := gate.2
    obtain ⟨b', m, eq⟩ := fr_handoff_by_rank gateRegion gate_ranked arrival (Or.inl gate) after
      (by rw [r]; omega)
    exact ⟨b, b', m, by rw [eq]⟩
  · obtain ⟨m, eq, _⟩ := reach_arrived arr after
    exact ⟨b, ⟨b.val, arr⟩, m, by rw [eq]⟩

end Abalone.RStartCentral
