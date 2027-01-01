import Abalone.RStartCentral

/-!
# R's outer starts and the whole of R: the first move (2026-11-26)

The Lean side of section 5 of `proofs_v2/R_START_ENTRIES.ko.md`. An R start (`RSource.admitted`,
the chapter's R₀ ∪ C) is **outer** when it is not central (`RStartCentral.central`): Black holds
no centre and has no W1. For these starts the chapter names one Black move, and the kernel looks
at that move only. Together with `RStartCentral` this covers every R start.

| chapter | Lean |
|---|---|
| 5, outer start | `Outer` |
| 5.1.1, the OE frame (Gray's centre on e, f empty) | `oeShapes`, `oeFrame` |
| 5.1.3, the OE rule | `oeRule` |
| 5.2.1, the EE frame | `eeShapes` (frame: first of I, L, H, R, `RBaseGates.frameOf`) |
| 5.2.3, the EE rule | `eeRule` |
| the first move on the board | `outerMove`, `outerTarget` |
| Theorem S (outer starts) | `outer_move`, `outer_target`, `theorem_S_outer` |
| 5.3, Theorem S (every R start) | `firstTarget`, `theorem_S` |
| 5.3, Corollary R (every R start) | `strategy`, `first_move`, `nonloss`, `handoff_by_seven` |

`outerCheck x`: if `x` is an outer R start, then `outerTarget x` is one of the actual moves of
`x` and it is a W1 arrival or a board of level at most 3 (`RBaseGates.level`: 0 the base, 1–3 a
gate), and Black has no immediate ejection at `x`. The kernel computes `outerCheck` on every live
board, one block per Black triple (`o_abc` … `o_hij`). The move is never searched: the rule names
it and the kernel confirms that it is an actual move. `RSource.admitted` is computed as it is
defined; it is the theorem's hypothesis, not a way to find a move. Where the rule's move is good,
or the board is central, `admitted` is not computed at all.

Corollary R for every R start has the same two stages as `RStartCentral`: the first move
(`firstTarget`: `RStartCentral.startTarget` at a central start, `outerTarget` at an outer one),
then the strategy of Theorem G (`RStartCentral.later`). `handoff_by_seven`: after 7 plies both
handoffs have happened.

Not used: R's existing non-loss theorems (`RWhole…`, `RColorNonloss`, the old base and gate
modules), the search, the chapter, level and distance tables. `RBaseGates` and `RStartCentral`
are used as they are.
-/

namespace Abalone.RStartOuter
open AbstractGame Abalone Cell10 RBaseGates

/-! ## 5.1, OE: Gray holds one centre -/

/-- 5.1.3: the twenty-one Black shapes of the OE frame that have a rule (nine robust braces,
eight gates, four shapes holding g). -/
def oeShapes : List (List Cell10) :=
  [[b,c,d], [b,d,g], [c,d,g], [b,d,i], [b,d,j], [c,d,j], [b,c,g], [b,g,j], [b,g,i],
   [a,b,c], [a,c,i], [a,c,j], [a,b,i], [a,b,j], [b,c,j], [b,c,i], [a,i,j],
   [a,c,g], [a,g,j], [a,g,i], [c,g,j]]

/-- 5.1.1: the first frame of I, L, H, R that puts Gray's centre on e, leaves f empty of Gray,
and carries Black onto one of `oeShapes`. -/
def oeFrame (x : Board) : Option Frame4 :=
  Frame4.all.find? fun fr =>
    (x.gray.transform fr).has e && !(x.gray.transform fr).has f &&
      oeShapes.any (isWord (x.black.transform fr))

/-- 5.1.3: Black steps into the empty f. A remaining end marble makes a brace, otherwise the
arrival is a gate. Seven placements play another move. -/
def oeRule (bl gr : CellSet) : Option Step :=
  let W := isWord gr
  if isWord bl [b,c,d] then some (go [b] [f])
  else if isWord bl [b,d,g] then some (go [b] [f])
  else if isWord bl [c,d,g] then some (go [c] [f])
  else if isWord bl [b,d,i] then some (go [b] [f])
  else if isWord bl [b,d,j] then some (go [b] [f])
  else if isWord bl [c,d,j] then some (go [c] [f])
  else if isWord bl [b,c,g] then some (go [c] [f])
  else if isWord bl [b,g,j] then some (go [j] [f])
  else if isWord bl [b,g,i] then some (go [b] [f])
  else if isWord bl [a,b,c] then some (go [b] [f])
  else if isWord bl [a,c,i] then some (go [i] [f])
  else if isWord bl [a,c,j] then some (go [j] [f])
  else if isWord bl [a,b,i] then some (go [i] [f])
  else if isWord bl [a,b,j] then some (go [j] [f])
  else if isWord bl [b,c,j] then some (go [j] [f])
  else if isWord bl [b,c,i] then some (if W [e,h,j] then go [b,c] [f,g] else go [i] [f])
  else if isWord bl [a,i,j] then some (if W [b,d,e] then go [i,j] [f,g] else go [i] [f])
  else if isWord bl [a,c,g] then some (go [g] [f])
  else if isWord bl [a,g,j] then some (go [g] [f])
  else if isWord bl [a,g,i] then some (if W [b,e,h] || W [d,e,h] then go [g] [j] else go [i] [f])
  else if isWord bl [c,g,j] then some <|
    if W [a,e,h] || W [b,e,i] then go [g] [f] else if W [d,e,i] then go [j] [f] else go [c] [f]
  else none

/-! ## 5.2, EE: both centres empty -/

/-- 5.2.1: the eleven Black shapes of the EE frame (a and c with a third marble; the end cell d
with two more). -/
def eeShapes : List (List Cell10) :=
  [[a,c,d], [a,c,h], [a,c,i], [a,d,g], [b,d,g], [b,d,h], [b,d,i], [b,d,j], [c,d,j],
   [a,d,h], [c,d,h]]

/-- 5.2.3: with a and c the third marble steps onto e (the gate ace); with d a marble steps into
a centre (a brace). Eight placements avoid a forbidden or pre-block arrival. -/
def eeRule (bl gr : CellSet) : Option Step :=
  let W := isWord gr
  if isWord bl [a,c,d] then some (if W [b,g,j] || W [g,i,j] then go [c] [f] else go [d] [e])
  else if isWord bl [a,c,h] then some (if W [b,g,j] then go [a] [e] else go [h] [e])
  else if isWord bl [a,c,i] then some (if W [b,g,j] then go [i] [f] else go [i] [e])
  else if isWord bl [a,d,g] then some (go [a] [e])
  else if isWord bl [b,d,g] then some (go [b] [e])
  else if isWord bl [b,d,h] then some (go [h] [e])
  else if isWord bl [b,d,i] then some (go [i] [e])
  else if isWord bl [b,d,j] then some (go [j] [f])
  else if isWord bl [c,d,j] then some (go [j] [f])
  else if isWord bl [a,d,h] then some (if W [b,g,j] then go [a] [e] else go [h] [e])
  else if isWord bl [c,d,h] then some <|
    if W [b,g,i] || W [b,i,j] then go [d,h] [a,e] else if W [b,g,j] then go [c] [f] else go [h] [e]
  else none

/-! ## The first move on the board -/

/-- Play a rule's move in frame `fr` and carry the result back (every frame is its own inverse). -/
def playIn (fr : Frame4) (rule : CellSet → CellSet → Option Step) (x : Board) : Option Board :=
  let u := transform fr x
  match rule u.black u.gray with
  | none => none
  | some m => some (transform fr (m.play u))

/-- OE when Gray holds a centre, else EE. -/
def outerMove (x : Board) : Option Board :=
  if x.gray.has e || x.gray.has f then
    match oeFrame x with
    | none => none
    | some fr => playIn fr oeRule x
  else
    match frameOf eeShapes x.black with
    | none => none
    | some fr => playIn fr eeRule x

/-- The board the rule names (or `x` itself when no rule applies; the check then fails). -/
def outerTarget (x : Board) : Board := (outerMove x).getD x

/-! ## The check -/

/-- A rule applies, its move is an actual move, and it lands on a W1 arrival or on a level at
most 3. -/
def outerGood (x : Board) : Bool :=
  (outerMove x).isSome && (RSource.targets x).contains (outerTarget x) &&
    (centerSafe (outerTarget x) || decide (level (outerTarget x) < outside))

/-- On an outer R start the rule's move is good and Black has no immediate ejection. -/
def outerCheck (x : Board) : Bool :=
  !(x.turn == .first) || (outerGood x && !RMemory.immediate x) || RStartCentral.central x ||
    !RSource.admitted x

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

private theorem find?_congr_list {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x (List.Mem.head _)]
    cases q x
    · exact ih (fun y hy => h y (List.Mem.tail _ hy))
    · rfl

private def frameOf10 (shapes : List Nat) (bm : Nat) : Option Frame4 :=
  Frame4.all.find? fun fr => shapes.any fun w => XFoundation.Fast10.transform10 fr bm == w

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

private def oeShapes10 : List Nat :=
  [14, 74, 76, 266, 522, 524, 70, 578, 322,
   7, 261, 517, 259, 515, 518, 262, 769,
   69, 577, 321, 580]

private def oeFrame10 (bm gm : Nat) : Option Frame4 :=
  Frame4.all.find? fun fr =>
    let ug := XFoundation.Fast10.transform10 fr gm
    let ub := XFoundation.Fast10.transform10 fr bm
    (ug &&& 16 != 0) && !(ug &&& 32 != 0) && oeShapes10.any (fun w => ub == w)

private theorem oeFrame_eq (x : Board) :
    oeFrame x = oeFrame10 x.black.encode x.gray.encode := by
  unfold oeFrame oeFrame10
  apply find?_congr_list Frame4.all
  intro fr _
  have hsh : oeShapes.map XFoundation.Fast10.cellsMask = oeShapes10 := by decide
  dsimp only
  rw [has_eq_mask (x.gray.transform fr) e 16 (by decide),
    has_eq_mask (x.gray.transform fr) f 32 (by decide),
    XFoundation.Fast10.transform_encode, ← hsh, List.any_map]
  congr 1
  apply List.any_congr rfl; intro xs
  dsimp only [Function.comp_def]
  rw [isWord_eq, XFoundation.Fast10.transform_encode]

private def oeRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 14 then some (2, 32, 0, 0)
  else if bm == 74 then some (2, 32, 0, 0)
  else if bm == 76 then some (4, 32, 0, 0)
  else if bm == 266 then some (2, 32, 0, 0)
  else if bm == 522 then some (2, 32, 0, 0)
  else if bm == 524 then some (4, 32, 0, 0)
  else if bm == 70 then some (4, 32, 0, 0)
  else if bm == 578 then some (512, 32, 0, 0)
  else if bm == 322 then some (2, 32, 0, 0)
  else if bm == 7 then some (2, 32, 0, 0)
  else if bm == 261 then some (256, 32, 0, 0)
  else if bm == 517 then some (512, 32, 0, 0)
  else if bm == 259 then some (256, 32, 0, 0)
  else if bm == 515 then some (512, 32, 0, 0)
  else if bm == 518 then some (512, 32, 0, 0)
  else if bm == 262 then some (if gm == 656 then (6, 96, 0, 0) else (256, 32, 0, 0))
  else if bm == 769 then some (if gm == 26 then (768, 96, 0, 0) else (256, 32, 0, 0))
  else if bm == 69 then some (64, 32, 0, 0)
  else if bm == 577 then some (64, 32, 0, 0)
  else if bm == 321 then some (if gm == 146 || gm == 152 then (64, 512, 0, 0) else (256, 32, 0, 0))
  else if bm == 580 then some (
    if gm == 145 || gm == 274 then (64, 32, 0, 0)
    else if gm == 280 then (512, 32, 0, 0) else (4, 32, 0, 0))
  else none

private theorem oeRule_eq (bl gr : CellSet) :
    (oeRule bl gr).map stepEnc = oeRule10 bl.encode gr.encode := by
  unfold oeRule oeRule10
  simp only [isWord_eq,
    show XFoundation.Fast10.cellsMask [b,c,d] = 14 by decide,
    show XFoundation.Fast10.cellsMask [b,d,g] = 74 by decide,
    show XFoundation.Fast10.cellsMask [c,d,g] = 76 by decide,
    show XFoundation.Fast10.cellsMask [b,d,i] = 266 by decide,
    show XFoundation.Fast10.cellsMask [b,d,j] = 522 by decide,
    show XFoundation.Fast10.cellsMask [c,d,j] = 524 by decide,
    show XFoundation.Fast10.cellsMask [b,c,g] = 70 by decide,
    show XFoundation.Fast10.cellsMask [b,g,j] = 578 by decide,
    show XFoundation.Fast10.cellsMask [b,g,i] = 322 by decide,
    show XFoundation.Fast10.cellsMask [a,b,c] = 7 by decide,
    show XFoundation.Fast10.cellsMask [a,c,i] = 261 by decide,
    show XFoundation.Fast10.cellsMask [a,c,j] = 517 by decide,
    show XFoundation.Fast10.cellsMask [a,b,i] = 259 by decide,
    show XFoundation.Fast10.cellsMask [a,b,j] = 515 by decide,
    show XFoundation.Fast10.cellsMask [b,c,j] = 518 by decide,
    show XFoundation.Fast10.cellsMask [b,c,i] = 262 by decide,
    show XFoundation.Fast10.cellsMask [a,i,j] = 769 by decide,
    show XFoundation.Fast10.cellsMask [a,c,g] = 69 by decide,
    show XFoundation.Fast10.cellsMask [a,g,j] = 577 by decide,
    show XFoundation.Fast10.cellsMask [a,g,i] = 321 by decide,
    show XFoundation.Fast10.cellsMask [c,g,j] = 580 by decide,
    show XFoundation.Fast10.cellsMask [e,h,j] = 656 by decide,
    show XFoundation.Fast10.cellsMask [b,d,e] = 26 by decide,
    show XFoundation.Fast10.cellsMask [b,e,h] = 146 by decide,
    show XFoundation.Fast10.cellsMask [d,e,h] = 152 by decide,
    show XFoundation.Fast10.cellsMask [a,e,h] = 145 by decide,
    show XFoundation.Fast10.cellsMask [b,e,i] = 274 by decide,
    show XFoundation.Fast10.cellsMask [d,e,i] = 280 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go]
  simp only [show XFoundation.Fast10.cellsMask [b] = 2 by decide,
    show XFoundation.Fast10.cellsMask [c] = 4 by decide,
    show XFoundation.Fast10.cellsMask [f] = 32 by decide,
    show XFoundation.Fast10.cellsMask [g] = 64 by decide,
    show XFoundation.Fast10.cellsMask [i] = 256 by decide,
    show XFoundation.Fast10.cellsMask [j] = 512 by decide,
    show XFoundation.Fast10.cellsMask [b,c] = 6 by decide,
    show XFoundation.Fast10.cellsMask [f,g] = 96 by decide,
    show XFoundation.Fast10.cellsMask [i,j] = 768 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def eeShapes10 : List Nat :=
  [13, 133, 261, 73, 74, 138, 266, 522, 524, 137, 140]

private def eeRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 13 then some (if gm == 578 || gm == 832 then (4, 32, 0, 0) else (8, 16, 0, 0))
  else if bm == 133 then some (if gm == 578 then (1, 16, 0, 0) else (128, 16, 0, 0))
  else if bm == 261 then some (if gm == 578 then (256, 32, 0, 0) else (256, 16, 0, 0))
  else if bm == 73 then some (1, 16, 0, 0)
  else if bm == 74 then some (2, 16, 0, 0)
  else if bm == 138 then some (128, 16, 0, 0)
  else if bm == 266 then some (256, 16, 0, 0)
  else if bm == 522 then some (512, 32, 0, 0)
  else if bm == 524 then some (512, 32, 0, 0)
  else if bm == 137 then some (if gm == 578 then (1, 16, 0, 0) else (128, 16, 0, 0))
  else if bm == 140 then some (
    if gm == 322 || gm == 770 then (136, 17, 0, 0)
    else if gm == 578 then (4, 32, 0, 0) else (128, 16, 0, 0))
  else none

private theorem eeRule_eq (bl gr : CellSet) :
    (eeRule bl gr).map stepEnc = eeRule10 bl.encode gr.encode := by
  unfold eeRule eeRule10
  simp only [isWord_eq,
    show XFoundation.Fast10.cellsMask [a,c,d] = 13 by decide,
    show XFoundation.Fast10.cellsMask [a,c,h] = 133 by decide,
    show XFoundation.Fast10.cellsMask [a,c,i] = 261 by decide,
    show XFoundation.Fast10.cellsMask [a,d,g] = 73 by decide,
    show XFoundation.Fast10.cellsMask [b,d,g] = 74 by decide,
    show XFoundation.Fast10.cellsMask [b,d,h] = 138 by decide,
    show XFoundation.Fast10.cellsMask [b,d,i] = 266 by decide,
    show XFoundation.Fast10.cellsMask [b,d,j] = 522 by decide,
    show XFoundation.Fast10.cellsMask [c,d,j] = 524 by decide,
    show XFoundation.Fast10.cellsMask [a,d,h] = 137 by decide,
    show XFoundation.Fast10.cellsMask [c,d,h] = 140 by decide,
    show XFoundation.Fast10.cellsMask [b,g,j] = 578 by decide,
    show XFoundation.Fast10.cellsMask [g,i,j] = 832 by decide,
    show XFoundation.Fast10.cellsMask [b,g,i] = 322 by decide,
    show XFoundation.Fast10.cellsMask [b,i,j] = 770 by decide]
  simp only [step_map_ite, Option.map_some, Option.map_none, stepEnc_ite]
  simp only [stepEnc, go]
  simp only [show XFoundation.Fast10.cellsMask [a] = 1 by decide,
    show XFoundation.Fast10.cellsMask [b] = 2 by decide,
    show XFoundation.Fast10.cellsMask [c] = 4 by decide,
    show XFoundation.Fast10.cellsMask [d] = 8 by decide,
    show XFoundation.Fast10.cellsMask [e] = 16 by decide,
    show XFoundation.Fast10.cellsMask [f] = 32 by decide,
    show XFoundation.Fast10.cellsMask [h] = 128 by decide,
    show XFoundation.Fast10.cellsMask [i] = 256 by decide,
    show XFoundation.Fast10.cellsMask [j] = 512 by decide,
    show XFoundation.Fast10.cellsMask [d,h] = 136 by decide,
    show XFoundation.Fast10.cellsMask [a,e] = 17 by decide,
    show XFoundation.Fast10.cellsMask [] = 0 by decide]

private def playIn10 (fr : Frame4) (rule : Nat → Nat → Option (Nat × Nat × Nat × Nat))
    (bm gm : Nat) : Option (Nat × Nat) :=
  let ub := XFoundation.Fast10.transform10 fr bm
  let ug := XFoundation.Fast10.transform10 fr gm
  match rule ub ug with
  | none => none
  | some m =>
    let (nb, ng) := play10 m ub ug
    some (XFoundation.Fast10.transform10 fr nb, XFoundation.Fast10.transform10 fr ng)

private theorem playIn_eq (fr : Frame4) (rule : CellSet → CellSet → Option Step)
    (rule10 : Nat → Nat → Option (Nat × Nat × Nat × Nat))
    (hrule : ∀ bl gr, (rule bl gr).map stepEnc = rule10 bl.encode gr.encode) (x : Board) :
    (playIn fr rule x).map (fun y => (y.black.encode, y.gray.encode, y.turn)) =
      (playIn10 fr rule10 x.black.encode x.gray.encode).map (fun p => (p.1, p.2, Player.second)) := by
  unfold playIn playIn10
  dsimp only [transform]
  have hr := hrule (x.black.transform fr) (x.gray.transform fr)
  rw [XFoundation.Fast10.transform_encode, XFoundation.Fast10.transform_encode] at hr
  rw [← hr]
  cases rule (x.black.transform fr) (x.gray.transform fr) with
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

private def outerMove10 (bm gm : Nat) : Option (Nat × Nat) :=
  if gm &&& 16 != 0 || gm &&& 32 != 0 then
    match oeFrame10 bm gm with
    | none => none
    | some fr => playIn10 fr oeRule10 bm gm
  else
    match frameOf10 eeShapes10 bm with
    | none => none
    | some fr => playIn10 fr eeRule10 bm gm

private theorem outerMove_eq (x : Board) :
    (outerMove x).map (fun y => (y.black.encode, y.gray.encode, y.turn)) =
      (outerMove10 x.black.encode x.gray.encode).map (fun p => (p.1, p.2, Player.second)) := by
  unfold outerMove outerMove10
  rw [has_eq_mask x.gray e 16 (by decide), has_eq_mask x.gray f 32 (by decide)]
  cases (x.gray.encode &&& 16 != 0 || x.gray.encode &&& 32 != 0) with
  | true =>
    simp only [↓reduceIte, oeFrame_eq]
    cases oeFrame10 x.black.encode x.gray.encode with
    | none => rfl
    | some fr => exact playIn_eq fr oeRule oeRule10 oeRule_eq x
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsh : eeShapes.map XFoundation.Fast10.cellsMask = eeShapes10 := by decide
    rw [frameOf_eq, hsh]
    cases frameOf10 eeShapes10 x.black.encode with
    | none => rfl
    | some fr => exact playIn_eq fr eeRule eeRule10 eeRule_eq x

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

private def outerGood10 (bm gm : Nat) : Bool :=
  match outerMove10 bm gm with
  | none => false
  | some (tb, tg) =>
    XFoundation.Fast10.hasTarget10 bm gm tb tg && (centerSafe10 tb tg || levelLt410 tb tg)

private def outerCheck10 (bm gm : Nat) : Bool :=
  if !XFoundation.Fast10.live10 bm gm then true
  else (outerGood10 bm gm && !XFoundation.Fast10.imm10 bm gm) || central10 bm gm || !rSourceAdmitted10 bm gm

private theorem outerCheck_eq (bl gr : CellSet) :
    outerCheck ⟨bl, gr, .first⟩ = outerCheck10 bl.encode gr.encode := by
  unfold outerCheck outerCheck10
  by_cases hlive : Rules.liveBoard ⟨bl, gr, .first⟩ = true
  · have hl10 : XFoundation.Fast10.live10 bl.encode gr.encode = true := by
      rwa [XFoundation.Fast10.liveBoard_eq] at hlive
    let p : Rules.Position := ⟨⟨bl, gr, .first⟩, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩
    have hsc : RSource.safeCenter ⟨bl, gr, .first⟩ = XFoundation.Fast10.safeCenter10 bl.encode gr.encode := by
      unfold RSource.safeCenter RSource.targets RSource.moverCenters
      simp only [dite_eq_left hlive]
      exact XFoundation.Fast10.safeCenter10_eq p hlive
    have hcen : RStartCentral.central ⟨bl, gr, .first⟩ = central10 bl.encode gr.encode := by
      unfold RStartCentral.central central10; rw [XFoundation.Fast10.oneCenter_eq, hsc]
    have hgood : outerGood ⟨bl, gr, .first⟩ = outerGood10 bl.encode gr.encode := by
      unfold outerGood outerGood10 outerTarget
      have hom := outerMove_eq ⟨bl, gr, .first⟩
      cases hm : outerMove ⟨bl, gr, .first⟩ with
      | none =>
        rw [hm] at hom
        cases h10 : outerMove10 bl.encode gr.encode with
        | some pr => rw [h10] at hom; simp at hom
        | none => simp
      | some y =>
        rw [hm] at hom
        cases h10 : outerMove10 bl.encode gr.encode with
        | none => rw [h10] at hom; simp at hom
        | some pr =>
          rw [h10] at hom
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hom
          simp only [Option.isSome_some, Option.getD_some, Bool.true_and]
          have hmem : (RSource.targets ⟨bl, gr, .first⟩).contains y =
              XFoundation.Fast10.hasTarget10 bl.encode gr.encode pr.1 pr.2 := by
            unfold RSource.targets
            simp only [dite_eq_left hlive]
            rw [XFoundation.Fast10.contains_eraseDups_successors_eq p hlive y]
            simp [p, Rules.own, Rules.opponent, Player.other, hom.1, hom.2.1, hom.2.2]
          rw [hmem, centerSafe_eq y hom.2.2, level_lt_outside_eq y hom.2.2, hom.1, hom.2.1]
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

private def rowAllOuter10 (bm : Nat) : Bool :=
  XFoundation.Fast10.tripleMasks.all (outerCheck10 bm)

private theorem rowAllOuter10_eq (bl : CellSet) :
    rowAll outerCheck bl = rowAllOuter10 bl.encode := by
  unfold rowAll rowAllOuter10
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  suffices ∀ (l : List Nat), (∀ gm ∈ l, gm ∈ XFoundation.Fast10.tripleMasks) →
      (l.all fun gm => ([Player.first, Player.second].all fun tn => outerCheck ⟨bl, CellSet.decode gm, tn⟩)) =
      (l.all fun gm => outerCheck10 bl.encode gm) from
    this XFoundation.Fast10.tripleMasks (fun _ h => h)
  intro l hl
  induction l with
  | nil => rfl
  | cons gm rest ih =>
    rw [List.all_cons, List.all_cons, ih (fun g hg => hl g (List.Mem.tail _ hg))]
    congr 1
    have hlt := XFoundation.Fast10.tripleMasks_lt (hl gm (List.Mem.head _))
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have hsec : outerCheck ⟨bl, CellSet.decode gm, .second⟩ = true := by rfl
    rw [hsec, Bool.and_true, outerCheck_eq, XFoundation.Fast10.encode_decode gm hlt]

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private theorem chunk0 : ((XFoundation.Fast10.tripleMasks.take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk1 : (((XFoundation.Fast10.tripleMasks.drop 10).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk2 : (((XFoundation.Fast10.tripleMasks.drop 20).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk3 : (((XFoundation.Fast10.tripleMasks.drop 30).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk4 : (((XFoundation.Fast10.tripleMasks.drop 40).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk5 : (((XFoundation.Fast10.tripleMasks.drop 50).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk6 : (((XFoundation.Fast10.tripleMasks.drop 60).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk7 : (((XFoundation.Fast10.tripleMasks.drop 70).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk8 : (((XFoundation.Fast10.tripleMasks.drop 80).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk9 : (((XFoundation.Fast10.tripleMasks.drop 90).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk10 : (((XFoundation.Fast10.tripleMasks.drop 100).take 10).all rowAllOuter10) = true := by decide +kernel
private theorem chunk11 : (((XFoundation.Fast10.tripleMasks.drop 110).take 10).all rowAllOuter10) = true := by decide +kernel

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

private theorem all_outer10_ok : XFoundation.Fast10.tripleMasks.all rowAllOuter10 = true :=
  all_of_chunks rowAllOuter10 XFoundation.Fast10.tripleMasks (by decide)
    chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 chunk8 chunk9 chunk10 chunk11

private theorem o_fast (xs : List Cell10) (bm : Nat)
    (hm : XFoundation.Fast10.cellsMask xs = bm)
    (hc : XFoundation.Fast10.tripleMasks.contains bm = true) :
    rowAll outerCheck (CellSet.ofList xs) = true := by
  rw [rowAllOuter10_eq, XFoundation.Fast10.encode_ofList, hm]
  exact List.all_eq_true.mp all_outer10_ok bm (List.contains_iff_mem.mp hc)

/-! ## The kernel check, one block per Black triple -/

theorem o_abc : rowAll outerCheck (CellSet.ofList [a,b,c]) = true := o_fast [a,b,c] 7 (by decide +kernel) (by decide +kernel)
theorem o_abd : rowAll outerCheck (CellSet.ofList [a,b,d]) = true := o_fast [a,b,d] 11 (by decide +kernel) (by decide +kernel)
theorem o_abe : rowAll outerCheck (CellSet.ofList [a,b,e]) = true := o_fast [a,b,e] 19 (by decide +kernel) (by decide +kernel)
theorem o_abf : rowAll outerCheck (CellSet.ofList [a,b,f]) = true := o_fast [a,b,f] 35 (by decide +kernel) (by decide +kernel)
theorem o_abg : rowAll outerCheck (CellSet.ofList [a,b,g]) = true := o_fast [a,b,g] 67 (by decide +kernel) (by decide +kernel)
theorem o_abh : rowAll outerCheck (CellSet.ofList [a,b,h]) = true := o_fast [a,b,h] 131 (by decide +kernel) (by decide +kernel)
theorem o_abi : rowAll outerCheck (CellSet.ofList [a,b,i]) = true := o_fast [a,b,i] 259 (by decide +kernel) (by decide +kernel)
theorem o_abj : rowAll outerCheck (CellSet.ofList [a,b,j]) = true := o_fast [a,b,j] 515 (by decide +kernel) (by decide +kernel)
theorem o_acd : rowAll outerCheck (CellSet.ofList [a,c,d]) = true := o_fast [a,c,d] 13 (by decide +kernel) (by decide +kernel)
theorem o_ace : rowAll outerCheck (CellSet.ofList [a,c,e]) = true := o_fast [a,c,e] 21 (by decide +kernel) (by decide +kernel)
theorem o_acf : rowAll outerCheck (CellSet.ofList [a,c,f]) = true := o_fast [a,c,f] 37 (by decide +kernel) (by decide +kernel)
theorem o_acg : rowAll outerCheck (CellSet.ofList [a,c,g]) = true := o_fast [a,c,g] 69 (by decide +kernel) (by decide +kernel)
theorem o_ach : rowAll outerCheck (CellSet.ofList [a,c,h]) = true := o_fast [a,c,h] 133 (by decide +kernel) (by decide +kernel)
theorem o_aci : rowAll outerCheck (CellSet.ofList [a,c,i]) = true := o_fast [a,c,i] 261 (by decide +kernel) (by decide +kernel)
theorem o_acj : rowAll outerCheck (CellSet.ofList [a,c,j]) = true := o_fast [a,c,j] 517 (by decide +kernel) (by decide +kernel)
theorem o_ade : rowAll outerCheck (CellSet.ofList [a,d,e]) = true := o_fast [a,d,e] 25 (by decide +kernel) (by decide +kernel)
theorem o_adf : rowAll outerCheck (CellSet.ofList [a,d,f]) = true := o_fast [a,d,f] 41 (by decide +kernel) (by decide +kernel)
theorem o_adg : rowAll outerCheck (CellSet.ofList [a,d,g]) = true := o_fast [a,d,g] 73 (by decide +kernel) (by decide +kernel)
theorem o_adh : rowAll outerCheck (CellSet.ofList [a,d,h]) = true := o_fast [a,d,h] 137 (by decide +kernel) (by decide +kernel)
theorem o_adi : rowAll outerCheck (CellSet.ofList [a,d,i]) = true := o_fast [a,d,i] 265 (by decide +kernel) (by decide +kernel)
theorem o_adj : rowAll outerCheck (CellSet.ofList [a,d,j]) = true := o_fast [a,d,j] 521 (by decide +kernel) (by decide +kernel)
theorem o_aef : rowAll outerCheck (CellSet.ofList [a,e,f]) = true := o_fast [a,e,f] 49 (by decide +kernel) (by decide +kernel)
theorem o_aeg : rowAll outerCheck (CellSet.ofList [a,e,g]) = true := o_fast [a,e,g] 81 (by decide +kernel) (by decide +kernel)
theorem o_aeh : rowAll outerCheck (CellSet.ofList [a,e,h]) = true := o_fast [a,e,h] 145 (by decide +kernel) (by decide +kernel)
theorem o_aei : rowAll outerCheck (CellSet.ofList [a,e,i]) = true := o_fast [a,e,i] 273 (by decide +kernel) (by decide +kernel)
theorem o_aej : rowAll outerCheck (CellSet.ofList [a,e,j]) = true := o_fast [a,e,j] 529 (by decide +kernel) (by decide +kernel)
theorem o_afg : rowAll outerCheck (CellSet.ofList [a,f,g]) = true := o_fast [a,f,g] 97 (by decide +kernel) (by decide +kernel)
theorem o_afh : rowAll outerCheck (CellSet.ofList [a,f,h]) = true := o_fast [a,f,h] 161 (by decide +kernel) (by decide +kernel)
theorem o_afi : rowAll outerCheck (CellSet.ofList [a,f,i]) = true := o_fast [a,f,i] 289 (by decide +kernel) (by decide +kernel)
theorem o_afj : rowAll outerCheck (CellSet.ofList [a,f,j]) = true := o_fast [a,f,j] 545 (by decide +kernel) (by decide +kernel)
theorem o_agh : rowAll outerCheck (CellSet.ofList [a,g,h]) = true := o_fast [a,g,h] 193 (by decide +kernel) (by decide +kernel)
theorem o_agi : rowAll outerCheck (CellSet.ofList [a,g,i]) = true := o_fast [a,g,i] 321 (by decide +kernel) (by decide +kernel)
theorem o_agj : rowAll outerCheck (CellSet.ofList [a,g,j]) = true := o_fast [a,g,j] 577 (by decide +kernel) (by decide +kernel)
theorem o_ahi : rowAll outerCheck (CellSet.ofList [a,h,i]) = true := o_fast [a,h,i] 385 (by decide +kernel) (by decide +kernel)
theorem o_ahj : rowAll outerCheck (CellSet.ofList [a,h,j]) = true := o_fast [a,h,j] 641 (by decide +kernel) (by decide +kernel)
theorem o_aij : rowAll outerCheck (CellSet.ofList [a,i,j]) = true := o_fast [a,i,j] 769 (by decide +kernel) (by decide +kernel)
theorem o_bcd : rowAll outerCheck (CellSet.ofList [b,c,d]) = true := o_fast [b,c,d] 14 (by decide +kernel) (by decide +kernel)
theorem o_bce : rowAll outerCheck (CellSet.ofList [b,c,e]) = true := o_fast [b,c,e] 22 (by decide +kernel) (by decide +kernel)
theorem o_bcf : rowAll outerCheck (CellSet.ofList [b,c,f]) = true := o_fast [b,c,f] 38 (by decide +kernel) (by decide +kernel)
theorem o_bcg : rowAll outerCheck (CellSet.ofList [b,c,g]) = true := o_fast [b,c,g] 70 (by decide +kernel) (by decide +kernel)
theorem o_bch : rowAll outerCheck (CellSet.ofList [b,c,h]) = true := o_fast [b,c,h] 134 (by decide +kernel) (by decide +kernel)
theorem o_bci : rowAll outerCheck (CellSet.ofList [b,c,i]) = true := o_fast [b,c,i] 262 (by decide +kernel) (by decide +kernel)
theorem o_bcj : rowAll outerCheck (CellSet.ofList [b,c,j]) = true := o_fast [b,c,j] 518 (by decide +kernel) (by decide +kernel)
theorem o_bde : rowAll outerCheck (CellSet.ofList [b,d,e]) = true := o_fast [b,d,e] 26 (by decide +kernel) (by decide +kernel)
theorem o_bdf : rowAll outerCheck (CellSet.ofList [b,d,f]) = true := o_fast [b,d,f] 42 (by decide +kernel) (by decide +kernel)
theorem o_bdg : rowAll outerCheck (CellSet.ofList [b,d,g]) = true := o_fast [b,d,g] 74 (by decide +kernel) (by decide +kernel)
theorem o_bdh : rowAll outerCheck (CellSet.ofList [b,d,h]) = true := o_fast [b,d,h] 138 (by decide +kernel) (by decide +kernel)
theorem o_bdi : rowAll outerCheck (CellSet.ofList [b,d,i]) = true := o_fast [b,d,i] 266 (by decide +kernel) (by decide +kernel)
theorem o_bdj : rowAll outerCheck (CellSet.ofList [b,d,j]) = true := o_fast [b,d,j] 522 (by decide +kernel) (by decide +kernel)
theorem o_bef : rowAll outerCheck (CellSet.ofList [b,e,f]) = true := o_fast [b,e,f] 50 (by decide +kernel) (by decide +kernel)
theorem o_beg : rowAll outerCheck (CellSet.ofList [b,e,g]) = true := o_fast [b,e,g] 82 (by decide +kernel) (by decide +kernel)
theorem o_beh : rowAll outerCheck (CellSet.ofList [b,e,h]) = true := o_fast [b,e,h] 146 (by decide +kernel) (by decide +kernel)
theorem o_bei : rowAll outerCheck (CellSet.ofList [b,e,i]) = true := o_fast [b,e,i] 274 (by decide +kernel) (by decide +kernel)
theorem o_bej : rowAll outerCheck (CellSet.ofList [b,e,j]) = true := o_fast [b,e,j] 530 (by decide +kernel) (by decide +kernel)
theorem o_bfg : rowAll outerCheck (CellSet.ofList [b,f,g]) = true := o_fast [b,f,g] 98 (by decide +kernel) (by decide +kernel)
theorem o_bfh : rowAll outerCheck (CellSet.ofList [b,f,h]) = true := o_fast [b,f,h] 162 (by decide +kernel) (by decide +kernel)
theorem o_bfi : rowAll outerCheck (CellSet.ofList [b,f,i]) = true := o_fast [b,f,i] 290 (by decide +kernel) (by decide +kernel)
theorem o_bfj : rowAll outerCheck (CellSet.ofList [b,f,j]) = true := o_fast [b,f,j] 546 (by decide +kernel) (by decide +kernel)
theorem o_bgh : rowAll outerCheck (CellSet.ofList [b,g,h]) = true := o_fast [b,g,h] 194 (by decide +kernel) (by decide +kernel)
theorem o_bgi : rowAll outerCheck (CellSet.ofList [b,g,i]) = true := o_fast [b,g,i] 322 (by decide +kernel) (by decide +kernel)
theorem o_bgj : rowAll outerCheck (CellSet.ofList [b,g,j]) = true := o_fast [b,g,j] 578 (by decide +kernel) (by decide +kernel)
theorem o_bhi : rowAll outerCheck (CellSet.ofList [b,h,i]) = true := o_fast [b,h,i] 386 (by decide +kernel) (by decide +kernel)
theorem o_bhj : rowAll outerCheck (CellSet.ofList [b,h,j]) = true := o_fast [b,h,j] 642 (by decide +kernel) (by decide +kernel)
theorem o_bij : rowAll outerCheck (CellSet.ofList [b,i,j]) = true := o_fast [b,i,j] 770 (by decide +kernel) (by decide +kernel)
theorem o_cde : rowAll outerCheck (CellSet.ofList [c,d,e]) = true := o_fast [c,d,e] 28 (by decide +kernel) (by decide +kernel)
theorem o_cdf : rowAll outerCheck (CellSet.ofList [c,d,f]) = true := o_fast [c,d,f] 44 (by decide +kernel) (by decide +kernel)
theorem o_cdg : rowAll outerCheck (CellSet.ofList [c,d,g]) = true := o_fast [c,d,g] 76 (by decide +kernel) (by decide +kernel)
theorem o_cdh : rowAll outerCheck (CellSet.ofList [c,d,h]) = true := o_fast [c,d,h] 140 (by decide +kernel) (by decide +kernel)
theorem o_cdi : rowAll outerCheck (CellSet.ofList [c,d,i]) = true := o_fast [c,d,i] 268 (by decide +kernel) (by decide +kernel)
theorem o_cdj : rowAll outerCheck (CellSet.ofList [c,d,j]) = true := o_fast [c,d,j] 524 (by decide +kernel) (by decide +kernel)
theorem o_cef : rowAll outerCheck (CellSet.ofList [c,e,f]) = true := o_fast [c,e,f] 52 (by decide +kernel) (by decide +kernel)
theorem o_ceg : rowAll outerCheck (CellSet.ofList [c,e,g]) = true := o_fast [c,e,g] 84 (by decide +kernel) (by decide +kernel)
theorem o_ceh : rowAll outerCheck (CellSet.ofList [c,e,h]) = true := o_fast [c,e,h] 148 (by decide +kernel) (by decide +kernel)
theorem o_cei : rowAll outerCheck (CellSet.ofList [c,e,i]) = true := o_fast [c,e,i] 276 (by decide +kernel) (by decide +kernel)
theorem o_cej : rowAll outerCheck (CellSet.ofList [c,e,j]) = true := o_fast [c,e,j] 532 (by decide +kernel) (by decide +kernel)
theorem o_cfg : rowAll outerCheck (CellSet.ofList [c,f,g]) = true := o_fast [c,f,g] 100 (by decide +kernel) (by decide +kernel)
theorem o_cfh : rowAll outerCheck (CellSet.ofList [c,f,h]) = true := o_fast [c,f,h] 164 (by decide +kernel) (by decide +kernel)
theorem o_cfi : rowAll outerCheck (CellSet.ofList [c,f,i]) = true := o_fast [c,f,i] 292 (by decide +kernel) (by decide +kernel)
theorem o_cfj : rowAll outerCheck (CellSet.ofList [c,f,j]) = true := o_fast [c,f,j] 548 (by decide +kernel) (by decide +kernel)
theorem o_cgh : rowAll outerCheck (CellSet.ofList [c,g,h]) = true := o_fast [c,g,h] 196 (by decide +kernel) (by decide +kernel)
theorem o_cgi : rowAll outerCheck (CellSet.ofList [c,g,i]) = true := o_fast [c,g,i] 324 (by decide +kernel) (by decide +kernel)
theorem o_cgj : rowAll outerCheck (CellSet.ofList [c,g,j]) = true := o_fast [c,g,j] 580 (by decide +kernel) (by decide +kernel)
theorem o_chi : rowAll outerCheck (CellSet.ofList [c,h,i]) = true := o_fast [c,h,i] 388 (by decide +kernel) (by decide +kernel)
theorem o_chj : rowAll outerCheck (CellSet.ofList [c,h,j]) = true := o_fast [c,h,j] 644 (by decide +kernel) (by decide +kernel)
theorem o_cij : rowAll outerCheck (CellSet.ofList [c,i,j]) = true := o_fast [c,i,j] 772 (by decide +kernel) (by decide +kernel)
theorem o_def : rowAll outerCheck (CellSet.ofList [d,e,f]) = true := o_fast [d,e,f] 56 (by decide +kernel) (by decide +kernel)
theorem o_deg : rowAll outerCheck (CellSet.ofList [d,e,g]) = true := o_fast [d,e,g] 88 (by decide +kernel) (by decide +kernel)
theorem o_deh : rowAll outerCheck (CellSet.ofList [d,e,h]) = true := o_fast [d,e,h] 152 (by decide +kernel) (by decide +kernel)
theorem o_dei : rowAll outerCheck (CellSet.ofList [d,e,i]) = true := o_fast [d,e,i] 280 (by decide +kernel) (by decide +kernel)
theorem o_dej : rowAll outerCheck (CellSet.ofList [d,e,j]) = true := o_fast [d,e,j] 536 (by decide +kernel) (by decide +kernel)
theorem o_dfg : rowAll outerCheck (CellSet.ofList [d,f,g]) = true := o_fast [d,f,g] 104 (by decide +kernel) (by decide +kernel)
theorem o_dfh : rowAll outerCheck (CellSet.ofList [d,f,h]) = true := o_fast [d,f,h] 168 (by decide +kernel) (by decide +kernel)
theorem o_dfi : rowAll outerCheck (CellSet.ofList [d,f,i]) = true := o_fast [d,f,i] 296 (by decide +kernel) (by decide +kernel)
theorem o_dfj : rowAll outerCheck (CellSet.ofList [d,f,j]) = true := o_fast [d,f,j] 552 (by decide +kernel) (by decide +kernel)
theorem o_dgh : rowAll outerCheck (CellSet.ofList [d,g,h]) = true := o_fast [d,g,h] 200 (by decide +kernel) (by decide +kernel)
theorem o_dgi : rowAll outerCheck (CellSet.ofList [d,g,i]) = true := o_fast [d,g,i] 328 (by decide +kernel) (by decide +kernel)
theorem o_dgj : rowAll outerCheck (CellSet.ofList [d,g,j]) = true := o_fast [d,g,j] 584 (by decide +kernel) (by decide +kernel)
theorem o_dhi : rowAll outerCheck (CellSet.ofList [d,h,i]) = true := o_fast [d,h,i] 392 (by decide +kernel) (by decide +kernel)
theorem o_dhj : rowAll outerCheck (CellSet.ofList [d,h,j]) = true := o_fast [d,h,j] 648 (by decide +kernel) (by decide +kernel)
theorem o_dij : rowAll outerCheck (CellSet.ofList [d,i,j]) = true := o_fast [d,i,j] 776 (by decide +kernel) (by decide +kernel)
theorem o_efg : rowAll outerCheck (CellSet.ofList [e,f,g]) = true := o_fast [e,f,g] 112 (by decide +kernel) (by decide +kernel)
theorem o_efh : rowAll outerCheck (CellSet.ofList [e,f,h]) = true := o_fast [e,f,h] 176 (by decide +kernel) (by decide +kernel)
theorem o_efi : rowAll outerCheck (CellSet.ofList [e,f,i]) = true := o_fast [e,f,i] 304 (by decide +kernel) (by decide +kernel)
theorem o_efj : rowAll outerCheck (CellSet.ofList [e,f,j]) = true := o_fast [e,f,j] 560 (by decide +kernel) (by decide +kernel)
theorem o_egh : rowAll outerCheck (CellSet.ofList [e,g,h]) = true := o_fast [e,g,h] 208 (by decide +kernel) (by decide +kernel)
theorem o_egi : rowAll outerCheck (CellSet.ofList [e,g,i]) = true := o_fast [e,g,i] 336 (by decide +kernel) (by decide +kernel)
theorem o_egj : rowAll outerCheck (CellSet.ofList [e,g,j]) = true := o_fast [e,g,j] 592 (by decide +kernel) (by decide +kernel)
theorem o_ehi : rowAll outerCheck (CellSet.ofList [e,h,i]) = true := o_fast [e,h,i] 400 (by decide +kernel) (by decide +kernel)
theorem o_ehj : rowAll outerCheck (CellSet.ofList [e,h,j]) = true := o_fast [e,h,j] 656 (by decide +kernel) (by decide +kernel)
theorem o_eij : rowAll outerCheck (CellSet.ofList [e,i,j]) = true := o_fast [e,i,j] 784 (by decide +kernel) (by decide +kernel)
theorem o_fgh : rowAll outerCheck (CellSet.ofList [f,g,h]) = true := o_fast [f,g,h] 224 (by decide +kernel) (by decide +kernel)
theorem o_fgi : rowAll outerCheck (CellSet.ofList [f,g,i]) = true := o_fast [f,g,i] 352 (by decide +kernel) (by decide +kernel)
theorem o_fgj : rowAll outerCheck (CellSet.ofList [f,g,j]) = true := o_fast [f,g,j] 608 (by decide +kernel) (by decide +kernel)
theorem o_fhi : rowAll outerCheck (CellSet.ofList [f,h,i]) = true := o_fast [f,h,i] 416 (by decide +kernel) (by decide +kernel)
theorem o_fhj : rowAll outerCheck (CellSet.ofList [f,h,j]) = true := o_fast [f,h,j] 672 (by decide +kernel) (by decide +kernel)
theorem o_fij : rowAll outerCheck (CellSet.ofList [f,i,j]) = true := o_fast [f,i,j] 800 (by decide +kernel) (by decide +kernel)
theorem o_ghi : rowAll outerCheck (CellSet.ofList [g,h,i]) = true := o_fast [g,h,i] 448 (by decide +kernel) (by decide +kernel)
theorem o_ghj : rowAll outerCheck (CellSet.ofList [g,h,j]) = true := o_fast [g,h,j] 704 (by decide +kernel) (by decide +kernel)
theorem o_gij : rowAll outerCheck (CellSet.ofList [g,i,j]) = true := o_fast [g,i,j] 832 (by decide +kernel) (by decide +kernel)
theorem o_hij : rowAll outerCheck (CellSet.ofList [h,i,j]) = true := o_fast [h,i,j] 896 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `outerCheck` holds on every live board. -/
theorem outerCheck_all : everyBoard outerCheck = true := by
  show XFoundation.triples.all (rowAll outerCheck) = true
  rw [XFoundation.triples, tripleWords_eq]
  simp only [blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    o_abc, o_abd, o_abe, o_abf, o_abg, o_abh, o_abi, o_abj, o_acd, o_ace, o_acf, o_acg, o_ach, o_aci, o_acj, o_ade, o_adf, o_adg, o_adh, o_adi, o_adj, o_aef, o_aeg, o_aeh, o_aei, o_aej, o_afg, o_afh, o_afi, o_afj, o_agh, o_agi, o_agj, o_ahi, o_ahj, o_aij, o_bcd, o_bce, o_bcf, o_bcg, o_bch, o_bci, o_bcj, o_bde, o_bdf, o_bdg, o_bdh, o_bdi, o_bdj, o_bef, o_beg, o_beh, o_bei, o_bej, o_bfg, o_bfh, o_bfi, o_bfj, o_bgh, o_bgi, o_bgj, o_bhi, o_bhj, o_bij, o_cde, o_cdf, o_cdg, o_cdh, o_cdi, o_cdj, o_cef, o_ceg, o_ceh, o_cei, o_cej, o_cfg, o_cfh, o_cfi, o_cfj, o_cgh, o_cgi, o_cgj, o_chi, o_chj, o_cij, o_def, o_deg, o_deh, o_dei, o_dej, o_dfg, o_dfh, o_dfi, o_dfj, o_dgh, o_dgi, o_dgj, o_dhi, o_dhj, o_dij, o_efg, o_efh, o_efi, o_efj, o_egh, o_egi, o_egj, o_ehi, o_ehj, o_eij, o_fgh, o_fgi, o_fgj, o_fhi, o_fhj, o_fij, o_ghi, o_ghj, o_gij, o_hij, Bool.true_and]

/-! ## What the check gives -/

/-- An outer R start (the chapter's "바깥 출발"): an R start that is not central. -/
def Outer (s : Pos) : Prop := RSource.admitted s.val = true ∧ RStartCentral.central s.val = false

theorem outer_checked {s : Pos} (h : Outer s) :
    outerGood s.val = true ∧ RMemory.immediate s.val = false := by
  have c := everyBoard_at outerCheck_all s.val (RSource.admitted_live h.1)
  have t : (s.val.turn == Player.first) = true := by simp [RSource.admitted_turn h.1]
  simpa [outerCheck, t, h.1, h.2] using c

theorem outer_good {s : Pos} (h : Outer s) :
    (RSource.targets s.val).contains (outerTarget s.val) = true ∧
      (centerSafe (outerTarget s.val) = true ∨ level (outerTarget s.val) < outside) := by
  have g := (outer_checked h).1
  simp only [outerGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at g
  exact ⟨g.1.2, g.2⟩

/-- The rule's move is one of the actual moves. -/
theorem outer_move {s : Pos} (h : Outer s) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = outerTarget s.val := by
  have mem : outerTarget s.val ∈ RSource.targets s.val := by simpa using (outer_good h).1
  exact (RSource.mem_targets_iff (RSource.admitted_live h.1) _).mp mem

theorem outer_target {s : Pos} (h : Outer s) :
    centerSafe (outerTarget s.val) = true ∨ level (outerTarget s.val) < outside :=
  (outer_good h).2

/-- **Theorem S (outer starts).** The rule's move is a legal move, and it lands on a W1 arrival
or on the base or a gate of height at most 3. -/
theorem theorem_S_outer (s : Pos) (h : Outer s) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = outerTarget s.val ∧
      (W1 q ∨ level q.val < outside) := by
  obtain ⟨q, legal, eq⟩ := outer_move h
  refine ⟨q, legal, eq, ?_⟩
  unfold W1
  rw [eq]
  exact outer_target h

/-! ## 5.3: every R start -/

/-- Black's first move at an R start: the central rule at a central start, the outer rule
otherwise. -/
def firstTarget (x : Board) : Board :=
  if RStartCentral.central x then RStartCentral.startTarget x else outerTarget x

/-- At every R start the first move is an actual move, it lands on a W1 arrival or on a level at
most 3, and Black has no immediate ejection. -/
theorem first_checked {s : Pos} (h : RSource.Source s) :
    (∃ q : Pos, Rules.game.Move s q ∧ q.val = firstTarget s.val) ∧
      (centerSafe (firstTarget s.val) = true ∨ level (firstTarget s.val) < outside) ∧
      RMemory.immediate s.val = false := by
  by_cases c : RStartCentral.central s.val = true
  · have st : RStartCentral.Start s := ⟨h, c⟩
    have eq : firstTarget s.val = RStartCentral.startTarget s.val := by simp [firstTarget, c]
    rw [eq]
    exact ⟨RStartCentral.start_move st, RStartCentral.start_target st, RStartCentral.start_quiet st⟩
  · have o : Outer s := ⟨h, by simpa using c⟩
    have eq : firstTarget s.val = outerTarget s.val := by simp [firstTarget, c]
    rw [eq]
    exact ⟨outer_move o, outer_target o, (outer_checked o).2⟩

/-- **Theorem S (every R start).** -/
theorem theorem_S (s : Pos) (h : RSource.Source s) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = firstTarget s.val ∧
      (W1 q ∨ level q.val < outside) := by
  obtain ⟨⟨q, legal, eq⟩, target, _⟩ := first_checked h
  refine ⟨q, legal, eq, ?_⟩
  unfold W1
  rw [eq]
  exact target

/-- Black's first move: the board the rule names, as a position. -/
def firstChosen (s : Pos) (h : RSource.Source s) : Pos :=
  ⟨firstTarget s.val, by
    obtain ⟨q, _, eq⟩ := (first_checked h).1
    exact eq ▸ q.property⟩

theorem firstChosen_legal {s : Pos} (h : RSource.Source s) :
    Rules.game.Move s (firstChosen s h) := by
  obtain ⟨q, legal, eq⟩ := (first_checked h).1
  have same : q = firstChosen s h := Subtype.ext eq
  exact same ▸ legal

theorem first_after {s : Pos} (h : RSource.Source s) : RStartCentral.After (firstChosen s h) := by
  rcases (first_checked h).2.1 with cs | lt
  · exact Or.inr (Or.inr (Or.inr cs))
  · by_cases z : level (firstTarget s.val) = 0
    · exact Or.inr (Or.inl z)
    · exact Or.inl ⟨Nat.one_le_iff_ne_zero.mpr z, lt⟩

/-- An R start is a Black turn without an immediate ejection, so it is not yet "after". -/
theorem first_not_after {s : Pos} (h : RSource.Source s) : ¬ RStartCentral.After s := by
  have turn := RSource.admitted_turn h
  have gray : level s.val < outside → False := by
    intro lt
    have g := (level_guard lt).2
    rw [turn] at g
    cases g
  rintro (⟨_, lt⟩ | z | w0 | w1)
  · exact gray lt
  · exact gray (zero_lt z)
  · have q := (first_checked h).2.2
    rw [w0.2.2] at q
    cases q
  · unfold W1 centerSafe at w1
    simp [turn] at w1

/-- Stage one: the single ply of the first move, at every R start. -/
noncomputable def firstRegion : RegionData Rules.game .first RSource.Source RStartCentral.After where
  live _ h := Rules.live_board_no_winner _ (RSource.admitted_live h)
  own s h _ := ⟨firstChosen s h, firstChosen_legal h, Or.inr (first_after h)⟩
  opponent _ _ h turn _ := absurd (RSource.admitted_turn h) turn
  selection s h _ := ⟨firstChosen s h, firstChosen_legal h, Or.inr (first_after h)⟩

/-- At an R start Black plays the rule's move. -/
theorem first_plays_rule {s : Pos} (h : RSource.Source s) :
    (firstRegion.move s).val = firstTarget s.val := by
  have hp : Rules.game.turn s = .first := RSource.admitted_turn h
  simp only [RegionData.move, dite_eq_left h, dite_eq_left hp]
  rfl

/-- Stage one lasts one ply. -/
theorem first_ranked : RankData firstRegion (fun _ => 1) where
  positive _ _ := Nat.one_pos
  decrease s t h legal follows notAfter := by
    rcases firstRegion.closed h legal follows with st | after
    · have tturn : t.val.turn = .second := by
        have m := Rules.move_turn legal
        change t.val.turn = s.val.turn.other at m
        rw [m, RSource.admitted_turn h]
        rfl
      have bturn := RSource.admitted_turn st
      rw [tturn] at bturn
      cases bturn
    · exact absurd after notAfter

/-- Black's strategy from an R start: the rule's first move, then Theorem G's strategy
(`RStartCentral.later`). -/
noncomputable def strategy (s : Pos) : Strategy Rules.game .first :=
  handoffStrategy firstRegion RStartCentral.later s

theorem strategy_safe (s : Pos) (h : RSource.Source s) : SafeFrom (strategy s) s :=
  handoff_safe firstRegion RStartCentral.later RStartCentral.later_safe h

/-- The strategy's first move is the rule's move. -/
theorem first_move (s : Pos) (h : RSource.Source s) :
    ((strategy s).choose (strategy s).init s).val = firstTarget s.val := by
  have init : (strategy s).init = HandoffMemory.pending := by
    simp only [strategy, handoffStrategy, enterBase, dite_eq_right (first_not_after h)]
  rw [init]
  exact first_plays_rule h

/-- **Corollary R, non-loss.** Black does not lose from any R start. -/
theorem nonloss (s : Pos) (h : RSource.Source s) : Nonloss Rules.game .first s :=
  ⟨strategy s, strategy_safe s h⟩

/-- **Corollary R, 7 plies.** On every play of 7 plies or more that follows the strategy from an
R start, both handoffs have happened: the first move is behind (`base b`), and stage two has
handed over to `arrival b'`, a non-loss strategy from the base or from a W0 or W1 board
(`base b' m`). 7 = 1 + 2·3 bounds the handover, not the length of the game. -/
theorem handoff_by_seven (s : Pos) (h : RSource.Source s) {n : Nat}
    {memory : HandoffMemory RStartCentral.After RStartCentral.later}
    {x : Pos} (reach : Reach (strategy s) s n memory x) (elapsed : 7 ≤ n) :
    ∃ (b : {t : Pos // RStartCentral.After t}) (b' : {t : Pos // Arrive t})
      (m : (arrival b').Memory),
      memory = HandoffMemory.base b (HandoffMemory.base b' m) := by
  have one : (fun _ : Pos => 1) s ≤ n := by show 1 ≤ n; omega
  obtain ⟨b, inner, eq⟩ := fr_handoff_by_rank firstRegion first_ranked RStartCentral.later h reach one
  subst eq
  have budget := handoff_budget firstRegion first_ranked RStartCentral.later h reach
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
  · obtain ⟨m, eq, _⟩ := RStartCentral.reach_arrived arr after
    exact ⟨b, ⟨b.val, arr⟩, m, by rw [eq]⟩

end Abalone.RStartOuter
