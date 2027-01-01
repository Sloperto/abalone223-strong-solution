import Abalone.RSource
import Abalone.CenterWin
import Abalone.ImmediateWin
import AbstractGame.Rank

/-!
# R's base and its seven gates (2026-11-24)

The Lean side of `proofs_v2/R_BRACE_AND_GATES.ko.md`. Each item of the chapter is one definition
here, and the kernel looks at **one Black move per Black turn**: the move the rule table names.

| chapter | Lean |
|---|---|
| 0, W0 (immediate ejection) | `RMemory.immediate`, the fourteen pair-and-victim patterns; won by `ImmediateWin` |
| 0, W1 (safe two centres), its arrival | `centerSafe`; won by `CenterWin.black_owner_waiting` |
| 0, allowed Gray turn | `permitted` (with Black holding one centre, Gray's only way to both centres is the push of 4.2, `centerPush`) |
| 1, the board and the four symmetries | `Board`, `transform`, `frameOf` (first of I, L, H, R) |
| 2.1, braced Black and the seven d-frame shapes | `braced`, `sevenShapes` |
| 2.4, BR3: the Black rule, W1 rows first | `braceRule` |
| 2.5, BR4: the 26 pre-block boards | `preBlockRows`, `preBlock` |
| 2.6, the base | `braceBase`, `cycles`, `cycle`, `base` |
| 3.1, 3.2, the two cycles' Black moves | `cycleRule` (`ij→fg`); K1's Black turn is braced (`braceRule`), A0/A1's Black turns ace, abe use `gateRule` |
| 4.1, the seven gates and heights | `gates`, `gateAt`, `level` |
| 4.2–4.5, the gates' Black moves | `gateRule` |
| Black's move on the board | `blackMove`, `ruleTarget` |
| Theorem B | `theorem_B` |
| Theorem G | `theorem_G`, `gate_nonloss` |

`level x` is 0 on the base, the least height of a gate containing `x`, or `outside` = 4.
`check x`: for every Gray move `y` from a board with `level x < 4`, Gray has not ejected and
either Black ejects at once (W0) or the rule's move is a legal move of `y` that lands on a W1
arrival or on a level below `x` (below 1 on the base). The kernel computes `check` on every live
board, one block per Black triple (`c_abc` … `c_hij`). Black's move is never searched: the
target is computed by the rule and the kernel only confirms that it is one of the actual moves.

Not used: R's nonloss theorems (`RWhole…`, `RColorNonloss`, the old `RBase…`, `RGate…`), the
search, the chapter, level and distance tables. Not proved here: the R starts' first move
(the start split), hence no 7-ply statement; BR2's claim that Black loses on a block is not
needed by Theorem B and is not checked.
-/

namespace Abalone.RBaseGates
open AbstractGame Abalone Cell10

/-! ## 0. Words, frames and Black's moves -/

/-- Exactly the cells `xs`. -/
def isWord (s : CellSet) (xs : List Cell10) : Bool := s == CellSet.ofList xs

/-- The first frame of I, L, H, R that carries `s` onto one of `shapes`. -/
def frameOf (shapes : List (List Cell10)) (s : CellSet) : Option Frame4 :=
  Frame4.all.find? fun fr => shapes.any (isWord (s.transform fr))

/-- A Black move written in the frame of its rule: the cells Black leaves and enters, and the
Gray marble a push moves (only `de→ef` pushing f to g). -/
structure Step where
  leave : List Cell10
  enter : List Cell10
  grayLeave : List Cell10
  grayEnter : List Cell10

/-- A move of one marble, or of two marbles along a line or side by side. -/
def go (leave enter : List Cell10) : Step := ⟨leave, enter, [], []⟩

/-- `de→ef` that pushes Gray's f to g. -/
def pushFG : Step := ⟨[d,e], [e,f], [f], [g]⟩

/-- The board after the move, Gray to move. -/
def Step.play (m : Step) (u : Board) : Board :=
  ⟨Rules.replace u.black m.leave m.enter, Rules.replace u.gray m.grayLeave m.grayEnter, .second⟩

/-! ## 2. The brace region -/

/-- 2.1: exactly one centre and at least one end cell d, g. -/
def braced (s : CellSet) : Bool := RMemory.oneCenter s && RMemory.supported s

/-- 2.1: the seven shapes of the d-frame (four robust, three not). -/
def sevenShapes : List (List Cell10) :=
  [[d,e,g], [b,d,e], [b,d,f], [c,d,f], [a,d,e], [a,d,f], [c,d,e]]

/-- 2.4, BR3: Black's move in the d-frame. Rows marked W1 are the wins the proof of BR3 uses
to place Gray; the remaining rows are the table of the chapter. -/
def braceRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [d,e,g] then some <|
    if !G f then go [g] [f]                                    -- W1
    else if !G a && !(G b && G c) then go [d] [a]
    else if !G h then go [d] [h] else go [g] [c]
  else if isWord bl [b,d,e] then some <|
    if !G f then go [d,e] [e,f]                                -- W1
    else if !G g then pushFG                                   -- W1
    else if G a then go [b,e] [e,h] else go [b] [a]
  else if isWord bl [b,d,f] then some <|
    if !G e then go [b] [e]                                    -- W1
    else if G h && G i then go [b] [c] else go [b,f] [f,j]
  else if isWord bl [c,d,f] then some <|
    if G a && G e then (if G g then go [c] [b] else go [c] [g]) else go [c,f] [f,i]
  else if isWord bl [a,d,e] then some <|
    if G c && G f then (if !G g then pushFG else go [a] [b])  -- pushFG: W1
    else go [a,e] [e,i]
  else if isWord bl [a,d,f] then some <|
    if !G e then go [a] [e] else go [a] [b]                    -- a→e: W1
  else if isWord bl [c,d,e] then some <|
    if !G f then go [c] [f]                                    -- W1
    else if !G g && !(G a && G b) then pushFG                  -- W1
    else if G b then go [c] [g]
    else if isWord gr [f,g,j] then go [d,e] [h,i]
    else go [c] [b]
  else none

/-- 2.5, BR4: the pre-block boards in the d-frame (Gray to move). -/
def preBlockRows : List (List Cell10 × List (List Cell10)) :=
  [([a,d,e], [[b,f,g], [b,f,i], [b,g,j], [c,f,j]]),
   ([c,d,e], [[a,f,g], [b,f,j], [b,g,i], [b,g,j], [b,i,j], [f,g,j]]),
   ([a,d,f], [[b,e,g], [b,e,h], [b,e,j], [c,e,g], [c,e,h], [c,e,j], [e,g,h], [e,h,j],
              [b,g,h], [b,g,i], [b,h,i], [b,h,j], [b,i,j], [c,h,i], [g,h,i], [h,i,j]])]

def preBlock (x : Board) : Bool :=
  match frameOf sevenShapes x.black with
  | none => false
  | some fr =>
    let u := transform fr x
    preBlockRows.any fun row => isWord u.black row.1 && row.2.any (isWord u.gray)

/-! ## 0 and 4.2. Allowed Gray turns -/

/-- 4.2: Gray's push of Black's centre along d–e–f–g (fg pushes e to d, or de pushes f to g). -/
def centerPush (x : Board) : Option Board :=
  let B := x.black.has
  let G := x.gray.has
  if B e && G f && G g && !B d && !G d then
    some ⟨Rules.replace x.black [e] [d], Rules.replace x.gray [g] [e], .first⟩
  else if B f && G d && G e && !B g && !G g then
    some ⟨Rules.replace x.black [f] [g], Rules.replace x.gray [d] [f], .first⟩
  else none

/-- An allowed Gray turn: no Gray ejection, Gray does not hold both centres, and the centre push,
if any, leaves Black an immediate ejection. On boards where Black holds exactly one centre this is
the chapter's allowed turn, since there the push is Gray's only way to both centres. -/
def permitted (x : Board) : Bool :=
  Rules.liveBoard x && x.turn == .second && !RMemory.immediate x &&
    !RMemory.bothCenters x.gray &&
    (match centerPush x with
     | none => true
     | some y => RMemory.immediate y)

/-! ## 2.6 and 3. The base -/

def braceBase (x : Board) : Bool := permitted x && braced x.black && !preBlock x

/-- 3.1 K0, K1, K2 and 3.2 A0, A1 (Black, Gray; Gray to move). -/
def cycles : List (List Cell10 × List Cell10) :=
  [([a,i,j], [d,e,h]), ([a,f,g], [b,d,e]), ([a,i,j], [b,e,h]), ([a,c,e], [d,f,j]), ([a,b,e], [d,f,g])]

def cycle (x : Board) : Bool :=
  Rules.liveBoard x && x.turn == .second &&
    Frame4.all.any fun fr =>
      let u := transform fr x
      cycles.any fun row => isWord u.black row.1 && isWord u.gray row.2

def base (x : Board) : Bool := braceBase x || cycle x

/-- 3.1: in the end-pair cycle Black aij answers `ij→fg`. -/
def cycleRule (bl : CellSet) : Option Step :=
  if isWord bl [a,i,j] then some (go [i,j] [f,g]) else none

/-! ## 4. The seven gates -/

structure Gate where
  shape : List Cell10
  cond : CellSet → Bool
  height : Nat

/-- 4.1: Black shape, Gray condition (in the gate's own frame), height. -/
def gates : List Gate :=
  [⟨[a,c,e], fun w => !(isWord w [b,g,j] || isWord w [g,i,j]), 1⟩,
   ⟨[a,f,i], fun w => w.has e && !w.has d && !w.has h, 1⟩,
   ⟨[a,b,f], fun w => w.has c || w.has g, 1⟩,
   ⟨[a,b,e], fun w => w.has d || isWord w [c,f,g], 2⟩,
   ⟨[a,e,j], fun w => !isWord w [b,g,i], 2⟩,
   ⟨[a,e,h], fun w => !(isWord w [b,f,j] || isWord w [c,f,i] || isWord w [c,g,j]), 3⟩,
   ⟨[b,e,i], fun w => !isWord w [c,g,j], 3⟩]

def gateAt (x : Board) (gt : Gate) : Bool :=
  Frame4.all.any fun fr =>
    let u := transform fr x
    isWord u.black gt.shape && gt.cond u.gray

/-- 4.3–4.5: Black's move in the gate's frame (EX4, the gates' cases, DP). -/
def gateRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [a,c,e] then some <|
    if !G f then go [c] [f]                                    -- EX1, W1
    else if !G g then go [c] [g] else if !G d then go [a] [d] else go [c] [b]
  else if isWord bl [a,f,i] then some <|
    if !G e then go [a] [e] else go [a] [d]                    -- a→e: W1
  else if isWord bl [a,b,f] then some <|
    if !G e then go [a] [e]                                    -- W1
    else if G i then go [a] [d] else if G h then go [b] [c] else go [a,b] [b,c]
  else if isWord bl [a,b,e] then some <|
    if !G f then go [b] [f] else go [b] [c]                    -- b→f: W1
  else if isWord bl [a,e,j] then some <|
    if G b && G c then (if G d then go [a,e] [e,i] else go [a] [d])
    else if G f && G g then (if G c then go [e] [b] else go [a,e] [e,i])
    else if !G f then go [j] [f] else go [j] [g]               -- j→f: W1
  else if isWord bl [a,e,h] then some <|
    if isWord gr [c,g,j] then go [h] [d]
    else if G f && G j then go [a,e] [e,i] else go [e,h] [b,e]
  else if isWord bl [b,e,i] then some <|
    if !G f then go [i] [f]                                    -- W1
    else if G j then go [b,e] [e,h] else go [e,i] [a,e]
  else none

/-! ## Black's move on the board -/

def ruleShapes : List (List Cell10) :=
  sevenShapes ++ [[a,c,e], [a,f,i], [a,b,f], [a,b,e], [a,e,j], [a,e,h], [b,e,i], [a,i,j]]

def rule (bl gr : CellSet) : Option Step :=
  match braceRule bl gr with
  | some m => some m
  | none =>
    match gateRule bl gr with
    | some m => some m
    | none => cycleRule bl

/-- Carry the board into the first frame whose Black shape has a rule, play the rule's move there,
and carry the result back (every frame is its own inverse). -/
def blackMove (y : Board) : Option Board :=
  match frameOf ruleShapes y.black with
  | none => none
  | some fr =>
    let u := transform fr y
    match rule u.black u.gray with
    | none => none
    | some m => some (transform fr (m.play u))

/-- The board the rule names (or `y` itself when no rule applies; the checks then fail). -/
def ruleTarget (y : Board) : Board := (blackMove y).getD y

/-! ## Levels and the check -/

def outside : Nat := 4

/-- 0 on the base, the least height of a gate containing `x`, else `outside`. -/
def level (x : Board) : Nat :=
  if !(Rules.liveBoard x && x.turn == .second) then outside
  else if base x then 0
  else if !permitted x then outside
  else gates.foldl (fun m gt => if gateAt x gt then min m gt.height else m) outside

/-- A W1 arrival: Black holds both centres, Gray moves and has no ejection. -/
def centerSafe (t : Board) : Bool :=
  Rules.liveBoard t && t.turn == .second && RMemory.bothCenters t.black && !RMemory.immediate t

/-- The level Black's answer must go below: 1 on the base, the gate's height on a gate. -/
def bound (x : Board) : Nat := max (level x) 1

/-- Black, to move at `y`, ejects at once, or the rule's move is legal and lands on a W1 arrival
or below `k`. -/
def answers (k : Nat) (y : Board) : Bool :=
  RMemory.immediate y ||
    ((RSource.targets y).contains (ruleTarget y) &&
      (centerSafe (ruleTarget y) || decide (level (ruleTarget y) < k)))

/-- Every Gray move from a base or gate board is answered. -/
def check (x : Board) : Bool :=
  !decide (level x < outside) ||
    (RSource.targets x).all fun y => Rules.liveBoard y && answers (bound x) y

/-! ## Every live board -/

def rowAll (p : Board → Bool) (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn => p ⟨bl, gr, tn⟩

def everyBoard (p : Board → Bool) : Bool := XFoundation.triples.all (rowAll p)

theorem everyBoard_at {p : Board → Bool} (h : everyBoard p = true) (x : Board)
    (live : Rules.liveBoard x = true) : p x = true := by
  rcases x with ⟨bl, gr, tu⟩
  have counts := live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have row := List.all_eq_true.mp h _ (XFoundation.triple_cover bl counts.1.2)
  have col := List.all_eq_true.mp row _ (XFoundation.triple_cover gr counts.2)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at col
  cases tu
  · exact col.1
  · exact col.2

/-! ## The kernel check, one block per Black triple -/

/-- The 120 Black triples in the order of `XFoundation.tripleWords`. -/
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


/-! ## Fast 10-bit bridge (`Abalone.XFoundation.Fast10`) -/

section Fast10Bridge
open Abalone.XFoundation.Fast10

theorem isWord_eq10 (s : CellSet) (xs : List Cell10) :
    isWord s xs = (s.encode == cellsMask xs) := by
  unfold isWord
  rw [← encode_ofList xs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => congrArg CellSet.encode h, CellSet.encode_injective⟩

/-- Fast 10-bit `frameOf` for an encoded shape mask list. -/
def frameOf10 (shapes : List Nat) (bm : Nat) : Option Frame4 :=
  Frame4.all.find? fun fr => shapes.any (fun sh => transform10 fr bm == sh)

theorem frameOf10_eq (shapes : List (List Cell10)) (s : CellSet) :
    frameOf shapes s = frameOf10 (shapes.map cellsMask) s.encode := by
  unfold frameOf frameOf10
  congr 1
  funext fr
  rw [List.any_map]
  apply List.any_congr rfl
  intro xs
  change isWord (s.transform fr) xs = (transform10 fr s.encode == cellsMask xs)
  rw [isWord_eq10, transform_encode]

/-- Encoded `(leave, enter, grayLeave, grayEnter)` bitmasks of a `Step`. -/
def stepMasks (m : Step) : Nat × Nat × Nat × Nat :=
  (cellsMask m.leave, cellsMask m.enter, cellsMask m.grayLeave, cellsMask m.grayEnter)

/-- Apply encoded `stepMasks` on 10-bit `(bm, gm)`. -/
def applyStepMasks10 (m : Nat × Nat × Nat × Nat) (bm gm : Nat) : Nat × Nat :=
  (replace10 bm m.1 m.2.1, replace10 gm m.2.2.1 m.2.2.2)

/-- Encoded `sevenShapes` bitmasks. -/
def sevenShapeMasks : List Nat := [88, 26, 42, 44, 25, 41, 28]
theorem sevenShapeMasks_eq : sevenShapes.map cellsMask = sevenShapeMasks := by decide

private def ruleShapeMasks : List Nat := [88, 26, 42, 44, 25, 41, 28, 21, 289, 35, 19, 529, 145, 274, 769]
private theorem ruleShapeMasks_eq : ruleShapes.map cellsMask = ruleShapeMasks := by decide

private def pbRows10 : List (Nat × List Nat) :=
  [(25, [98, 290, 578, 548]),
   (28, [97, 546, 322, 578, 770, 608]),
   (41, [82, 146, 530, 84, 148, 532, 208, 656, 194, 322, 386, 642, 770, 388, 448, 896])]

private theorem pbRows10_eq :
    preBlockRows.map (fun r => (cellsMask r.1, r.2.map cellsMask)) = pbRows10 := by decide

private def pbCheck10 (bm gm : Nat) : Bool :=
  match frameOf10 sevenShapeMasks bm with
  | none => false
  | some fr =>
    let ub := transform10 fr bm
    let ug := transform10 fr gm
    pbRows10.any fun row => ub == row.1 && row.2.any (fun g => ug == g)

private theorem pbCheck10_eq (x : Board) :
    preBlock x = pbCheck10 x.black.encode x.gray.encode := by
  unfold preBlock pbCheck10
  rw [frameOf10_eq, sevenShapeMasks_eq]
  cases frameOf10 sevenShapeMasks x.black.encode with
  | none => rfl
  | some fr =>
    dsimp only
    rw [← pbRows10_eq, List.any_map]
    apply List.any_congr rfl
    intro row
    change (isWord (x.black.transform fr) row.1 && row.2.any (isWord (x.gray.transform fr))) =
      (transform10 fr x.black.encode == cellsMask row.1 &&
        (row.2.map cellsMask).any (fun g => transform10 fr x.gray.encode == g))
    rw [isWord_eq10, transform_encode, List.any_map]
    congr 1
    apply List.any_congr rfl
    intro ys
    change isWord (x.gray.transform fr) ys = (transform10 fr x.gray.encode == cellsMask ys)
    rw [isWord_eq10, transform_encode]

private def centerPush10 (bm gm : Nat) : Option (Nat × Nat) :=
  if bm &&& 16 != 0 && gm &&& 32 != 0 && gm &&& 64 != 0 && !(bm &&& 8 != 0) && !(gm &&& 8 != 0) then
    some (replace10 bm 16 8, replace10 gm 64 16)
  else if bm &&& 32 != 0 && gm &&& 8 != 0 && gm &&& 16 != 0 && !(bm &&& 64 != 0) && !(gm &&& 64 != 0) then
    some (replace10 bm 32 64, replace10 gm 8 32)
  else none

private theorem centerPush10_eq (x : Board) :
    (match centerPush x with | none => true | some y => RMemory.immediate y) =
    (match centerPush10 x.black.encode x.gray.encode with
     | none => true
     | some pr => imm10 pr.1 pr.2) := by
  unfold centerPush centerPush10
  have hbe : x.black.has e = (x.black.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black e
  have hbf : x.black.has f = (x.black.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black f
  have hbd : x.black.has d = (x.black.encode &&& 8 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black d
  have hbg : x.black.has g = (x.black.encode &&& 64 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black g
  have hgd : x.gray.has d = (x.gray.encode &&& 8 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray d
  have hge : x.gray.has e = (x.gray.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray e
  have hgf : x.gray.has f = (x.gray.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray f
  have hgg : x.gray.has g = (x.gray.encode &&& 64 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray g
  simp only [hbe, hbf, hbd, hbg, hgd, hge, hgf, hgg]
  by_cases h1 : (x.black.encode &&& 16 != 0 && x.gray.encode &&& 32 != 0 && x.gray.encode &&& 64 != 0 &&
      !(x.black.encode &&& 8 != 0) && !(x.gray.encode &&& 8 != 0)) = true
  · simp only [h1, ↓reduceIte, immediate_first_eq, replace_encode]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (x.black.encode &&& 32 != 0 && x.gray.encode &&& 8 != 0 && x.gray.encode &&& 16 != 0 &&
        !(x.black.encode &&& 64 != 0) && !(x.gray.encode &&& 64 != 0)) = true
    · simp only [h2, ↓reduceIte, immediate_first_eq, replace_encode]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]

private def permitted10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .second && !imm10 gm bm && !bothCenters10 gm &&
    (match centerPush10 bm gm with | none => true | some pr => imm10 pr.1 pr.2)

private theorem permitted10_eq (x : Board) :
    permitted x = permitted10 x.black.encode x.gray.encode x.turn := by
  rcases x with ⟨bl, gr, tu⟩
  unfold permitted permitted10
  rw [liveBoard_eq, bothCenters_eq, centerPush10_eq]
  cases tu with
  | first =>
    have hfs : (Player.first == Player.second) = false := rfl
    simp only [hfs, Bool.and_false, Bool.false_and]
  | second => rw [immediate_second_eq]

private def cycList10 : List (Nat × Nat) :=
  [(769, 152), (97, 26), (769, 146), (21, 552), (19, 104)]

private theorem cycList10_eq :
    cycles.map (fun r => (cellsMask r.1, cellsMask r.2)) = cycList10 := by decide

private def cycCheck10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .second && inOrbit10 cycList10 bm gm

private theorem cycCheck10_eq (x : Board) :
    cycle x = cycCheck10 x.black.encode x.gray.encode x.turn := by
  unfold cycle cycCheck10 inOrbit10
  rw [liveBoard_eq]
  congr 1
  apply List.any_congr rfl
  intro fr
  dsimp only
  rw [← cycList10_eq, List.any_map]
  apply List.any_congr rfl
  intro row
  change (isWord (x.black.transform fr) row.1 && isWord (x.gray.transform fr) row.2) =
    (transform10 fr x.black.encode == cellsMask row.1 && transform10 fr x.gray.encode == cellsMask row.2)
  rw [isWord_eq10, isWord_eq10, transform_encode, transform_encode]

private def base10 (bm gm : Nat) (tu : Player) : Bool :=
  (permitted10 bm gm tu && (oneCenter10 bm && supported10 bm) && !pbCheck10 bm gm) ||
  cycCheck10 bm gm tu

private theorem base10_eq (x : Board) :
    base x = base10 x.black.encode x.gray.encode x.turn := by
  unfold base braceBase braced base10
  rw [permitted10_eq, oneCenter_eq, supported_eq, pbCheck10_eq, cycCheck10_eq]

private def gateCond10 (idx : Nat) (w : Nat) : Bool :=
  match idx with
  | 0 => !(w == 578 || w == 832)
  | 1 => (w &&& 16 != 0) && !(w &&& 8 != 0) && !(w &&& 128 != 0)
  | 2 => (w &&& 4 != 0) || (w &&& 64 != 0)
  | 3 => (w &&& 8 != 0) || (w == 100)
  | 4 => !(w == 322)
  | 5 => !(w == 546 || w == 292 || w == 580)
  | _ => !(w == 580)

private def gates10 : List (Nat × Nat × Nat) :=
  [(21, 0, 1), (289, 1, 1), (35, 2, 1), (19, 3, 2), (529, 4, 2), (145, 5, 3), (274, 6, 3)]

private def gateAt10 (bm gm : Nat) (sh idx : Nat) : Bool :=
  Frame4.all.any fun fr => transform10 fr bm == sh && gateCond10 idx (transform10 fr gm)

private theorem gateAt10_eq_list (x : Board) :
    gates.foldl (fun m gt => if gateAt x gt then min m gt.height else m) outside =
    gates10.foldl (fun m gt => if gateAt10 x.black.encode x.gray.encode gt.1 gt.2.1 then min m gt.2.2 else m) outside := by
  have hcell : ∀ (s : CellSet) (cell : Cell10), s.has cell = (s.encode &&& (1 <<< cell.index) != 0) :=
    fun s cell => hasCell10_eq s cell
  have hga : ∀ (sh : List Cell10) (cond : CellSet → Bool) (ht idx : Nat),
      (∀ w : CellSet, cond w = gateCond10 idx w.encode) →
      gateAt x ⟨sh, cond, ht⟩ = gateAt10 x.black.encode x.gray.encode (cellsMask sh) idx := by
    intro sh cond ht idx hc
    unfold gateAt gateAt10
    apply List.any_congr rfl
    intro fr
    dsimp only [transform]
    rw [isWord_eq10, transform_encode, hc, transform_encode]
  have h0 : gateAt x ⟨[a,c,e], fun w => !(isWord w [b,g,j] || isWord w [g,i,j]), 1⟩ =
      gateAt10 x.black.encode x.gray.encode 21 0 :=
    hga [a,c,e] _ 1 0 (fun w => by simp only [gateCond10, isWord_eq10]; rfl)
  have h1 : gateAt x ⟨[a,f,i], fun w => w.has e && !w.has d && !w.has h, 1⟩ =
      gateAt10 x.black.encode x.gray.encode 289 1 :=
    hga [a,f,i] _ 1 1 (fun w => by simp only [gateCond10, hcell]; rfl)
  have h2 : gateAt x ⟨[a,b,f], fun w => w.has c || w.has g, 1⟩ =
      gateAt10 x.black.encode x.gray.encode 35 2 :=
    hga [a,b,f] _ 1 2 (fun w => by simp only [gateCond10, hcell]; rfl)
  have h3 : gateAt x ⟨[a,b,e], fun w => w.has d || isWord w [c,f,g], 2⟩ =
      gateAt10 x.black.encode x.gray.encode 19 3 :=
    hga [a,b,e] _ 2 3 (fun w => by simp only [gateCond10, hcell, isWord_eq10]; rfl)
  have h4 : gateAt x ⟨[a,e,j], fun w => !isWord w [b,g,i], 2⟩ =
      gateAt10 x.black.encode x.gray.encode 529 4 :=
    hga [a,e,j] _ 2 4 (fun w => by simp only [gateCond10, isWord_eq10]; rfl)
  have h5 : gateAt x ⟨[a,e,h], fun w => !(isWord w [b,f,j] || isWord w [c,f,i] || isWord w [c,g,j]), 3⟩ =
      gateAt10 x.black.encode x.gray.encode 145 5 :=
    hga [a,e,h] _ 3 5 (fun w => by simp only [gateCond10, isWord_eq10]; rfl)
  have h6 : gateAt x ⟨[b,e,i], fun w => !isWord w [c,g,j], 3⟩ =
      gateAt10 x.black.encode x.gray.encode 274 6 :=
    hga [b,e,i] _ 3 6 (fun w => by simp only [gateCond10, isWord_eq10]; rfl)
  simp only [gates, gates10, List.foldl_cons, List.foldl_nil, h0, h1, h2, h3, h4, h5, h6]

/-- Fast 10-bit `level` (for Gray-to-move boards; `outside` otherwise). -/
def level10 (bm gm : Nat) (tu : Player) : Nat :=
  if !(live10 bm gm && tu == .second) then outside
  else if base10 bm gm tu then 0
  else if !permitted10 bm gm tu then outside
  else gates10.foldl (fun m gt => if gateAt10 bm gm gt.1 gt.2.1 then min m gt.2.2 else m) outside

theorem level10_eq (x : Board) :
    level x = level10 x.black.encode x.gray.encode x.turn := by
  unfold level level10
  rw [liveBoard_eq, base10_eq, permitted10_eq, gateAt10_eq_list]

/-- Fast 10-bit `centerSafe`. -/
def centerSafe10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .second && bothCenters10 bm && !imm10 gm bm

theorem centerSafe10_eq (t : Board) :
    centerSafe t = centerSafe10 t.black.encode t.gray.encode t.turn := by
  rcases t with ⟨bl, gr, tu⟩
  unfold centerSafe centerSafe10
  rw [liveBoard_eq, bothCenters_eq]
  cases tu with
  | first =>
    have hfs : (Player.first == Player.second) = false := rfl
    simp only [hfs, Bool.and_false, Bool.false_and]
  | second => rw [immediate_second_eq]

/-- Fast 10-bit `braceRule` (returns `(leaveM, enterM, grayLeaveM, grayEnterM)`). -/
def brRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let G (bit : Nat) := gm &&& bit != 0
  if bm == 88 then some <|
    if !G 32 then (64, 32, 0, 0)
    else if !G 1 && !(G 2 && G 4) then (8, 1, 0, 0)
    else if !G 128 then (8, 128, 0, 0) else (64, 4, 0, 0)
  else if bm == 26 then some <|
    if !G 32 then (24, 48, 0, 0)
    else if !G 64 then (24, 48, 32, 64)
    else if G 1 then (18, 144, 0, 0) else (2, 1, 0, 0)
  else if bm == 42 then some <|
    if !G 16 then (2, 16, 0, 0)
    else if G 128 && G 256 then (2, 4, 0, 0) else (34, 544, 0, 0)
  else if bm == 44 then some <|
    if G 1 && G 16 then (if G 64 then (4, 2, 0, 0) else (4, 64, 0, 0)) else (36, 288, 0, 0)
  else if bm == 25 then some <|
    if G 4 && G 32 then (if !G 64 then (24, 48, 32, 64) else (1, 2, 0, 0))
    else (17, 272, 0, 0)
  else if bm == 41 then some <|
    if !G 16 then (1, 16, 0, 0) else (1, 2, 0, 0)
  else if bm == 28 then some <|
    if !G 32 then (4, 32, 0, 0)
    else if !G 64 && !(G 1 && G 2) then (24, 48, 32, 64)
    else if G 2 then (4, 64, 0, 0)
    else if gm == 608 then (24, 384, 0, 0)
    else (4, 2, 0, 0)
  else none

/-- Push `Option.map` through `if`. -/
theorem option_map_if {α β : Type} (p : Prop) [Decidable p] (t e : Option α) (f : α → β) :
    (if p then t else e).map f = if p then t.map f else e.map f := by
  split <;> rfl

/-- Push `stepMasks` through `if`. -/
theorem stepMasks_if (p : Prop) [Decidable p] (a b : Step) :
    stepMasks (if p then a else b) = if p then stepMasks a else stepMasks b := by
  split <;> rfl

theorem brRule10_eq (bl gr : CellSet) :
    (braceRule bl gr).map stepMasks = brRule10 bl.encode gr.encode := by
  unfold braceRule brRule10
  have hcell : ∀ cell : Cell10, gr.has cell = (gr.encode &&& (1 <<< cell.index) != 0) :=
    fun cell => hasCell10_eq gr cell
  simp only [isWord_eq10, hcell, option_map_if, Option.map_some, Option.map_none, stepMasks_if]
  rfl

private def gtRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let G (bit : Nat) := gm &&& bit != 0
  if bm == 21 then some <|
    if !G 32 then (4, 32, 0, 0)
    else if !G 64 then (4, 64, 0, 0) else if !G 8 then (1, 8, 0, 0) else (4, 2, 0, 0)
  else if bm == 289 then some <|
    if !G 16 then (1, 16, 0, 0) else (1, 8, 0, 0)
  else if bm == 35 then some <|
    if !G 16 then (1, 16, 0, 0)
    else if G 256 then (1, 8, 0, 0) else if G 128 then (2, 4, 0, 0) else (3, 6, 0, 0)
  else if bm == 19 then some <|
    if !G 32 then (2, 32, 0, 0) else (2, 4, 0, 0)
  else if bm == 529 then some <|
    if G 2 && G 4 then (if G 8 then (17, 272, 0, 0) else (1, 8, 0, 0))
    else if G 32 && G 64 then (if G 4 then (16, 2, 0, 0) else (17, 272, 0, 0))
    else if !G 32 then (512, 32, 0, 0) else (512, 64, 0, 0)
  else if bm == 145 then some <|
    if gm == 580 then (128, 8, 0, 0)
    else if G 32 && G 512 then (17, 272, 0, 0) else (144, 18, 0, 0)
  else if bm == 274 then some <|
    if !G 32 then (256, 32, 0, 0)
    else if G 512 then (18, 144, 0, 0) else (272, 17, 0, 0)
  else none

private theorem gtRule10_eq (bl gr : CellSet) :
    (gateRule bl gr).map stepMasks = gtRule10 bl.encode gr.encode := by
  unfold gateRule gtRule10
  have hcell : ∀ cell : Cell10, gr.has cell = (gr.encode &&& (1 <<< cell.index) != 0) :=
    fun cell => hasCell10_eq gr cell
  simp only [isWord_eq10, hcell, option_map_if, Option.map_some, Option.map_none, stepMasks_if]
  rfl

private def cycRule10 (bm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if bm == 769 then some (768, 96, 0, 0) else none

private theorem cycRule10_eq (bl : CellSet) :
    (cycleRule bl).map stepMasks = cycRule10 bl.encode := by
  unfold cycleRule cycRule10
  simp only [isWord_eq10, option_map_if, Option.map_some, Option.map_none]
  rfl

private def rule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match brRule10 bm gm with
  | some m => some m
  | none =>
    match gtRule10 bm gm with
    | some m => some m
    | none => cycRule10 bm

private theorem rule10_eq (bl gr : CellSet) :
    (rule bl gr).map stepMasks = rule10 bl.encode gr.encode := by
  unfold rule rule10
  have hb := brRule10_eq bl gr
  have hg := gtRule10_eq bl gr
  have hc := cycRule10_eq bl
  cases h1 : braceRule bl gr with
  | some m => rw [h1] at hb; simp [← hb]
  | none =>
    rw [h1] at hb; simp only [Option.map_none] at hb; rw [← hb]
    cases h2 : gateRule bl gr with
    | some m => rw [h2] at hg; simp [← hg]
    | none => rw [h2] at hg; simp only [Option.map_none] at hg; rw [← hg, ← hc]

private def blackMove10 (bm gm : Nat) : Option (Nat × Nat) :=
  match frameOf10 ruleShapeMasks bm with
  | none => none
  | some fr =>
    let ub := transform10 fr bm
    let ug := transform10 fr gm
    match rule10 ub ug with
    | none => none
    | some m =>
      let res := applyStepMasks10 m ub ug
      some (transform10 fr res.1, transform10 fr res.2)

private def ruleTarget10 (bm gm : Nat) (tu : Player) : Nat × Nat × Player :=
  match blackMove10 bm gm with
  | none => (bm, gm, tu)
  | some pr => (pr.1, pr.2, .second)

private theorem ruleTarget10_eq (y : Board) :
    (ruleTarget y).black.encode = (ruleTarget10 y.black.encode y.gray.encode y.turn).1 ∧
    (ruleTarget y).gray.encode = (ruleTarget10 y.black.encode y.gray.encode y.turn).2.1 ∧
    (ruleTarget y).turn = (ruleTarget10 y.black.encode y.gray.encode y.turn).2.2 := by
  unfold ruleTarget blackMove ruleTarget10 blackMove10
  rw [frameOf10_eq, ruleShapeMasks_eq]
  cases frameOf10 ruleShapeMasks y.black.encode with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some fr =>
    dsimp only [transform]
    have hr := rule10_eq (y.black.transform fr) (y.gray.transform fr)
    rw [transform_encode, transform_encode] at hr
    cases h1 : rule (y.black.transform fr) (y.gray.transform fr) with
    | none =>
      rw [h1] at hr; simp only [Option.map_none] at hr; rw [← hr]
      exact ⟨rfl, rfl, rfl⟩
    | some m =>
      rw [h1] at hr; simp only [Option.map_some] at hr; rw [← hr]
      dsimp only [Option.getD, transform, Step.play, applyStepMasks10, stepMasks]
      rw [transform_encode, transform_encode, replace_encode, replace_encode,
        transform_encode, transform_encode]
      exact ⟨rfl, rfl, rfl⟩

/-- `RSource.targets` `contains` in 10-bit form for a live board. -/
theorem targets_contains_eq10 {x : Board} (hlive : Rules.liveBoard x = true) (t : Board) :
    (RSource.targets x).contains t =
      ((t.turn == x.turn.other) &&
        hasTarget10 (Rules.own x).encode (Rules.opponent x).encode
          (if x.turn == .first then t.black.encode else t.gray.encode)
          (if x.turn == .first then t.gray.encode else t.black.encode)) := by
  unfold RSource.targets
  rw [dite_eq_left hlive]
  exact contains_eraseDups_successors_eq ⟨x, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩ hlive t

/-- `RSource.targets` `all` in 10-bit form for a live board. -/
theorem targets_all_eq10 {x : Board} (hlive : Rules.liveBoard x = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own x).encode (Rules.opponent x).encode,
      P (decodeNext x.turn p) = P10 p) :
    (RSource.targets x).all P =
      (succs10 (Rules.own x).encode (Rules.opponent x).encode).all P10 := by
  unfold RSource.targets
  rw [dite_eq_left hlive]
  exact all_eraseDups_successors_eq ⟨x, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩ hlive P P10 hP

/-- `RSource.targets` `any` in 10-bit form for a live board. -/
theorem targets_any_eq10 {x : Board} (hlive : Rules.liveBoard x = true)
    (P : Board → Bool) (P10 : Nat × Nat × Bool → Bool)
    (hP : ∀ p ∈ succs10 (Rules.own x).encode (Rules.opponent x).encode,
      P (decodeNext x.turn p) = P10 p) :
    (RSource.targets x).any P =
      (succs10 (Rules.own x).encode (Rules.opponent x).encode).any P10 := by
  unfold RSource.targets
  rw [dite_eq_left hlive]
  exact any_eraseDups_successors_eq ⟨x, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩ hlive P P10 hP

/-- Rewrite `rowAll p bl` to a 10-bit scan over `tripleMasks`. -/
theorem rowAll_eq10 (p : Board → Bool) (p10 : Nat → Nat → Player → Bool)
    (hp : ∀ x : Board, p x = p10 x.black.encode x.gray.encode x.turn) (bl : CellSet) :
    rowAll p bl =
      tripleMasks.all (fun gm => p10 bl.encode gm .first && p10 bl.encode gm .second) := by
  unfold rowAll
  rw [triples_eq_decode, List.all_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.all_cons, List.all_nil, Bool.and_true]
  constructor
  · intro hall gm hgm
    have h := hall gm hgm
    change (p ⟨bl, CellSet.decode gm, .first⟩ && p ⟨bl, CellSet.decode gm, .second⟩) = true at h
    rw [hp, hp, encode_decode gm (tripleMasks_lt hgm)] at h
    exact h
  · intro hall gm hgm
    change (p ⟨bl, CellSet.decode gm, .first⟩ && p ⟨bl, CellSet.decode gm, .second⟩) = true
    rw [hp, hp, encode_decode gm (tripleMasks_lt hgm)]
    exact hall gm hgm

/-- Rewrite `rowAll p (CellSet.ofList xs)` when `.second` turns are always `true`. -/
theorem rowAll_first_ofList_eq10 (p : Board → Bool) (p10 : Nat → Nat → Bool)
    (hp1 : ∀ bl gr : CellSet, p ⟨bl, gr, .first⟩ = p10 bl.encode gr.encode)
    (hp2 : ∀ bl gr : CellSet, p ⟨bl, gr, .second⟩ = true) (xs : List Cell10) :
    rowAll p (CellSet.ofList xs) = tripleMasks.all (fun gm => p10 (cellsMask xs) gm) := by
  have h := rowAll_eq10 p (fun bm gm tu => match tu with | .first => p10 bm gm | .second => true)
    (fun x => by rcases x with ⟨bl, gr, tu⟩; cases tu; exact hp1 bl gr; exact hp2 bl gr)
    (CellSet.ofList xs)
  rw [h, encode_ofList]
  simp only [Bool.and_true]

private def answers10 (k bm gm : Nat) : Bool :=
  imm10 bm gm ||
    (let rt := ruleTarget10 bm gm .first
     (rt.2.2 == .second) && hasTarget10 bm gm rt.1 rt.2.1 &&
       (centerSafe10 rt.1 rt.2.1 rt.2.2 || decide (level10 rt.1 rt.2.1 rt.2.2 < k)))

private theorem answers10_eq {y : Board} (hlive : Rules.liveBoard y = true) (ht : y.turn = .first) (k : Nat) :
    answers k y = answers10 k y.black.encode y.gray.encode := by
  unfold answers answers10
  have him : RMemory.immediate y = imm10 y.black.encode y.gray.encode := by
    rw [immediate_eq, ht]; rfl
  have hown : Rules.own y = y.black := by unfold Rules.own; simp [ht]
  have hopp : Rules.opponent y = y.gray := by unfold Rules.opponent; simp [ht]
  obtain ⟨hrb, hrg, hrt⟩ := ruleTarget10_eq y
  rw [him, targets_contains_eq10 hlive, centerSafe10_eq, level10_eq, hown, hopp]
  simp only [ht, Player.other, beq_self_eq_true, ↓reduceIte, hrb, hrg, hrt]

private def check10 (bm gm : Nat) (tu : Player) : Bool :=
  let lv := level10 bm gm tu
  !decide (lv < outside) ||
    (succs10 gm bm).all fun p => p.2.2 && answers10 (max lv 1) p.2.1 p.1

private theorem check10_eq (x : Board) :
    check x = check10 x.black.encode x.gray.encode x.turn := by
  unfold check check10 bound
  rw [level10_eq]
  by_cases hlt : level10 x.black.encode x.gray.encode x.turn < outside
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_or]
    have hgd : (live10 x.black.encode x.gray.encode && (x.turn == .second)) = true := by
      by_cases g : (live10 x.black.encode x.gray.encode && (x.turn == .second)) = true
      · exact g
      · have gf : (live10 x.black.encode x.gray.encode && (x.turn == .second)) = false := by simpa using g
        simp [level10, gf, outside] at hlt
    simp only [Bool.and_eq_true, beq_iff_eq] at hgd
    have hlive : Rules.liveBoard x = true := by rw [liveBoard_eq]; exact hgd.1
    have ht : x.turn = .second := hgd.2
    have hown : Rules.own x = x.gray := by unfold Rules.own; simp [ht]
    have hopp : Rules.opponent x = x.black := by unfold Rules.opponent; simp [ht]
    have hl10_gb : live10 x.gray.encode x.black.encode = true := by
      simp only [live10, Bool.and_eq_true, beq_iff_eq] at hgd ⊢
      exact ⟨⟨by rw [Nat.and_comm]; exact hgd.1.1.1, hgd.1.2⟩, hgd.1.1.2⟩
    rw [targets_all_eq10 hlive _ (fun p => p.2.2 && answers10 (max (level10 x.black.encode x.gray.encode x.turn) 1) p.2.1 p.1)]
    · rw [hown, hopp]
    · intro p hp
      rw [hown, hopp] at hp
      have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10_gb x.turn hp
      rw [hb.2.1]
      cases hp22 : p.2.2 with
      | false => rfl
      | true =>
        have htl : Rules.liveBoard (decodeNext x.turn p) = true := by rw [hb.2.1, hp22]
        have htt : (decodeNext x.turn p).turn = .first := by rw [hb.2.2.2.1, ht]; rfl
        have htb : (decodeNext x.turn p).black.encode = p.2.1 := by rw [hb.2.2.2.2.1, ht]; rfl
        have htg : (decodeNext x.turn p).gray.encode = p.1 := by rw [hb.2.2.2.2.2, ht]; rfl
        simp only [Bool.true_and, answers10_eq htl htt, htb, htg]
  · simp [hlt]

private def rowCheck10 (bm : Nat) : Bool :=
  tripleMasks.all fun gm => check10 bm gm .second

private theorem rowAll_check_ofList (xs : List Cell10) :
    rowAll check (CellSet.ofList xs) = rowCheck10 (cellsMask xs) := by
  rw [rowAll_eq10 check check10 check10_eq, encode_ofList]
  unfold rowCheck10
  apply List.all_congr rfl
  intro gm
  have h1 : check10 (cellsMask xs) gm .first = true := by simp [check10, level10, outside]
  rw [h1, Bool.true_and]

end Fast10Bridge

set_option maxRecDepth 100000 in
theorem c_abc : rowAll check (CellSet.ofList [a,b,c]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abd : rowAll check (CellSet.ofList [a,b,d]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abe : rowAll check (CellSet.ofList [a,b,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abf : rowAll check (CellSet.ofList [a,b,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abg : rowAll check (CellSet.ofList [a,b,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abh : rowAll check (CellSet.ofList [a,b,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abi : rowAll check (CellSet.ofList [a,b,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_abj : rowAll check (CellSet.ofList [a,b,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_acd : rowAll check (CellSet.ofList [a,c,d]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ace : rowAll check (CellSet.ofList [a,c,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_acf : rowAll check (CellSet.ofList [a,c,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_acg : rowAll check (CellSet.ofList [a,c,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ach : rowAll check (CellSet.ofList [a,c,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aci : rowAll check (CellSet.ofList [a,c,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_acj : rowAll check (CellSet.ofList [a,c,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ade : rowAll check (CellSet.ofList [a,d,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_adf : rowAll check (CellSet.ofList [a,d,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_adg : rowAll check (CellSet.ofList [a,d,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_adh : rowAll check (CellSet.ofList [a,d,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_adi : rowAll check (CellSet.ofList [a,d,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_adj : rowAll check (CellSet.ofList [a,d,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aef : rowAll check (CellSet.ofList [a,e,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aeg : rowAll check (CellSet.ofList [a,e,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aeh : rowAll check (CellSet.ofList [a,e,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aei : rowAll check (CellSet.ofList [a,e,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aej : rowAll check (CellSet.ofList [a,e,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_afg : rowAll check (CellSet.ofList [a,f,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_afh : rowAll check (CellSet.ofList [a,f,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_afi : rowAll check (CellSet.ofList [a,f,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_afj : rowAll check (CellSet.ofList [a,f,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_agh : rowAll check (CellSet.ofList [a,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_agi : rowAll check (CellSet.ofList [a,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_agj : rowAll check (CellSet.ofList [a,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ahi : rowAll check (CellSet.ofList [a,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ahj : rowAll check (CellSet.ofList [a,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_aij : rowAll check (CellSet.ofList [a,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bcd : rowAll check (CellSet.ofList [b,c,d]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bce : rowAll check (CellSet.ofList [b,c,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bcf : rowAll check (CellSet.ofList [b,c,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bcg : rowAll check (CellSet.ofList [b,c,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bch : rowAll check (CellSet.ofList [b,c,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bci : rowAll check (CellSet.ofList [b,c,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bcj : rowAll check (CellSet.ofList [b,c,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bde : rowAll check (CellSet.ofList [b,d,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bdf : rowAll check (CellSet.ofList [b,d,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bdg : rowAll check (CellSet.ofList [b,d,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bdh : rowAll check (CellSet.ofList [b,d,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bdi : rowAll check (CellSet.ofList [b,d,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bdj : rowAll check (CellSet.ofList [b,d,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bef : rowAll check (CellSet.ofList [b,e,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_beg : rowAll check (CellSet.ofList [b,e,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_beh : rowAll check (CellSet.ofList [b,e,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bei : rowAll check (CellSet.ofList [b,e,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bej : rowAll check (CellSet.ofList [b,e,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bfg : rowAll check (CellSet.ofList [b,f,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bfh : rowAll check (CellSet.ofList [b,f,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bfi : rowAll check (CellSet.ofList [b,f,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bfj : rowAll check (CellSet.ofList [b,f,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bgh : rowAll check (CellSet.ofList [b,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bgi : rowAll check (CellSet.ofList [b,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bgj : rowAll check (CellSet.ofList [b,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bhi : rowAll check (CellSet.ofList [b,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bhj : rowAll check (CellSet.ofList [b,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_bij : rowAll check (CellSet.ofList [b,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cde : rowAll check (CellSet.ofList [c,d,e]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cdf : rowAll check (CellSet.ofList [c,d,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cdg : rowAll check (CellSet.ofList [c,d,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cdh : rowAll check (CellSet.ofList [c,d,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cdi : rowAll check (CellSet.ofList [c,d,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cdj : rowAll check (CellSet.ofList [c,d,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cef : rowAll check (CellSet.ofList [c,e,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ceg : rowAll check (CellSet.ofList [c,e,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ceh : rowAll check (CellSet.ofList [c,e,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cei : rowAll check (CellSet.ofList [c,e,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cej : rowAll check (CellSet.ofList [c,e,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cfg : rowAll check (CellSet.ofList [c,f,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cfh : rowAll check (CellSet.ofList [c,f,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cfi : rowAll check (CellSet.ofList [c,f,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cfj : rowAll check (CellSet.ofList [c,f,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cgh : rowAll check (CellSet.ofList [c,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cgi : rowAll check (CellSet.ofList [c,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cgj : rowAll check (CellSet.ofList [c,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_chi : rowAll check (CellSet.ofList [c,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_chj : rowAll check (CellSet.ofList [c,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_cij : rowAll check (CellSet.ofList [c,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_def : rowAll check (CellSet.ofList [d,e,f]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_deg : rowAll check (CellSet.ofList [d,e,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_deh : rowAll check (CellSet.ofList [d,e,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dei : rowAll check (CellSet.ofList [d,e,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dej : rowAll check (CellSet.ofList [d,e,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dfg : rowAll check (CellSet.ofList [d,f,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dfh : rowAll check (CellSet.ofList [d,f,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dfi : rowAll check (CellSet.ofList [d,f,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dfj : rowAll check (CellSet.ofList [d,f,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dgh : rowAll check (CellSet.ofList [d,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dgi : rowAll check (CellSet.ofList [d,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dgj : rowAll check (CellSet.ofList [d,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dhi : rowAll check (CellSet.ofList [d,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dhj : rowAll check (CellSet.ofList [d,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_dij : rowAll check (CellSet.ofList [d,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_efg : rowAll check (CellSet.ofList [e,f,g]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_efh : rowAll check (CellSet.ofList [e,f,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_efi : rowAll check (CellSet.ofList [e,f,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_efj : rowAll check (CellSet.ofList [e,f,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_egh : rowAll check (CellSet.ofList [e,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_egi : rowAll check (CellSet.ofList [e,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_egj : rowAll check (CellSet.ofList [e,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ehi : rowAll check (CellSet.ofList [e,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ehj : rowAll check (CellSet.ofList [e,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_eij : rowAll check (CellSet.ofList [e,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fgh : rowAll check (CellSet.ofList [f,g,h]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fgi : rowAll check (CellSet.ofList [f,g,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fgj : rowAll check (CellSet.ofList [f,g,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fhi : rowAll check (CellSet.ofList [f,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fhj : rowAll check (CellSet.ofList [f,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_fij : rowAll check (CellSet.ofList [f,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ghi : rowAll check (CellSet.ofList [g,h,i]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_ghj : rowAll check (CellSet.ofList [g,h,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_gij : rowAll check (CellSet.ofList [g,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem c_hij : rowAll check (CellSet.ofList [h,i,j]) = true := by rw [rowAll_check_ofList]; decide +kernel

set_option maxRecDepth 100000 in
/-- `check` holds on every live board. -/
theorem check_all : everyBoard check = true := by
  show XFoundation.triples.all (rowAll check) = true
  rw [XFoundation.triples, tripleWords_eq]
  simp only [blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    c_abc, c_abd, c_abe, c_abf, c_abg, c_abh, c_abi, c_abj, c_acd, c_ace, c_acf, c_acg, c_ach, c_aci, c_acj, c_ade, c_adf, c_adg, c_adh, c_adi, c_adj, c_aef, c_aeg, c_aeh, c_aei, c_aej, c_afg, c_afh, c_afi, c_afj, c_agh, c_agi, c_agj, c_ahi, c_ahj, c_aij, c_bcd, c_bce, c_bcf, c_bcg, c_bch, c_bci, c_bcj, c_bde, c_bdf, c_bdg, c_bdh, c_bdi, c_bdj, c_bef, c_beg, c_beh, c_bei, c_bej, c_bfg, c_bfh, c_bfi, c_bfj, c_bgh, c_bgi, c_bgj, c_bhi, c_bhj, c_bij, c_cde, c_cdf, c_cdg, c_cdh, c_cdi, c_cdj, c_cef, c_ceg, c_ceh, c_cei, c_cej, c_cfg, c_cfh, c_cfi, c_cfj, c_cgh, c_cgi, c_cgj, c_chi, c_chj, c_cij, c_def, c_deg, c_deh, c_dei, c_dej, c_dfg, c_dfh, c_dfi, c_dfj, c_dgh, c_dgi, c_dgj, c_dhi, c_dhj, c_dij, c_efg, c_efh, c_efi, c_efj, c_egh, c_egi, c_egj, c_ehi, c_ehj, c_eij, c_fgh, c_fgi, c_fgj, c_fhi, c_fhj, c_fij, c_ghi, c_ghj, c_gij, c_hij, Bool.true_and]

/-! ## What the check gives -/

theorem level_guard {x : Board} (h : level x < outside) :
    Rules.liveBoard x = true ∧ x.turn = .second := by
  by_cases g : (Rules.liveBoard x && x.turn == .second) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at g
    exact g
  · have g' : (Rules.liveBoard x && x.turn == .second) = false := by simpa using g
    simp [level, g', outside] at h

theorem guard_of_base {x : Board} (h : base x = true) :
    (Rules.liveBoard x && x.turn == .second) = true := by
  unfold base braceBase permitted cycle at h
  cases hl : Rules.liveBoard x <;> cases ht : (x.turn == .second) <;> simp_all

/-- The base is level 0. -/
theorem level_base {x : Board} (h : base x = true) : level x = 0 := by
  simp [level, guard_of_base h, h]

theorem check_at {x : Board} (h : level x < outside) :
    ∀ y ∈ RSource.targets x, Rules.liveBoard y = true ∧ answers (bound x) y = true := by
  have c := everyBoard_at check_all x (level_guard h).1
  simpa only [check, h, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true,
    Bool.and_eq_true] using c

/-- Black to move at `y`, no immediate ejection, the rule's move is legal and lands on a W1
arrival or below `k`. -/
def ready (k : Nat) (y : Board) : Bool :=
  Rules.liveBoard y && y.turn == .first && !RMemory.immediate y &&
    (RSource.targets y).contains (ruleTarget y) &&
      (centerSafe (ruleTarget y) || decide (level (ruleTarget y) < k))

theorem ready_live {k : Nat} {y : Board} (h : ready k y = true) : Rules.liveBoard y = true := by
  simp only [ready, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem ready_turn {k : Nat} {y : Board} (h : ready k y = true) : y.turn = .first := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem ready_target {k : Nat} {y : Board} (h : ready k y = true) :
    centerSafe (ruleTarget y) = true ∨ level (ruleTarget y) < k := by
  simp only [ready, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem ready_mono {k k' : Nat} {y : Board} (h : ready k y = true) (le : k ≤ k') :
    ready k' y = true := by
  simp only [ready, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.elim Or.inl fun l => Or.inr (Nat.lt_of_lt_of_le l le)⟩

abbrev Pos := Rules.Position

/-- W0: Black to move ejects at once. -/
def W0 (s : Pos) : Prop :=
  Rules.liveBoard s.val = true ∧ s.val.turn = .first ∧ RMemory.immediate s.val = true

/-- A W1 arrival. -/
def W1 (s : Pos) : Prop := centerSafe s.val = true

/-- A Gray move from a base or gate board: Black ejects at once, or the rule answers below the
bound. This is the kernel's check, read at one move. -/
theorem gray_step {s y : Pos} (h : level s.val < outside) (legal : Rules.game.Move s y) :
    W0 y ∨ ready (bound s.val) y.val = true := by
  obtain ⟨live, turn⟩ := level_guard h
  have mem : y.val ∈ RSource.targets s.val :=
    (RSource.mem_targets_iff live y.val).mpr ⟨y, legal, rfl⟩
  obtain ⟨ylive, ans⟩ := check_at h y.val mem
  have yturn : y.val.turn = .first := by
    have t := Rules.move_turn legal
    change y.val.turn = s.val.turn.other at t
    rw [t, turn]
    rfl
  by_cases imm : RMemory.immediate y.val = true
  · exact Or.inl ⟨ylive, yturn, imm⟩
  · right
    have imm' : RMemory.immediate y.val = false := by simpa using imm
    simp only [answers, imm', Bool.false_or] at ans
    simp only [ready, ylive, yturn, imm', Bool.not_false, beq_self_eq_true, Bool.true_and]
    exact ans

/-- The rule's move is one of the actual moves. -/
theorem rule_move {k : Nat} {s : Pos} (h : ready k s.val = true) :
    ∃ q : Pos, Rules.game.Move s q ∧ q.val = ruleTarget s.val := by
  have mem : ruleTarget s.val ∈ RSource.targets s.val := by
    simp only [ready, Bool.and_eq_true] at h
    simpa using h.1.2
  exact (RSource.mem_targets_iff (ready_live h) _).mp mem

/-- Black's move: the board the rule names, as a position. -/
def chosen {k : Nat} (s : Pos) (h : ready k s.val = true) : Pos :=
  ⟨ruleTarget s.val, by
    obtain ⟨q, _, eq⟩ := rule_move h
    exact eq ▸ q.property⟩

theorem chosen_legal {k : Nat} {s : Pos} (h : ready k s.val = true) :
    Rules.game.Move s (chosen s h) := by
  obtain ⟨q, legal, eq⟩ := rule_move h
  have same : q = chosen s h := Subtype.ext eq
  exact same ▸ legal

/-! ## Exits -/

theorem w0_nonloss {s : Pos} (h : W0 s) : Nonloss Rules.game .first s := by
  obtain ⟨live, turn, imm⟩ := h
  have fw := ImmediateWin.immediate_finiteWin s (Rules.live_board_no_winner _ live) imm
  rw [turn] at fw
  obtain ⟨σ, win⟩ := fw
  exact ⟨σ, win.1⟩

theorem w1_nonloss {s : Pos} (h : W1 s) : Nonloss Rules.game .first s := by
  unfold W1 centerSafe at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨live, turn⟩, centers⟩, quiet⟩ := h
  obtain ⟨⟨σ, win⟩, _⟩ := CenterWin.black_owner_waiting s (Rules.live_board_no_winner _ live)
    turn centers quiet
  exact ⟨σ, win.1⟩

def Exit (s : Pos) : Prop := W0 s ∨ W1 s

theorem exit_nonloss {s : Pos} (h : Exit s) : Nonloss Rules.game .first s :=
  h.elim w0_nonloss w1_nonloss

/-! ## Theorem B: the base -/

/-- Gray turns of the base, and Black turns the rule answers within the base. -/
def BaseH (s : Pos) : Prop := level s.val = 0 ∨ ready 1 s.val = true

theorem zero_lt {x : Board} (h : level x = 0) : level x < outside := by
  rw [h]
  decide

theorem baseH_ready {s : Pos} (h : BaseH s) (turn : s.val.turn = .first) :
    ready 1 s.val = true := by
  rcases h with h | h
  · have gray := (level_guard (zero_lt h)).2
    rw [turn] at gray
    cases gray
  · exact h

theorem base_target {s : Pos} (h : ready 1 s.val = true) :
    BaseH (chosen s h) ∨ Exit (chosen s h) := by
  rcases ready_target h with cs | lt
  · exact Or.inr (Or.inr cs)
  · exact Or.inl (Or.inl (Nat.lt_one_iff.mp lt))

noncomputable def baseRegion : RegionData Rules.game .first BaseH Exit where
  live s h := by
    rcases h with h | h
    · exact Rules.live_board_no_winner _ (level_guard (zero_lt h)).1
    · exact Rules.live_board_no_winner _ (ready_live h)
  own s h turn := ⟨chosen s (baseH_ready h turn), chosen_legal _, base_target _⟩
  opponent s y h turn legal := by
    rcases h with h | h
    · have one : bound s.val = 1 := by simp [bound, h]
      rcases gray_step (zero_lt h) legal with w0 | r
      · exact Or.inr (Or.inl w0)
      · exact Or.inl (Or.inr (one ▸ r))
    · exact absurd (ready_turn h) turn
  selection s h turn := ⟨chosen s (baseH_ready h turn), chosen_legal _, base_target _⟩

/-- In the base, Black plays the rule's move. -/
theorem base_plays_rule {s : Pos} (h : ready 1 s.val = true) :
    (baseRegion.move s).val = ruleTarget s.val := by
  have hs : BaseH s := Or.inr h
  have hp : Rules.game.turn s = .first := ready_turn h
  simp only [RegionData.move, dite_eq_left hs, dite_eq_left hp]
  rfl

theorem base_nonloss {s : Pos} (h : level s.val = 0) : Nonloss Rules.game .first s :=
  nl_nonloss baseRegion (fun e => exit_nonloss e.property) (Or.inl h)

/-- **Theorem B.** On every Gray turn of the base Black does not lose. -/
theorem theorem_B (s : Pos) (h : base s.val = true) : Nonloss Rules.game .first s :=
  base_nonloss (level_base h)

/-! ## Theorem G: the gates -/

/-- Gray turns of the gates, and Black turns the rule answers. -/
def GateH (s : Pos) : Prop :=
  (1 ≤ level s.val ∧ level s.val < outside) ∨ ready outside s.val = true

/-- The base, or a win. -/
def Arrive (s : Pos) : Prop := level s.val = 0 ∨ Exit s

theorem arrive_nonloss {s : Pos} (h : Arrive s) : Nonloss Rules.game .first s :=
  h.elim base_nonloss exit_nonloss

theorem gateH_ready {s : Pos} (h : GateH s) (turn : s.val.turn = .first) :
    ready outside s.val = true := by
  rcases h with ⟨_, lt⟩ | h
  · have gray := (level_guard lt).2
    rw [turn] at gray
    cases gray
  · exact h

theorem gate_target {s : Pos} (h : ready outside s.val = true) :
    GateH (chosen s h) ∨ Arrive (chosen s h) := by
  rcases ready_target h with cs | lt
  · exact Or.inr (Or.inr (Or.inr cs))
  · by_cases z : level (ruleTarget s.val) = 0
    · exact Or.inr (Or.inl z)
    · exact Or.inl (Or.inl ⟨Nat.one_le_iff_ne_zero.mpr z, lt⟩)

noncomputable def gateRegion : RegionData Rules.game .first GateH Arrive where
  live s h := by
    rcases h with ⟨_, lt⟩ | h
    · exact Rules.live_board_no_winner _ (level_guard lt).1
    · exact Rules.live_board_no_winner _ (ready_live h)
  own s h turn := ⟨chosen s (gateH_ready h turn), chosen_legal _, gate_target _⟩
  opponent s y h turn legal := by
    rcases h with ⟨_, lt⟩ | h
    · have le : bound s.val ≤ outside := Nat.max_le.mpr ⟨Nat.le_of_lt lt, by decide⟩
      rcases gray_step lt legal with w0 | r
      · exact Or.inr (Or.inr (Or.inl w0))
      · exact Or.inl (Or.inr (ready_mono r le))
    · exact absurd (ready_turn h) turn
  selection s h turn := ⟨chosen s (gateH_ready h turn), chosen_legal _, gate_target _⟩

/-- In the gates, Black plays the rule's move. -/
theorem gate_plays_rule {s : Pos} (h : ready outside s.val = true) :
    (gateRegion.move s).val = ruleTarget s.val := by
  have hs : GateH s := Or.inr h
  have hp : Rules.game.turn s = .first := ready_turn h
  simp only [RegionData.move, dite_eq_left hs, dite_eq_left hp]
  rfl

/-- Twice the level on Gray's turn; on Black's turn one more than twice the level of the
rule's target (1 for a W1 arrival). -/
def rank (s : Pos) : Nat :=
  if s.val.turn = .second then 2 * level s.val
  else if centerSafe (ruleTarget s.val) = true then 1 else 2 * level (ruleTarget s.val) + 1

theorem rank_gray {s : Pos} (turn : s.val.turn = .second) : rank s = 2 * level s.val := by
  simp [rank, turn]

theorem rank_black {s : Pos} (turn : s.val.turn = .first) :
    rank s = if centerSafe (ruleTarget s.val) = true then 1
      else 2 * level (ruleTarget s.val) + 1 := by
  simp [rank, turn]

/-- Every ply inside the gates lowers the rank (Theorem G, one step). -/
theorem gate_ranked : RankData gateRegion rank where
  positive s h := by
    rcases h with ⟨one, lt⟩ | h
    · rw [rank_gray (level_guard lt).2]
      omega
    · rw [rank_black (ready_turn h)]
      split <;> omega
  decrease s t h legal follows notArrive := by
    rcases h with ⟨one, lt⟩ | h
    · rw [rank_gray (level_guard lt).2]
      rcases gray_step lt legal with w0 | r
      · exact absurd (Or.inr (Or.inl w0)) notArrive
      · have below := ready_target r
        have b : bound s.val = level s.val := Nat.max_eq_left one
        rw [b] at below
        rw [rank_black (ready_turn r)]
        split
        · omega
        · rename_i ncs
          rcases below with cs | l
          · exact absurd cs ncs
          · omega
    · have sturn := ready_turn h
      have eq := follows sturn
      have tv : t.val = ruleTarget s.val := by rw [← eq]; exact gate_plays_rule h
      have tturn : t.val.turn = .second := by
        have m := Rules.move_turn legal
        change t.val.turn = s.val.turn.other at m
        rw [m, sturn]
        rfl
      have notSafe : centerSafe (ruleTarget s.val) = false := by
        rw [← tv]
        cases c : centerSafe t.val
        · rfl
        · exact absurd (Or.inr (Or.inr c)) notArrive
      rw [rank_gray tturn, rank_black sturn, notSafe, tv]
      simp

noncomputable def arrival (b : {s : Pos // Arrive s}) : Strategy Rules.game .first :=
  Classical.choose (arrive_nonloss b.property)

/-- **Theorem G.** From a gate of height `h` Black's strategy (the rule's moves, then the base's
or a win's strategy) never loses, and every compatible play of `2 h` plies or more has already
handed over to the base or to a win: Black reaches them with at most `h` moves. -/
theorem theorem_G (s : Pos) (one : 1 ≤ level s.val) (lt : level s.val < outside) :
    SafeFrom (handoffStrategy gateRegion arrival s) s ∧
      ∀ {n : Nat} {memory : HandoffMemory Arrive arrival} {x : Pos},
        Reach (handoffStrategy gateRegion arrival s) s n memory x → 2 * level s.val ≤ n →
          ∃ b m, memory = HandoffMemory.base b m := by
  have initial : GateH s := Or.inl ⟨one, lt⟩
  refine ⟨handoff_safe gateRegion arrival
    (fun b => Classical.choose_spec (arrive_nonloss b.property)) initial, ?_⟩
  intro n memory x reach elapsed
  rw [← rank_gray (level_guard lt).2] at elapsed
  exact fr_handoff_by_rank gateRegion gate_ranked arrival initial reach elapsed

theorem gate_nonloss (s : Pos) (one : 1 ≤ level s.val) (lt : level s.val < outside) :
    Nonloss Rules.game .first s :=
  ⟨_, (theorem_G s one lt).1⟩

/-- The heights of the seven gates. -/
theorem gate_heights : gates.map Gate.height = [1, 1, 1, 2, 2, 3, 3] := rfl

end Abalone.RBaseGates
