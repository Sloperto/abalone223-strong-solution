import Abalone.EBDefense

/-!
# S: the defence, the deep losses and the move before them (2026-11-28)

The Lean side of sections 1–5 of `proofs_v2/S_STRONG_SOLUTION.ko.md`. Black is the side to move;
on S Black and Gray hold one centre each. Each item of the chapter is one definition here, and
the kernel looks at **one move per board**: the move the chapter's rule or table names. The other
side's moves are all the actual moves (`RSource.targets`).

| chapter | Lean |
|---|---|
| 0, colour swap | `toBlack`, `toBlack_swap`, `swap_win` |
| 1.1, the five classes | `Kind`, `kindOf` (of the side to move: read it at `toBlack`), `isS` |
| 2.1, braced Black: BR3 | `RBaseGates.braceRule` in the first d-frame (`RBaseGates.sevenShapes`) |
| 2.2, unbraced Black: SP with one line changed | `nineShapes`, `spRule` (bej against cfg: e→a) |
| 2.5, Theorem S-DIRECT | `sMove`, `sTarget`, `sGood`, `sCheck`, `s_direct`; `s_nonloss`, `s_lost` |
| 3, Lemma SQ3 | `sq3`, `sq3_check` |
| 4, H_L and H_W | `hlRows`, `hlBoards`, Gray's table `sdRows` / `sdGray` (SD1–SD6), `hl_check`, `hl_lost`; `hwBoards`, `hwMoves`, `hw_check`, `hw_won` |
| 5, Theorem DN-S | `dnsRows` (DS1–DS10, in the chapter's order), `dnsPairs`, `dnsCheck`, `dns_rows_check`, `dn_s` |

`sAll x` is `sCheck` and `dnsCheck` at one board. The kernel computes it on every live board, one
block per Black triple (`k_abc` … `k_hij`); off the Black turns of S both parts are `true` at once.
The checks take the tables as arguments and are sound for every table, so a wrong, missing or
illegal move can only make a check fail. No move is searched.

Not used: R's starts and R's non-loss, the strong solution, the level and distance tables, the old
structural proofs. The SP rule is written again here (with the one changed line); the checker
compares it with `RStartCentral.spRule` line by line.
-/

namespace Abalone.SDefense
open AbstractGame Abalone Cell10 Abalone.EBDefense
open Abalone.RBaseGates (isWord go Step frameOf sevenShapes braceRule)

abbrev Pos := Rules.Position

/-! ## 0. Colour swap -/

/-- The board with the side to move as Black. -/
def toBlack (x : Board) : Board :=
  match x.turn with
  | .first => x
  | .second => x.swapColors

theorem toBlack_turn (x : Board) : (toBlack x).turn = .first := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu <;> rfl

theorem toBlack_swap (x : Board) : toBlack x.swapColors = toBlack x := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu <;> rfl

theorem toBlack_first {x : Board} (h : x.turn = .first) : toBlack x = x := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu
  · rfl
  · cases h

theorem toBlack_second {x : Board} (h : x.turn = .second) : toBlack x = x.swapColors := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu
  · cases h
  · rfl

theorem toBlack_live (x : Board) : Rules.liveBoard (toBlack x) = Rules.liveBoard x := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu
  · rfl
  · exact ColorSwap.live_swap _

/-- A win of `p` at the colour swap is a win of the other player here, within the same bound. -/
theorem swap_win {p : Player} {s : Pos} {k : Nat}
    (w : ∃ σ : Strategy Rules.game p, WinWithin σ (ColorSwap.swap s) k) :
    ∃ σ : Strategy Rules.game p.other, WinWithin σ s k := by
  obtain ⟨σ, w⟩ := w
  have moved := (RColorNonloss.colors.winWithin_transfer_iff σ (ColorSwap.swap s) k).mpr w
  rw [CenterWin.swap_back] at moved
  exact ⟨_, moved⟩

/-! ## 1. The five classes -/

inductive Kind
  | A | B | S | N | E
  deriving DecidableEq

/-- The class of a board read with Black to move: A (a side holds both centres), B (Black alone
holds one), S (one each), N (Gray alone holds one), E (both empty). -/
def kindOf (u : Board) : Kind :=
  if RMemory.bothCenters u.black || RMemory.bothCenters u.gray then .A
  else if RMemory.oneCenter u.black then (if RMemory.oneCenter u.gray then .S else .B)
  else if RMemory.oneCenter u.gray then .N else .E

/-- A Black turn of S. -/
def isS (x : Board) : Bool := Rules.liveBoard x && x.turn == .first && kindOf x == .S

theorem isS_parts {x : Board} (h : isS x = true) : Rules.liveBoard x = true ∧ x.turn = .first := by
  simp only [isS, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-! ## 2. S-DIRECT -/

/-- 1.4 of the SP chapter: the nine shapes of the e-frame. -/
def nineShapes : List (List Cell10) :=
  [[a,b,e], [a,c,e], [a,e,h], [a,e,i], [a,e,j], [b,c,e], [b,e,i], [b,e,j], [c,e,j]]

/-- 3.2 of the SP chapter, SP (Gray holds f), with one line changed: bej against Gray cfg plays
e→a (to K0). -/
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
  else if isWord bl [b,e,j] then some (if isWord gr [c,f,g] then go [e] [a] else go [b,e] [e,h])
  else if isWord bl [c,e,j] then some (if G b then go [j] [i] else go [c] [b])
  else none

/-- 2.5: BR3 in the first d-frame for a braced Black, else SP in the first e-frame. -/
def sMove (x : Board) : Option Board :=
  match frameOf sevenShapes x.black with
  | some fr => playIn fr braceRule x
  | none =>
    match frameOf nineShapes x.black with
    | some fr => playIn fr spRule x
    | none => none

def sTarget (x : Board) : Board := (sMove x).getD x

/-- The rule applies, its move is an actual move, and it lands on a closing. -/
def sGood (x : Board) : Bool :=
  (sMove x).isSome && (RSource.targets x).contains (sTarget x) && closes (sTarget x)

/-! ## 4. H_L and H_W -/

/-- H_L: `aeh/cfj`, `ace/fgj`, `afh/deg`, Black to move. -/
def hlRows : List (List Cell10 × List Cell10) :=
  [([a,e,h], [c,f,j]), ([a,c,e], [f,g,j]), ([a,f,h], [d,e,g])]

def hlBoards : List Board := boardsIn Frame4.all hlRows .first

/-- Gray's table SD1–SD6: after Black's remaining move, Gray's answer into Q. -/
def sdRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([a,d,e], [c,f,j], [b,c,f]),   -- SD1 aeh/cfj h→d, then fj→bf
   ([a,d,h], [c,f,j], [c,e,j]),   -- SD2 aeh/cfj e→d, then f→e
   ([d,e,h], [c,f,j], [f,i,j]),   -- SD3 aeh/cfj a→d, then cf→fi
   ([c,d,e], [f,g,j], [b,f,g]),   -- SD4 ace/fgj a→d, then fj→bf
   ([a,f,i], [d,e,g], [d,e,j]),   -- SD5 afh/deg h→i, then g→j
   ([b,f,h], [d,e,g], [c,d,e])]   -- SD6 afh/deg a→b, then g→c

def sdGray : List (Board × Board) := grayIn Frame4.all sdRows

/-- H_W: `aei/cfj`, Black to move, and Black's move i→h. -/
def hwBoards : List Board := boardsIn Frame4.all [([a,e,i], [c,f,j])] .first

def hwMoves : List (Board × Board) := blackIn Frame4.all [([a,e,i], [c,f,j], [a,e,h])]

/-- 3: SQ3, Gray to move. -/
def sq3 : Board := board [d,e,j] [a,f,i] .second

/-- 2.5, Theorem S-DIRECT at one board. -/
def sCheck (x : Board) : Bool :=
  !isS x || RMemory.immediate x || quiet x || hlBoards.contains x || sGood x

/-! ## 5. DN-S -/

/-- DS1–DS10 in the chapter's order: Gray to move at (Black, Gray), Gray's cells after; the
arrival, Black to move, is one of `hlRows`. -/
def dnsRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([a,e,h], [b,f,j], [c,f,j]),   -- DS1 b→c
   ([a,e,h], [f,g,j], [c,f,j]),   -- DS2 g→c
   ([a,e,h], [c,f,i], [c,f,j]),   -- DS3 i→j
   ([a,e,h], [c,f,g], [c,f,j]),   -- DS4 g→j
   ([a,e,h], [f,i,j], [c,f,j]),   -- DS5 fi→cf
   ([a,e,h], [b,c,f], [c,f,j]),   -- DS6 bf→fj
   ([a,c,e], [f,g,i], [f,g,j]),   -- DS7 i→j
   ([a,c,e], [b,f,g], [f,g,j]),   -- DS8 bf→fj
   ([a,f,h], [c,d,e], [d,e,g]),   -- DS9 c→g
   ([a,f,h], [d,e,j], [d,e,g])]   -- DS10 j→g

/-- The rows in four frames, colour swapped to Black's turn: (Black to move at S, the arrival). -/
def dnsPairs : List (Board × Board) :=
  (grayIn Frame4.all dnsRows).map fun m => (m.1.swapColors, m.2.swapColors)

/-- Theorem DN-S at one board: a Black turn of S with a move into H_L (colour swapped) has W0, W1,
or is H_W; and each such pair is one of the rows in four frames. -/
def dnsCheck (x : Board) : Bool :=
  !isS x ||
    ((RMemory.immediate x || entry .first x || hwBoards.contains x ||
        (RSource.targets x).all fun t => !hlBoards.contains t.swapColors) &&
      (RSource.targets x).all fun t => !hlBoards.contains t.swapColors || dnsPairs.contains (x, t))

/-! ## The kernel check, one block per Black triple -/

def sAll (x : Board) : Bool := sCheck x && dnsCheck x


/-! ## Fast 10-bit bridge (`Abalone.XFoundation.Fast10`) -/

section Fast10Bridge
open Abalone.XFoundation.Fast10

/-- Fast 10-bit `kindOf`. -/
def kindOf10 (bm gm : Nat) : Kind :=
  if bothCenters10 bm || bothCenters10 gm then .A
  else if oneCenter10 bm then (if oneCenter10 gm then .S else .B)
  else if oneCenter10 gm then .N else .E

theorem kindOf10_eq (u : Board) : kindOf u = kindOf10 u.black.encode u.gray.encode := by
  unfold kindOf kindOf10
  rw [bothCenters_eq, bothCenters_eq, oneCenter_eq, oneCenter_eq]

/-- Fast 10-bit `isS`. -/
def isS10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .first && kindOf10 bm gm == .S

theorem isS10_eq (x : Board) : isS x = isS10 x.black.encode x.gray.encode x.turn := by
  unfold isS isS10; rw [liveBoard_eq, kindOf10_eq]

private def nineShapeMasks : List Nat := [19, 21, 145, 273, 529, 22, 274, 530, 532]
private theorem nineShapeMasks_eq : nineShapes.map cellsMask = nineShapeMasks := by decide

private def sp10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let G (bit : Nat) := gm &&& bit != 0
  if bm == 19 then some (2, 4, 0, 0)
  else if bm == 21 then some <|
    if !G 64 then (4, 64, 0, 0) else if !G 8 then (1, 8, 0, 0) else (4, 2, 0, 0)
  else if bm == 145 then some <|
    if !G 8 then (1, 8, 0, 0) else if G 512 then (17, 272, 0, 0) else (144, 18, 0, 0)
  else if bm == 273 then some <|
    if !G 4 && !G 8 then (1, 8, 0, 0) else if !G 128 then (256, 128, 0, 0) else (256, 512, 0, 0)
  else if bm == 529 then some <|
    if !G 64 then (512, 64, 0, 0) else if G 4 then (16, 2, 0, 0) else (17, 272, 0, 0)
  else if bm == 22 then some (if G 256 then (4, 64, 0, 0) else (2, 1, 0, 0))
  else if bm == 274 then some (if G 512 then (18, 144, 0, 0) else (272, 17, 0, 0))
  else if bm == 530 then some (if gm == 100 then (16, 1, 0, 0) else (18, 144, 0, 0))
  else if bm == 532 then some (if G 2 then (512, 256, 0, 0) else (4, 2, 0, 0))
  else none

private theorem sp10_eq (bl gr : CellSet) :
    (spRule bl gr).map RBaseGates.stepMasks = sp10 bl.encode gr.encode := by
  unfold spRule sp10
  have hcell : ∀ cell : Cell10, gr.has cell = (gr.encode &&& (1 <<< cell.index) != 0) :=
    fun cell => hasCell10_eq gr cell
  simp only [RBaseGates.isWord_eq10, hcell, RBaseGates.option_map_if, Option.map_some, Option.map_none, RBaseGates.stepMasks_if]
  rfl

private def sMove10 (bm gm : Nat) : Option (Nat × Nat) :=
  match RBaseGates.frameOf10 RBaseGates.sevenShapeMasks bm with
  | some fr => playIn10 fr RBaseGates.brRule10 bm gm
  | none =>
    match RBaseGates.frameOf10 nineShapeMasks bm with
    | some fr => playIn10 fr sp10 bm gm
    | none => none

private theorem sMove10_eq (x : Board) :
    (sMove x).map encBoard = (sMove10 x.black.encode x.gray.encode).map fun pr => (pr.1, pr.2, .second) := by
  unfold sMove sMove10
  rw [RBaseGates.frameOf10_eq, RBaseGates.sevenShapeMasks_eq]
  cases RBaseGates.frameOf10 RBaseGates.sevenShapeMasks x.black.encode with
  | some fr => exact playIn10_eq fr braceRule RBaseGates.brRule10 RBaseGates.brRule10_eq x
  | none =>
    rw [RBaseGates.frameOf10_eq, nineShapeMasks_eq]
    cases RBaseGates.frameOf10 nineShapeMasks x.black.encode with
    | some fr => exact playIn10_eq fr spRule sp10 sp10_eq x
    | none => rfl

private def sGood10 (bm gm : Nat) : Bool :=
  match sMove10 bm gm with
  | none => false
  | some pr => live10 bm gm && hasTarget10 bm gm pr.1 pr.2 && closes10 pr.1 pr.2 .second

private theorem sGood10_eq (bl gr : CellSet) :
    sGood ⟨bl, gr, .first⟩ = sGood10 bl.encode gr.encode := by
  unfold sGood sTarget sGood10
  have hm := sMove10_eq ⟨bl, gr, .first⟩
  cases h1 : sMove ⟨bl, gr, .first⟩ with
  | none => rw [h1] at hm; simp only [Option.map_none] at hm; cases h2 : sMove10 bl.encode gr.encode <;> simp [h2] at hm ⊢
  | some t =>
    rw [h1] at hm; simp only [Option.map_some] at hm
    cases h2 : sMove10 bl.encode gr.encode with
    | none => rw [h2] at hm; cases hm
    | some pr =>
      rw [h2] at hm; simp only [Option.map_some, Option.some.injEq, encBoard, Prod.mk.injEq] at hm
      obtain ⟨htb, htg, htt⟩ := hm
      cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
      | false =>
        have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
        simp [RSource.targets, hl, hl10]
      | true =>
        have hl10 : live10 bl.encode gr.encode = true := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
        simp only [Option.isSome_some, Option.getD_some, Bool.true_and, hl10]
        rw [RBaseGates.targets_contains_eq10 hl, closes10_eq, htb, htg, htt]
        simp [Rules.own, Rules.opponent, Player.other]

/-- Encoded `hlBoards`, `hwBoards`, `sdGray`, `hwMoves`, and `dnsPairs`. -/
def hlBoards10 : List (Nat × Nat × Player) := [(145, 548, .first), (548, 145, .first), (145, 548, .first), (548, 145, .first), (21, 608, .first), (37, 152, .first), (656, 100, .first), (672, 25, .first), (161, 88, .first), (532, 104, .first), (161, 88, .first), (532, 104, .first)]
theorem hlBoards10_eq : encBoards hlBoards = hlBoards10 := by decide

def hwBoards10 : List (Nat × Nat × Player) := [(273, 548, .first), (292, 145, .first), (146, 548, .first), (546, 145, .first)]
theorem hwBoards10_eq : encBoards hwBoards = hwBoards10 := by decide

def sdGray10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((25, 548, .second), (25, 38, .first)), ((100, 145, .second), (100, 19, .first)), ((152, 548, .second), (152, 800, .first)), ((608, 145, .second), (608, 400, .first)), ((137, 548, .second), (137, 532, .first)), ((580, 145, .second), (580, 161, .first)), ((137, 548, .second), (137, 532, .first)), ((580, 145, .second), (580, 161, .first)), ((152, 548, .second), (152, 800, .first)), ((608, 145, .second), (608, 400, .first)), ((25, 548, .second), (25, 38, .first)), ((100, 145, .second), (100, 19, .first)), ((28, 608, .second), (28, 98, .first)), ((97, 152, .second), (97, 26, .first)), ((536, 100, .second), (536, 352, .first)), ((224, 25, .second), (224, 280, .first)), ((289, 88, .second), (289, 536, .first)), ((276, 104, .second), (276, 224, .first)), ((162, 88, .second), (162, 28, .first)), ((530, 104, .second), (530, 97, .first)), ((162, 88, .second), (162, 28, .first)), ((530, 104, .second), (530, 97, .first)), ((289, 88, .second), (289, 536, .first)), ((276, 104, .second), (276, 224, .first))]
theorem sdGray10_eq : encMoves sdGray = sdGray10 := by decide

def hwMoves10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((273, 548, .first), (145, 548, .second)), ((292, 145, .first), (548, 145, .second)), ((146, 548, .first), (145, 548, .second)), ((546, 145, .first), (548, 145, .second))]
theorem hwMoves10_eq : encMoves hwMoves = hwMoves10 := by decide

private def dnsPairs10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((546, 145, .first), (548, 145, .second)), ((146, 548, .first), (145, 548, .second)), ((292, 145, .first), (548, 145, .second)), ((273, 548, .first), (145, 548, .second)), ((608, 145, .first), (548, 145, .second)), ((152, 548, .first), (145, 548, .second)), ((100, 145, .first), (548, 145, .second)), ((25, 548, .first), (145, 548, .second)), ((292, 145, .first), (548, 145, .second)), ((273, 548, .first), (145, 548, .second)), ((546, 145, .first), (548, 145, .second)), ((146, 548, .first), (145, 548, .second)), ((100, 145, .first), (548, 145, .second)), ((25, 548, .first), (145, 548, .second)), ((608, 145, .first), (548, 145, .second)), ((152, 548, .first), (145, 548, .second)), ((800, 145, .first), (548, 145, .second)), ((400, 548, .first), (145, 548, .second)), ((38, 145, .first), (548, 145, .second)), ((19, 548, .first), (145, 548, .second)), ((38, 145, .first), (548, 145, .second)), ((19, 548, .first), (145, 548, .second)), ((800, 145, .first), (548, 145, .second)), ((400, 548, .first), (145, 548, .second)), ((352, 21, .first), (608, 21, .second)), ((280, 37, .first), (152, 37, .second)), ((98, 656, .first), (100, 656, .second)), ((26, 672, .first), (25, 672, .second)), ((98, 21, .first), (608, 21, .second)), ((26, 37, .first), (152, 37, .second)), ((352, 656, .first), (100, 656, .second)), ((280, 672, .first), (25, 672, .second)), ((28, 161, .first), (88, 161, .second)), ((97, 532, .first), (104, 532, .second)), ((536, 161, .first), (88, 161, .second)), ((224, 532, .first), (104, 532, .second)), ((536, 161, .first), (88, 161, .second)), ((224, 532, .first), (104, 532, .second)), ((28, 161, .first), (88, 161, .second)), ((97, 532, .first), (104, 532, .second))]
private theorem dnsPairs10_eq : encMoves dnsPairs = dnsPairs10 := by decide

private theorem contains_encMoves (ms : List (Board × Board)) (a b : Board) :
    ms.contains (a, b) = (encMoves ms).contains (encBoard a, encBoard b) := by
  unfold encMoves
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨(a, b), h, rfl, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, ha, hb⟩
    rw [← encBoard_inj ha, ← encBoard_inj hb]; exact hxy

private def sCheck10 (bm gm : Nat) : Bool :=
  !isS10 bm gm .first || imm10 bm gm || quiet10 bm gm .first || hlBoards10.contains (bm, gm, .first) || sGood10 bm gm

private def dnsCheck10 (bm gm : Nat) : Bool :=
  !isS10 bm gm .first ||
    ((imm10 bm gm || entry10 .first bm gm .first || hwBoards10.contains (bm, gm, .first) ||
        (succs10 bm gm).all fun pr => !hlBoards10.contains (pr.2.1, pr.1, .first)) &&
      (succs10 bm gm).all fun pr => !hlBoards10.contains (pr.2.1, pr.1, .first) ||
        dnsPairs10.contains ((bm, gm, .first), (pr.1, pr.2.1, .second)))

private def sAll10 (bm gm : Nat) : Bool := sCheck10 bm gm && dnsCheck10 bm gm

private theorem sAll10_first_eq (bl gr : CellSet) :
    sAll ⟨bl, gr, .first⟩ = sAll10 bl.encode gr.encode := by
  unfold sAll sAll10
  have hs : sCheck ⟨bl, gr, .first⟩ = sCheck10 bl.encode gr.encode := by
    unfold sCheck sCheck10
    rw [isS10_eq, immediate_first_eq, quiet10_eq, contains_encBoards, hlBoards10_eq, sGood10_eq]; rfl
  have hd : dnsCheck ⟨bl, gr, .first⟩ = dnsCheck10 bl.encode gr.encode := by
    unfold dnsCheck dnsCheck10
    rw [isS10_eq]
    cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
    | false =>
      have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      simp [isS10, hl10]
    | true =>
      have hl10 : live10 bl.encode gr.encode = true := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      rw [immediate_first_eq, entry10_eq, contains_encBoards, hwBoards10_eq]
      have ha1 : (RSource.targets ⟨bl, gr, .first⟩).all (fun t => !hlBoards.contains t.swapColors) =
          (succs10 bl.encode gr.encode).all (fun pr => !hlBoards10.contains (pr.2.1, pr.1, .first)) := by
        apply RBaseGates.targets_all_eq10 hl
        intro pr hpr
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 .first hpr
        rw [contains_encBoards, hlBoards10_eq]
        simp only [encBoard, Board.swapColors, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, Player.other, beq_self_eq_true, ↓reduceIte]
      have ha2 : (RSource.targets ⟨bl, gr, .first⟩).all (fun t => !hlBoards.contains t.swapColors || dnsPairs.contains (⟨bl, gr, .first⟩, t)) =
          (succs10 bl.encode gr.encode).all (fun pr => !hlBoards10.contains (pr.2.1, pr.1, .first) ||
            dnsPairs10.contains ((bl.encode, gr.encode, .first), (pr.1, pr.2.1, .second))) := by
        apply RBaseGates.targets_all_eq10 hl
        intro pr hpr
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 .first hpr
        rw [contains_encBoards, hlBoards10_eq, contains_encMoves, dnsPairs10_eq]
        simp only [encBoard, Board.swapColors, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, Player.other, beq_self_eq_true, ↓reduceIte]
      rw [ha1, ha2]; rfl
  rw [hs, hd]

private theorem sAll_second_true (bl gr : CellSet) : sAll ⟨bl, gr, .second⟩ = true := by
  simp [sAll, sCheck, dnsCheck, isS]

private theorem rowAll_sAll_ofList (xs : List Cell10) :
    RBaseGates.rowAll sAll (CellSet.ofList xs) =
      tripleMasks.all (fun gm => sAll10 (cellsMask xs) gm) :=
  RBaseGates.rowAll_first_ofList_eq10 sAll sAll10 sAll10_first_eq sAll_second_true xs

private theorem hl_check_eq10 :
    hlBoards.all (fun x => Rules.liveBoard x && winWith .second sdGray 3 x) =
      hlBoards10.all (fun x => live10 x.1 x.2.1 && winWith10 .second sdGray10 3 x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winWith10 .second sdGray10 3 x.1 x.2.1 x.2.2), hlBoards10_eq]
  intro x; rw [liveBoard_eq, winWith10_eq, sdGray10_eq]; rfl

private theorem hw_check_eq10 :
    hwBoards.all (fun x => Rules.liveBoard x && x.turn == .first &&
      match replyIn hwMoves x with
      | none => false
      | some t => (RSource.targets x).contains t && hlBoards.contains t.swapColors) =
    hwBoards10.all (fun x => live10 x.1 x.2.1 && x.2.2 == .first &&
      match replyIn10 hwMoves10 x.1 x.2.1 x.2.2 with
      | none => false
      | some t => (t.2.2 == .second) && hasTarget10 x.1 x.2.1 t.1 t.2.1 &&
          hlBoards10.contains (t.2.1, t.1, t.2.2.other)) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && x.2.2 == .first &&
      match replyIn10 hwMoves10 x.1 x.2.1 x.2.2 with
      | none => false
      | some t => (t.2.2 == .second) && hasTarget10 x.1 x.2.1 t.1 t.2.1 &&
          hlBoards10.contains (t.2.1, t.1, t.2.2.other)), hwBoards10_eq]
  intro x
  dsimp only [encBoard]
  rw [liveBoard_eq]
  cases hl : live10 x.black.encode x.gray.encode with
  | false => simp
  | true =>
    cases ht : x.turn with
    | second =>
      have hsf : (Player.second == Player.first) = false := rfl
      simp only [hsf, Bool.and_false, Bool.false_and]
    | first =>
      have hlive : Rules.liveBoard x = true := by rw [liveBoard_eq]; exact hl
      have hr := replyIn10_eq hwMoves x
      rw [hwMoves10_eq, ht] at hr
      simp only [beq_self_eq_true, Bool.true_and]
      cases h1 : replyIn hwMoves x with
      | none => rw [h1] at hr; simp only [Option.map_none] at hr; rw [← hr]
      | some t =>
        rw [h1] at hr; simp only [Option.map_some] at hr; rw [← hr]
        dsimp only [encBoard]
        rw [RBaseGates.targets_contains_eq10 hlive, contains_encBoards, hlBoards10_eq]
        simp [Rules.own, Rules.opponent, Player.other, Board.swapColors, encBoard, ht]

private theorem sq3_check_eq10 :
    (Rules.liveBoard sq3 && quiet sq3) = (live10 536 289 && quiet10 536 289 .second) := by
  have hb : sq3.black.encode = 536 := by decide
  have hg : sq3.gray.encode = 289 := by decide
  have ht : sq3.turn = .second := rfl
  rw [liveBoard_eq, quiet10_eq, hb, hg, ht]

private theorem dns_rows_check_eq10 :
    dnsPairs.all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 && hlBoards.contains m.2.swapColors) =
    dnsPairs10.all (fun m => isS10 m.1.1 m.1.2.1 m.1.2.2 &&
      (m.2.2.2 == .second) && hasTarget10 m.1.1 m.1.2.1 m.2.1 m.2.2.1 &&
      hlBoards10.contains (m.2.2.1, m.2.1, m.2.2.2.other)) := by
  rw [← dnsPairs10_eq, encMoves, List.all_map]
  apply List.all_congr rfl
  intro m
  dsimp only [Function.comp_apply, encBoard]
  rw [isS10_eq, contains_encBoards hlBoards, hlBoards10_eq]
  cases hl : live10 m.1.black.encode m.1.gray.encode with
  | false => simp [isS10, hl]
  | true =>
    cases ht : m.1.turn with
    | second =>
      have hsf : (Player.second == Player.first) = false := rfl
      simp only [isS10, hsf, Bool.and_false, Bool.false_and]
    | first =>
      have hlive : Rules.liveBoard m.1 = true := by rw [liveBoard_eq]; exact hl
      rw [RBaseGates.targets_contains_eq10 hlive]
      simp [Rules.own, Rules.opponent, Player.other, Board.swapColors, encBoard, ht, Bool.and_assoc]

end Fast10Bridge

set_option maxRecDepth 100000 in
theorem k_abc : RBaseGates.rowAll sAll (CellSet.ofList [a,b,c]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abd : RBaseGates.rowAll sAll (CellSet.ofList [a,b,d]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abe : RBaseGates.rowAll sAll (CellSet.ofList [a,b,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abf : RBaseGates.rowAll sAll (CellSet.ofList [a,b,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abg : RBaseGates.rowAll sAll (CellSet.ofList [a,b,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abh : RBaseGates.rowAll sAll (CellSet.ofList [a,b,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abi : RBaseGates.rowAll sAll (CellSet.ofList [a,b,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abj : RBaseGates.rowAll sAll (CellSet.ofList [a,b,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acd : RBaseGates.rowAll sAll (CellSet.ofList [a,c,d]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ace : RBaseGates.rowAll sAll (CellSet.ofList [a,c,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acf : RBaseGates.rowAll sAll (CellSet.ofList [a,c,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acg : RBaseGates.rowAll sAll (CellSet.ofList [a,c,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ach : RBaseGates.rowAll sAll (CellSet.ofList [a,c,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aci : RBaseGates.rowAll sAll (CellSet.ofList [a,c,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acj : RBaseGates.rowAll sAll (CellSet.ofList [a,c,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ade : RBaseGates.rowAll sAll (CellSet.ofList [a,d,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adf : RBaseGates.rowAll sAll (CellSet.ofList [a,d,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adg : RBaseGates.rowAll sAll (CellSet.ofList [a,d,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adh : RBaseGates.rowAll sAll (CellSet.ofList [a,d,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adi : RBaseGates.rowAll sAll (CellSet.ofList [a,d,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adj : RBaseGates.rowAll sAll (CellSet.ofList [a,d,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aef : RBaseGates.rowAll sAll (CellSet.ofList [a,e,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeg : RBaseGates.rowAll sAll (CellSet.ofList [a,e,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeh : RBaseGates.rowAll sAll (CellSet.ofList [a,e,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aei : RBaseGates.rowAll sAll (CellSet.ofList [a,e,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aej : RBaseGates.rowAll sAll (CellSet.ofList [a,e,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afg : RBaseGates.rowAll sAll (CellSet.ofList [a,f,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afh : RBaseGates.rowAll sAll (CellSet.ofList [a,f,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afi : RBaseGates.rowAll sAll (CellSet.ofList [a,f,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afj : RBaseGates.rowAll sAll (CellSet.ofList [a,f,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agh : RBaseGates.rowAll sAll (CellSet.ofList [a,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agi : RBaseGates.rowAll sAll (CellSet.ofList [a,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agj : RBaseGates.rowAll sAll (CellSet.ofList [a,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahi : RBaseGates.rowAll sAll (CellSet.ofList [a,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahj : RBaseGates.rowAll sAll (CellSet.ofList [a,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aij : RBaseGates.rowAll sAll (CellSet.ofList [a,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcd : RBaseGates.rowAll sAll (CellSet.ofList [b,c,d]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bce : RBaseGates.rowAll sAll (CellSet.ofList [b,c,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcf : RBaseGates.rowAll sAll (CellSet.ofList [b,c,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcg : RBaseGates.rowAll sAll (CellSet.ofList [b,c,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bch : RBaseGates.rowAll sAll (CellSet.ofList [b,c,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bci : RBaseGates.rowAll sAll (CellSet.ofList [b,c,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcj : RBaseGates.rowAll sAll (CellSet.ofList [b,c,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bde : RBaseGates.rowAll sAll (CellSet.ofList [b,d,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdf : RBaseGates.rowAll sAll (CellSet.ofList [b,d,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdg : RBaseGates.rowAll sAll (CellSet.ofList [b,d,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdh : RBaseGates.rowAll sAll (CellSet.ofList [b,d,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdi : RBaseGates.rowAll sAll (CellSet.ofList [b,d,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdj : RBaseGates.rowAll sAll (CellSet.ofList [b,d,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bef : RBaseGates.rowAll sAll (CellSet.ofList [b,e,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beg : RBaseGates.rowAll sAll (CellSet.ofList [b,e,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beh : RBaseGates.rowAll sAll (CellSet.ofList [b,e,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bei : RBaseGates.rowAll sAll (CellSet.ofList [b,e,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bej : RBaseGates.rowAll sAll (CellSet.ofList [b,e,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfg : RBaseGates.rowAll sAll (CellSet.ofList [b,f,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfh : RBaseGates.rowAll sAll (CellSet.ofList [b,f,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfi : RBaseGates.rowAll sAll (CellSet.ofList [b,f,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfj : RBaseGates.rowAll sAll (CellSet.ofList [b,f,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgh : RBaseGates.rowAll sAll (CellSet.ofList [b,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgi : RBaseGates.rowAll sAll (CellSet.ofList [b,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgj : RBaseGates.rowAll sAll (CellSet.ofList [b,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhi : RBaseGates.rowAll sAll (CellSet.ofList [b,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhj : RBaseGates.rowAll sAll (CellSet.ofList [b,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bij : RBaseGates.rowAll sAll (CellSet.ofList [b,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cde : RBaseGates.rowAll sAll (CellSet.ofList [c,d,e]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdf : RBaseGates.rowAll sAll (CellSet.ofList [c,d,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdg : RBaseGates.rowAll sAll (CellSet.ofList [c,d,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdh : RBaseGates.rowAll sAll (CellSet.ofList [c,d,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdi : RBaseGates.rowAll sAll (CellSet.ofList [c,d,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdj : RBaseGates.rowAll sAll (CellSet.ofList [c,d,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cef : RBaseGates.rowAll sAll (CellSet.ofList [c,e,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceg : RBaseGates.rowAll sAll (CellSet.ofList [c,e,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceh : RBaseGates.rowAll sAll (CellSet.ofList [c,e,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cei : RBaseGates.rowAll sAll (CellSet.ofList [c,e,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cej : RBaseGates.rowAll sAll (CellSet.ofList [c,e,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfg : RBaseGates.rowAll sAll (CellSet.ofList [c,f,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfh : RBaseGates.rowAll sAll (CellSet.ofList [c,f,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfi : RBaseGates.rowAll sAll (CellSet.ofList [c,f,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfj : RBaseGates.rowAll sAll (CellSet.ofList [c,f,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgh : RBaseGates.rowAll sAll (CellSet.ofList [c,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgi : RBaseGates.rowAll sAll (CellSet.ofList [c,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgj : RBaseGates.rowAll sAll (CellSet.ofList [c,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chi : RBaseGates.rowAll sAll (CellSet.ofList [c,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chj : RBaseGates.rowAll sAll (CellSet.ofList [c,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cij : RBaseGates.rowAll sAll (CellSet.ofList [c,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_def : RBaseGates.rowAll sAll (CellSet.ofList [d,e,f]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deg : RBaseGates.rowAll sAll (CellSet.ofList [d,e,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deh : RBaseGates.rowAll sAll (CellSet.ofList [d,e,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dei : RBaseGates.rowAll sAll (CellSet.ofList [d,e,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dej : RBaseGates.rowAll sAll (CellSet.ofList [d,e,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfg : RBaseGates.rowAll sAll (CellSet.ofList [d,f,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfh : RBaseGates.rowAll sAll (CellSet.ofList [d,f,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfi : RBaseGates.rowAll sAll (CellSet.ofList [d,f,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfj : RBaseGates.rowAll sAll (CellSet.ofList [d,f,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgh : RBaseGates.rowAll sAll (CellSet.ofList [d,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgi : RBaseGates.rowAll sAll (CellSet.ofList [d,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgj : RBaseGates.rowAll sAll (CellSet.ofList [d,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhi : RBaseGates.rowAll sAll (CellSet.ofList [d,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhj : RBaseGates.rowAll sAll (CellSet.ofList [d,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dij : RBaseGates.rowAll sAll (CellSet.ofList [d,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efg : RBaseGates.rowAll sAll (CellSet.ofList [e,f,g]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efh : RBaseGates.rowAll sAll (CellSet.ofList [e,f,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efi : RBaseGates.rowAll sAll (CellSet.ofList [e,f,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efj : RBaseGates.rowAll sAll (CellSet.ofList [e,f,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egh : RBaseGates.rowAll sAll (CellSet.ofList [e,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egi : RBaseGates.rowAll sAll (CellSet.ofList [e,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egj : RBaseGates.rowAll sAll (CellSet.ofList [e,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehi : RBaseGates.rowAll sAll (CellSet.ofList [e,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehj : RBaseGates.rowAll sAll (CellSet.ofList [e,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_eij : RBaseGates.rowAll sAll (CellSet.ofList [e,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgh : RBaseGates.rowAll sAll (CellSet.ofList [f,g,h]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgi : RBaseGates.rowAll sAll (CellSet.ofList [f,g,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgj : RBaseGates.rowAll sAll (CellSet.ofList [f,g,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhi : RBaseGates.rowAll sAll (CellSet.ofList [f,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhj : RBaseGates.rowAll sAll (CellSet.ofList [f,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fij : RBaseGates.rowAll sAll (CellSet.ofList [f,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghi : RBaseGates.rowAll sAll (CellSet.ofList [g,h,i]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghj : RBaseGates.rowAll sAll (CellSet.ofList [g,h,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_gij : RBaseGates.rowAll sAll (CellSet.ofList [g,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_hij : RBaseGates.rowAll sAll (CellSet.ofList [h,i,j]) = true := by rw [rowAll_sAll_ofList]; decide +kernel

set_option maxRecDepth 100000 in
/-- `sAll` holds on every live board. -/
theorem check_all : RBaseGates.everyBoard sAll = true := by
  show XFoundation.triples.all (RBaseGates.rowAll sAll) = true
  rw [XFoundation.triples, RBaseGates.tripleWords_eq]
  simp only [RBaseGates.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    k_abc, k_abd, k_abe, k_abf, k_abg, k_abh, k_abi, k_abj, k_acd, k_ace, k_acf, k_acg, k_ach, k_aci, k_acj, k_ade, k_adf, k_adg, k_adh, k_adi, k_adj, k_aef, k_aeg, k_aeh, k_aei, k_aej, k_afg, k_afh, k_afi, k_afj, k_agh, k_agi, k_agj, k_ahi, k_ahj, k_aij, k_bcd, k_bce, k_bcf, k_bcg, k_bch, k_bci, k_bcj, k_bde, k_bdf, k_bdg, k_bdh, k_bdi, k_bdj, k_bef, k_beg, k_beh, k_bei, k_bej, k_bfg, k_bfh, k_bfi, k_bfj, k_bgh, k_bgi, k_bgj, k_bhi, k_bhj, k_bij, k_cde, k_cdf, k_cdg, k_cdh, k_cdi, k_cdj, k_cef, k_ceg, k_ceh, k_cei, k_cej, k_cfg, k_cfh, k_cfi, k_cfj, k_cgh, k_cgi, k_cgj, k_chi, k_chj, k_cij, k_def, k_deg, k_deh, k_dei, k_dej, k_dfg, k_dfh, k_dfi, k_dfj, k_dgh, k_dgi, k_dgj, k_dhi, k_dhj, k_dij, k_efg, k_efh, k_efi, k_efj, k_egh, k_egi, k_egj, k_ehi, k_ehj, k_eij, k_fgh, k_fgi, k_fgj, k_fhi, k_fhj, k_fij, k_ghi, k_ghj, k_gij, k_hij, Bool.true_and]

theorem s_at {x : Board} (live : Rules.liveBoard x = true) : sCheck x = true := by
  have c := RBaseGates.everyBoard_at check_all x live
  simp only [sAll, Bool.and_eq_true] at c
  exact c.1

theorem dns_at {x : Board} (live : Rules.liveBoard x = true) : dnsCheck x = true := by
  have c := RBaseGates.everyBoard_at check_all x live
  simp only [sAll, Bool.and_eq_true] at c
  exact c.2

/-! ## The tables, checked on their boards -/

set_option maxRecDepth 100000 in
theorem hl_check : hlBoards.all (fun x => Rules.liveBoard x && winWith .second sdGray 3 x) = true := by
  rw [hl_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem hw_check : hwBoards.all (fun x => Rules.liveBoard x && x.turn == .first &&
    match replyIn hwMoves x with
    | none => false
    | some t => (RSource.targets x).contains t && hlBoards.contains t.swapColors) = true := by
  rw [hw_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem sq3_check : (Rules.liveBoard sq3 && quiet sq3) = true := by rw [sq3_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- Every row of DN-S, in four frames, is an actual move of a Black turn of S into H_L. -/
theorem dns_rows_check : dnsPairs.all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 &&
    hlBoards.contains m.2.swapColors) = true := by rw [dns_rows_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- The table sizes: the chapter's rows in four frames. -/
theorem tables_facts : (hlBoards.length == 12 && sdGray.length == 24 && hwBoards.length == 4 &&
    hwMoves.length == 4 && dnsPairs.length == 40) = true := by decide +kernel

/-! ## 2.5. Theorem S-DIRECT -/

/-- **Theorem S-DIRECT.** -/
theorem s_direct (s : Pos) (h : isS s.val = true) :
    RMemory.immediate s.val = true ∨ quiet s.val = true ∨ hlBoards.contains s.val = true ∨
      sGood s.val = true := by
  have c := s_at (isS_parts h).1
  simp only [sCheck, h, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c
  rcases c with ((im | q) | hl) | gd
  · exact Or.inl im
  · exact Or.inr (Or.inl q)
  · exact Or.inr (Or.inr (Or.inl hl))
  · exact Or.inr (Or.inr (Or.inr gd))

theorem sGood_nonloss {s : Pos} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
    (h : sGood s.val = true) : Nonloss Rules.game .first s := by
  simp only [sGood, Bool.and_eq_true] at h
  obtain ⟨q, legal, eq⟩ := target_move live h.1.2
  exact nonloss_move turn legal (closes_nonloss (by rw [eq]; exact h.2))

/-- **Corollary.** A Black turn of S that is neither Q nor H_L: Black does not lose. -/
theorem s_nonloss (s : Pos) (h : isS s.val = true) (nq : quiet s.val = false)
    (nh : hlBoards.contains s.val = false) : Nonloss Rules.game .first s := by
  obtain ⟨live, turn⟩ := isS_parts h
  rcases s_direct s h with im | q | hl | gd
  · exact RBaseGates.w0_nonloss ⟨live, turn, im⟩
  · rw [nq] at q
    cases q
  · rw [nh] at hl
    cases hl
  · exact sGood_nonloss live turn gd

/-! ## 4. H_L and H_W -/

/-- **Lemma H_L.** Gray wins on H_L within 12 plies. -/
theorem hl_lost (s : Pos) (h : hlBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 12 := by
  have c := List.all_eq_true.mp hl_check s.val (by simpa using h)
  simp only [Bool.and_eq_true] at c
  exact winWith_sound .second sdGray 3 s c.1 c.2

/-- **Corollary.** A Black turn of S that is Q or H_L: Gray wins within 12 plies. -/
theorem s_lost (s : Pos) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
    (h : (hlBoards.contains s.val || quiet s.val) = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 12 := by
  rcases Bool.or_eq_true _ _ |>.mp h with hl | q
  · exact hl_lost s hl
  · have w := quiet_lost live q
    rw [turn] at w
    obtain ⟨σ, w⟩ := w
    exact ⟨σ, w.weaken (by decide)⟩

/-- **Lemma H_W.** Black wins on H_W within 13 plies: i→h, then H_L with the colours swapped. -/
theorem hw_won (s : Pos) (h : hwBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 13 := by
  have row := List.all_eq_true.mp hw_check s.val (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq] at row
  obtain ⟨⟨live, turn⟩, rest⟩ := row
  cases hr : replyIn hwMoves s.val with
  | none => simp [hr] at rest
  | some t =>
    simp only [hr, Bool.and_eq_true] at rest
    obtain ⟨q, legal, eq⟩ := target_move live rest.1
    have hq : hlBoards.contains (ColorSwap.swap q).val = true := by
      rw [ColorSwap.swap_val, eq]; exact rest.2
    have back : ∃ σ : Strategy Rules.game Player.second.other, WinWithin σ q 12 :=
      swap_win (by simpa using hl_lost (ColorSwap.swap q) hq)
    exact move_winWithin (G := Rules.game) turn legal back

/-! ## 3. SQ3 -/

/-- **Lemma SQ3.** `dej/afi;회` is Q: Black wins within 10 plies. -/
theorem sq3_lost (s : Pos) (h : s.val = sq3) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 10 := by
  have c := sq3_check
  simp only [Bool.and_eq_true] at c
  rw [← h] at c
  have w := quiet_lost c.1 c.2
  have turn : s.val.turn = .second := by rw [h]; rfl
  rw [turn] at w
  exact w

/-! ## 5. Theorem DN-S -/

/-- **Theorem DN-S.** A Black turn of S with a move into H_L (colour swapped) has W0 or W1, or is
H_W. -/
theorem dn_s (p ℓ : Pos) (h : isS p.val = true) (legal : Rules.game.Move p ℓ)
    (hl : hlBoards.contains ℓ.val.swapColors = true) :
    RMemory.immediate p.val = true ∨ entry .first p.val = true ∨ hwBoards.contains p.val = true := by
  have c := dns_at (isS_parts h).1
  simp only [dnsCheck, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at c
  rcases c.1 with ((im | en) | hw) | none
  · exact Or.inl im
  · exact Or.inr (Or.inl en)
  · exact Or.inr (Or.inr hw)
  · exfalso
    have row := List.all_eq_true.mp none ℓ.val (move_target (isS_parts h).1 legal)
    rw [hl] at row
    cases row

/-- The pairs of DN-S are exactly the rows in four frames. -/
theorem dn_s_rows (p ℓ : Pos) (h : isS p.val = true) (legal : Rules.game.Move p ℓ)
    (hl : hlBoards.contains ℓ.val.swapColors = true) : dnsPairs.contains (p.val, ℓ.val) = true := by
  have c := dns_at (isS_parts h).1
  simp only [dnsCheck, h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.2 ℓ.val (move_target (isS_parts h).1 legal)
  rw [hl] at row
  simpa using row

end Abalone.SDefense
