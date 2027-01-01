import Abalone.StrongHuman
import Abalone.LowerHuman

/-!
# The upper bound of the distance and the longest win, for a human reader (2026-11-29)

The Lean side of `proofs_v2/DISTANCE_UPPER.ko.md`. Black is the side to move. The structural W and
L are those of `StrongHuman`; this module bounds their wins by 11 and 12 plies, class by class, and
joins the bound with the lower bound of `LowerHuman`.

| chapter | Lean |
|---|---|
| 0, the costs of the centre win (3/5/7 and 4/6/8 by the third marble) | `tableOf`, `owner_to_move_table`, `owner_waiting_table` (from `CenterWin`, both colours) |
| 1.1, b and q | `closeIn p k` (the cheapest of W0, both centres and a safe entry costs at most k; `b ≤ k` gives it), `closeIn_sound`; `quietIn k` (`q ≤ k` gives it), `quietIn_sound` |
| a winner's table with costs | `winIn` (one move of the table on the winner's turn, every move on the loser's, `closeIn` at the end), `winIn_sound` (any table) |
| 1.2, the small Q | `smallQ`, `small_q_check` |
| 2, Lemma (slow C1) | `slowShapes`, `slowIn`, `slowOk`, `slow_c1` |
| 3, Q* and Lemma Q8 | `qStarBoards`, `qstar_check`, `q8Ok`, `q8` |
| 4, B | `bx_within_check`, `bx_nine`, `bx7_two`; BX2–BX4 within 7: `bxSeven`, `bx_seven` |
| 5.1, H_L and H_W | `sdQ`, `hl_within_check`, `hl_ten`, `hl_eight`; `hwTable`, `hw_within_check`, `hw_nine` |
| 5.2, X* and Lemma W9 | `xStarBoards`, `qpRows`, `qpBoards`, `qp_check`, `wqOk`, `winS_within` |
| 5.3, S | `budgetS`, `winS_within`, `lossS_ten` |
| 6, T1, T2, NX1–NX4, N | `tBoards`, `nxRows`, `nx_check`, `nxOk`, `budgetN`, `winN_eleven`, `lossN_within` |
| 7.1, EB1–EB3, QE1–QE3, the W of E | `ebRows`, `bypassRows`, `ebBoards`, `eb_check`, `qeRows`, `qe_check`, `ebOk`, `eb_eleven`, `winE_eleven` |
| 7.2, the L of E | `ke_twelve` (K_E: every move goes into W, by the strong solution) |
| 8, Theorem DB-G | `W_win_eleven`, `L_win_twelve`; class by class `winA_seven`, `StrongHuman.lossA_sound` (8), `winB_nine`, `lossB_two`, `winS_within`, `lossS_ten`, `winN_eleven`, `lossN_within`, `winE_eleven`, `ke_twelve` |
| 9, the longest win | `AllWinsWithin`, `all_wins_within_twelve`, `roots_L`, `root_exact`, `twelve_needed`, `maximum_twelve` |

`upAll x` is `slowOk`, `q8Ok`, `wqOk`, `nxOk` and `ebOk` at one board. The kernel computes it on
every live board, one block per Black triple (`k_abc` … `k_hij`); off the Black turns each part is
`true` at once. The bounds themselves are theorems, class by class, in the order A, B, S, N, the W
of E, the L of E. The checks take the tables as arguments and are sound for every table
(`winIn_sound`), so a wrong, missing or illegal move can only make a check fail. No line of play is
searched: a table names the winner's move, and only the closing (W0, both centres, or one move that
is a safe entry) is read off the actual moves, as in `EBDefense`.

Of the table checks, the theorems use `bx_within_check`, `hl_within_check`, `hw_within_check`,
`eb_check` and `roots_L`. The others (`small_q_check`, `qstar_check`, `sd_q_check`, `qp_check`,
`nx_check`, `qe_check`, `bypass_qe`, `tables_facts`) check the chapter's tables on their boards and
are not used by a theorem; nor are `slow_c1`, `bx_seven` and `hl_eight`.

Not used: R's starts and R's non-loss, the old strong solution (`StrongSolution`), the level and
distance tables, the search (`UpperSearch`, `SearchSolution`), the old lower bound modules, the old
`MaximumTwelve`, the old structural decisions. `AllWinsWithin` is written again here with the same
body as `MaximumTwelve.AllWinsWithin`.
-/

namespace Abalone.UpperHuman
open AbstractGame Abalone Cell10 Abalone.EBDefense Abalone.SDefense Abalone.StrongHuman
open Abalone.RBaseGates (isWord)

/-! ## 0–1. Costs -/

/-- The cost by the third marble of the side `p` that holds both centres: 3 on an end cell, 5 on
b or i, 7 on d or g (`CenterWin.table`, read for `p`). -/
def tableOf (p : Player) (x : Board) : Nat :=
  match p with
  | .first => CenterWin.table x
  | .second => CenterWin.table x.swapColors

/-- The owner of both centres moves: a win within 3 / 5 / 7. -/
theorem owner_to_move_table (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p) (owns : CenterWin.Owns p s.val = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s (tableOf p s.val) := by
  cases p with
  | first =>
    obtain ⟨⟨σ, win⟩, le⟩ := CenterWin.black_owner_to_move s live turn owns
    exact ⟨σ, win.weaken le⟩
  | second =>
    apply CenterWin.transfer_second
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .first := by
      change s.val.turn.other = .first
      rw [turn]
      rfl
    obtain ⟨⟨σ, win⟩, le⟩ := CenterWin.black_owner_to_move (ColorSwap.swap s) live' turn' owns
    exact ⟨σ, win.weaken le⟩

/-- The other side moves and has no ejection: the owner wins within 4 / 6 / 8. -/
theorem owner_waiting_table (p : Player) (s : Rules.Position) (live : Rules.winner s = none)
    (turn : s.val.turn = p.other) (owns : CenterWin.Owns p s.val = true)
    (calm : RMemory.immediate s.val = false) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s (tableOf p s.val + 1) := by
  cases p with
  | first =>
    obtain ⟨⟨σ, win⟩, le⟩ := CenterWin.black_owner_waiting s live turn owns calm
    exact ⟨σ, win.weaken le⟩
  | second =>
    apply CenterWin.transfer_second
    have live' := ImmediateWin.swap_live s live
    have turn' : (ColorSwap.swap s).val.turn = .second := by
      change s.val.turn.other = .second
      rw [turn]
      rfl
    have calm' : RMemory.immediate (ColorSwap.swap s).val = false := by
      rw [ImmediateWin.immediate_swap s live, calm]
    obtain ⟨⟨σ, win⟩, le⟩ := CenterWin.black_owner_waiting (ColorSwap.swap s) live' turn' owns calm'
    exact ⟨σ, win.weaken le⟩

/-- The cheapest closing of the side to move `p` costs at most `k`: W0 (1), both centres
(3 / 5 / 7), or a safe entry (5 / 7 / 9 by the third marble after it). The chapter's b is the
cost of the first of the three that applies, so `b ≤ k` gives `closeIn p k`. -/
def closeIn (p : Player) (k : Nat) (x : Board) : Bool :=
  x.turn == p &&
    ((RMemory.immediate x && decide (1 ≤ k)) ||
      (CenterWin.Owns p x && decide (tableOf p x ≤ k)) ||
      (RSource.targets x).any fun t => safeArrival p t && decide (tableOf p t + 2 ≤ k))

theorem w0_one {p : Player} {s : Rules.Position} (live : Rules.liveBoard s.val = true)
    (turn : s.val.turn = p) (im : RMemory.immediate s.val = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s 1 := by
  subst turn
  exact ⟨_, ImmediateWin.immediate_winWithin_one s (no_winner live) im⟩

theorem closeIn_sound {p : Player} {k : Nat} {s : Rules.Position}
    (live : Rules.liveBoard s.val = true) (hc : closeIn p k s.val = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s k := by
  simp only [closeIn, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨turn, (⟨im, le⟩ | ⟨own, le⟩) | ent⟩ := hc
  · obtain ⟨σ, w⟩ := w0_one live turn im
    exact ⟨σ, w.weaken le⟩
  · obtain ⟨σ, w⟩ := owner_to_move_table p s (no_winner live) turn own
    exact ⟨σ, w.weaken le⟩
  · obtain ⟨t, mem, safe⟩ := List.any_eq_true.mp ent
    obtain ⟨q, legal, eq⟩ := (RSource.mem_targets_iff live t).mp mem
    subst eq
    simp only [safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at safe
    obtain ⟨⟨⟨⟨tl, tt⟩, own⟩, qt⟩, le⟩ := safe
    obtain ⟨σ, w⟩ := move_winWithin (G := Rules.game) turn legal
      (owner_waiting_table p q (no_winner tl) tt own qt)
    exact ⟨σ, w.weaken le⟩

/-- A winner's table with costs. On `p`'s turn: `p` closes within the budget, or the move `ms`
names is an actual move to a live board that passes with one ply less. On the other side's turn:
every actual move leads to a live board that passes with one ply less. -/
def winIn (p : Player) (ms : List (Board × Board)) : Nat → Board → Bool
  | 0, _ => false
  | k + 1, x =>
    if x.turn = p then
      closeIn p (k + 1) x ||
        match replyIn ms x with
        | none => false
        | some t => (RSource.targets x).contains t && Rules.liveBoard t && winIn p ms k t
    else (RSource.targets x).all fun y => Rules.liveBoard y && winIn p ms k y

/-- **Soundness, for every table.** A live board that passes with `k` is a win for `p` within `k`. -/
theorem winIn_sound (p : Player) (ms : List (Board × Board)) : ∀ (k : Nat) (s : Rules.Position),
    Rules.liveBoard s.val = true → winIn p ms k s.val = true →
      ∃ σ : Strategy Rules.game p, WinWithin σ s k
  | 0, s, _, hw => by simp [winIn] at hw
  | k + 1, s, live, hw => by
    unfold winIn at hw
    by_cases tp : s.val.turn = p
    · simp only [tp, ↓reduceIte] at hw
      rcases Bool.or_eq_true _ _ |>.mp hw with cl | tab
      · exact closeIn_sound live cl
      · cases hr : replyIn ms s.val with
        | none => simp [hr] at tab
        | some t =>
          simp only [hr, Bool.and_eq_true] at tab
          obtain ⟨⟨mem, tl⟩, tw⟩ := tab
          obtain ⟨q, legal, eq⟩ := target_move live mem
          subst eq
          exact move_winWithin (G := Rules.game) tp legal (winIn_sound p ms k q tl tw)
    · simp only [tp, ↓reduceIte] at hw
      have all := List.all_eq_true.mp hw
      exact all_moves_winWithin (G := Rules.game) (p := p) (no_winner live) tp fun q legal => by
        have hq := all q.val (move_target live legal)
        simp only [Bool.and_eq_true] at hq
        exact winIn_sound p ms k q hq.1 hq.2

/-- After every move of the side to move, the other side closes within `k - 1`. The chapter's
`q ≤ k` gives `quietIn k`. -/
def quietIn (k : Nat) (x : Board) : Bool := winIn x.turn.other [] k x

theorem quietIn_sound {k : Nat} {s : Rules.Position} (live : Rules.liveBoard s.val = true)
    (h : quietIn k s.val = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s k :=
  winIn_sound _ [] k s live h

/-- The chapter's rows `(board, board)` in the four frames. -/
def pairsIn (rs : List (Board × Board)) : List (Board × Board) :=
  rs.flatMap fun m => Frame4.all.map fun fr => (transform fr m.1, transform fr m.2)

/-! ## 1.2. The small Q -/

/-- The small Q the chapter uses, with their q. -/
def smallQ : List (Board × Nat) :=
  [(board [a,f,h] [c,g,j] .second, 6),   -- SQ0
   (board [a,b,e] [c,f,g] .second, 2),   -- SQ1
   (board [e,h,i] [f,g,j] .second, 2),   -- SQ1 turned over
   (board [a,f,i] [c,d,g] .second, 6),   -- after BX2
   (board [a,f,i] [c,d,j] .second, 6),   -- after BX3
   (board [b,c,e] [a,i,j] .second, 8),   -- after BX6
   (board [b,e,h] [d,i,j] .first, 2)]    -- BX7

/-! ## 2. Slow C1 -/

/-- The three slow shapes of the chapter, each with the cells the other side must hold (b and c
for `afg`). -/
def slowShapes : List (List Cell10 × List Cell10) :=
  [([a,d,f], []), ([a,f,g], [b,c]), ([d,e,g], [])]

/-- Black's cells are a copy of `adf`, of `afg` with Gray on the copy of b and c, or of `deg`. -/
def slowIn (x : Board) : Bool :=
  Frame4.all.any fun fr =>
    let y := transform fr x
    slowShapes.any fun r => isWord y.black r.1 && r.2.all fun v => y.gray.has v

/-- Lemma (slow C1) at one board: a Black turn with one Black centre and b = 9 has a slow shape, and
the other centre is empty. -/
def slowOk (x : Board) : Bool :=
  !(Rules.liveBoard x && x.turn == .first && RMemory.oneCenter x.black && closeIn .first 9 x &&
      !closeIn .first 7 x) ||
    (slowIn x && !x.gray.has e && !x.gray.has f)

/-! ## 3. Q* and Lemma Q8 -/

/-- Q* (`afg/cej;회`) read with the side to move as Black: `cej/afg;흑` in the four frames. -/
def qStarBoards : List Board := boardsIn Frame4.all [([c,e,j], [a,f,g])] .first

/-- Lemma Q8 at one board: a Black turn of S that is Q is Q*, or q ≤ 8. -/
def q8Ok (x : Board) : Bool := !isS x || !quiet x || qStarBoards.contains x || quietIn 8 x

/-! ## 4. B -/

/-- BX2, BX3, BX4: within 7. -/
def bxSeven : List Board :=
  boardsIn Frame4.all [([a,e,h], [c,d,g]), ([a,e,h], [c,d,j]), ([a,e,h], [c,g,j])] .first

/-! ## 5. S -/

/-- The q of the arrivals of SD1–SD6 (5.1), in the order of `sdRows`. -/
def sdQ : List Nat := [2, 6, 2, 8, 8, 8]

/-- The arrival of an SD row in a frame: Black to move after Gray's answer. -/
def sdArrival (r : List Cell10 × List Cell10 × List Cell10) (fr : Frame4) : Board :=
  transform fr (board r.1 r.2.2 .first)

/-- H_W: i→h, then Black's answers: SD1–SD6 with the colours swapped. -/
def hwTable : List (Board × Board) :=
  hwMoves ++ sdGray.map fun m => (m.1.swapColors, m.2.swapColors)

/-- X*: `deg/afh;흑` in the four frames. -/
def xStarBoards : List Board := boardsIn Frame4.all [([d,e,g], [a,f,h])] .first

/-- QP1, QP2: the Black turns of S with a move into Q*. -/
def qpRows : List (Board × Board) :=
  [(board [b,f,g] [c,e,j] .first, board [a,f,g] [c,e,j] .second),
   (board [d,f,g] [c,e,j] .first, board [a,f,g] [c,e,j] .second)]

def qpBoards : List Board := (pairsIn qpRows).map Prod.fst

/-- Lemma W9 at one board: a Black turn of S with a move into Q* is a QP row, and it has W0 or is
X*. -/
def wqOk (x : Board) : Bool :=
  !isS x || ((RSource.targets x).all fun t => !qStarBoards.contains t.swapColors) ||
    (qpBoards.contains x && (RMemory.immediate x || xStarBoards.contains x))

/-- The bound of a W of A, B, S: 11 on X*, else 9. -/
def budgetS (x : Board) : Nat := if xStarBoards.contains x then 11 else 9

/-! ## 6. N -/

/-- T1, T2: `abh/deg;흑`, `ach/deg;흑` in the four frames. -/
def tBoards : List Board := boardsIn Frame4.all [([a,b,h], [d,e,g]), ([a,c,h], [d,e,g])] .first

/-- NX1–NX4, Gray to move: the moves of N into X*. -/
def nxRows : List (Board × Board) :=
  [(board [d,e,g] [a,b,h] .second, board [d,e,g] [a,f,h] .first),
   (board [d,e,g] [a,c,h] .second, board [d,e,g] [a,f,h] .first),
   (board [d,e,g] [a,h,i] .second, board [d,e,g] [a,f,h] .first),
   (board [d,e,g] [a,h,j] .second, board [d,e,g] [a,f,h] .first)]

/-- A Black turn of N. -/
def isN (x : Board) : Bool := Rules.liveBoard x && x.turn == .first && kindOf x == .N

/-- A Black turn of N with a move into X* is T1 or T2. -/
def nxOk (x : Board) : Bool :=
  !isN x || ((RSource.targets x).all fun t => !xStarBoards.contains t.swapColors) ||
    tBoards.contains x

/-- The bound of an L of A, N: 12 on T1, T2, else 10. -/
def budgetN (x : Board) : Nat := if tBoards.contains x then 12 else 10

/-! ## 7. E -/

/-- EB1–EB3, Gray to move: the moves of E into T1, T2. -/
def ebRows : List (Board × Board) :=
  [(board [a,b,h] [d,g,i] .second, board [a,b,h] [d,e,g] .first),
   (board [a,c,h] [b,d,g] .second, board [a,c,h] [d,e,g] .first),
   (board [a,c,h] [d,g,i] .second, board [a,c,h] [d,e,g] .first)]

/-- The bypass d→e of EB1–EB3 into QE1–QE3. -/
def bypassRows : List (Board × Board) :=
  [(board [a,b,h] [d,g,i] .second, board [a,b,h] [e,g,i] .first),
   (board [a,c,h] [b,d,g] .second, board [a,c,h] [b,e,g] .first),
   (board [a,c,h] [d,g,i] .second, board [a,c,h] [e,g,i] .first)]

def bypassMoves : List (Board × Board) := pairsIn bypassRows

/-- EB1–EB3 read with the side to move as Black. -/
def ebBoards : List Board := (pairsIn ebRows).map fun m => m.1.swapColors

/-- QE1–QE3. A Black turn, and each Black move (Black's cells after it) with Gray's evidence:
`true` an ejection (E), `false` a safe capture of both centres (C). -/
def qeRows : List (List Cell10 × List Cell10 × List (List Cell10 × Bool)) :=
  [([a,b,h], [e,g,i],
     [([a,b,d], true), ([a,c,h], true), ([a,f,h], true), ([b,c,h], false), ([b,d,h], false)]),
   ([a,c,h], [b,e,g],
     [([a,c,d], false), ([a,c,i], false), ([a,f,h], true), ([c,d,h], true)]),
   ([a,c,h], [e,g,i],
     [([a,b,h], true), ([a,c,d], true), ([a,f,h], true), ([b,c,h], false), ([c,d,h], false)])]

/-- A QE row in a frame: Black has no W0, the listed moves are exactly Black's moves, and Gray has
the stated evidence after each. -/
def qeOk (r : List Cell10 × List Cell10 × List (List Cell10 × Bool)) (fr : Frame4) : Bool :=
  let x := transform fr (board r.1 r.2.1 .first)
  Rules.liveBoard x && !RMemory.immediate x && (RSource.targets x).length == r.2.2.length &&
    r.2.2.all fun m =>
      let y := transform fr (board m.1 r.2.1 .second)
      (RSource.targets x).contains y && Rules.liveBoard y &&
        ((r.2.2.filter fun m' => m'.1 == m.1).length == 1) &&
        (if m.2 then RMemory.immediate y else !RMemory.immediate y && entry .second y)

/-- A Black turn of E with a move into T1, T2 is EB1–EB3. -/
def ebOk (x : Board) : Bool :=
  !isE x || ((RSource.targets x).all fun t => !tBoards.contains t.swapColors) ||
    ebBoards.contains x

/-! ## The kernel check, one block per Black triple -/

def upAll (x : Board) : Bool := slowOk x && q8Ok x && wqOk x && nxOk x && ebOk x


/-! ## Fast 10-bit bridge (`Abalone.XFoundation.Fast10`) -/

section Fast10Bridge
open Abalone.XFoundation.Fast10

private def table10 (bm : Nat) : Nat :=
  if bm &&& 645 != 0 then 3 else if bm &&& 258 != 0 then 5 else 7

private theorem table10_eq (s : Board) : CenterWin.table s = table10 s.black.encode := by
  unfold CenterWin.table table10
  have hm1 : cellsMask [a, c, h, j] = 645 := by decide
  have hm2 : cellsMask [b, i] = 258 := by decide
  have h1 : (s.black.has a || s.black.has c || s.black.has h || s.black.has j) =
      (s.black.encode &&& 645 != 0) := by
    have := and_mask_ne_zero s.black [a, c, h, j]
    rw [hm1] at this
    simpa [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] using this.symm
  have h2 : (s.black.has b || s.black.has i) = (s.black.encode &&& 258 != 0) := by
    have := and_mask_ne_zero s.black [b, i]
    rw [hm2] at this
    simpa [List.any_cons, List.any_nil, Bool.or_false] using this.symm
  rw [h1, h2]

private def tableOf10 (p : Player) (bm gm : Nat) : Nat :=
  match p with
  | .first => table10 bm
  | .second => table10 gm

private theorem tableOf10_eq (p : Player) (x : Board) :
    tableOf p x = tableOf10 p x.black.encode x.gray.encode := by
  cases p <;> simp [tableOf, tableOf10, table10_eq, Board.swapColors]

private def closeIn10 (p : Player) (k bm gm : Nat) (tu : Player) : Bool :=
  tu == p &&
    (((if tu == .first then imm10 bm gm else imm10 gm bm) && decide (1 ≤ k)) ||
      ((if p == .first then bothCenters10 bm else bothCenters10 gm) && decide (tableOf10 p bm gm ≤ k)) ||
      (live10 bm gm &&
        (succs10 (if p == .first then bm else gm) (if p == .first then gm else bm)).any fun pr =>
          pr.2.2 && bothCenters10 pr.1 && !imm10 pr.2.1 pr.1 && decide (table10 pr.1 + 2 ≤ k)))

private theorem closeIn10_eq (p : Player) (k : Nat) (x : Board) :
    closeIn p k x = closeIn10 p k x.black.encode x.gray.encode x.turn := by
  unfold closeIn closeIn10
  cases htu : (x.turn == p) with
  | false => simp
  | true =>
    have htp : x.turn = p := eq_of_beq htu
    have hown : CenterWin.Owns p x = (if p == .first then bothCenters10 x.black.encode else bothCenters10 x.gray.encode) := by
      cases p <;> simp [CenterWin.Owns, bothCenters_eq]
    simp only [Bool.true_and]
    rw [immediate_eq, hown, tableOf10_eq]
    congr 1
    cases hl : Rules.liveBoard x with
    | false =>
      have hl10 : live10 x.black.encode x.gray.encode = false := by rw [← liveBoard_eq]; exact hl
      simp [RSource.targets, hl, hl10]
    | true =>
      have hl10 : live10 x.black.encode x.gray.encode = true := by rw [← liveBoard_eq]; exact hl
      have hl10_own : live10 (Rules.own x).encode (Rules.opponent x).encode = true := by
        rcases x with ⟨bl, gr, tu⟩
        cases tu with
        | first => exact hl10
        | second =>
          simp only [Rules.own, Rules.opponent, live10, Bool.and_eq_true, beq_iff_eq] at hl10 ⊢
          exact ⟨⟨by rw [Nat.and_comm]; exact hl10.1.1, hl10.2⟩, hl10.1.2⟩
      have hsucc : succs10 (Rules.own x).encode (Rules.opponent x).encode =
          succs10 (if p == .first then x.black.encode else x.gray.encode)
            (if p == .first then x.gray.encode else x.black.encode) := by
        cases hp : p <;> simp [Rules.own, Rules.opponent, htp, hp]
      simp only [hl10, Bool.true_and]
      rw [← hsucc]
      apply RBaseGates.targets_any_eq10 hl
      intro pr hpr
      have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10_own x.turn hpr
      unfold safeArrival
      have hsf : (Player.second == Player.first) = false := rfl
      have hown10 : CenterWin.Owns p (decodeNext x.turn pr) = bothCenters10 pr.1 := by
        cases hp : p
        · dsimp only [CenterWin.Owns]; rw [bothCenters_eq, hb.2.2.2.2.1, htp, hp]; rfl
        · dsimp only [CenterWin.Owns]; rw [bothCenters_eq, hb.2.2.2.2.2, htp, hp]; rfl
      have htab10 : tableOf p (decodeNext x.turn pr) = table10 pr.1 := by
        rw [tableOf10_eq]
        cases hp : p
        · dsimp only [tableOf10]; rw [hb.2.2.2.2.1, htp, hp]; rfl
        · dsimp only [tableOf10]; rw [hb.2.2.2.2.2, htp, hp]; rfl
      rw [hb.2.1, hb.2.2.2.1, hown10, htab10, immediate_eq, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, htp]
      cases p <;> simp only [Player.other, beq_self_eq_true, hsf, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

private def winIn10 (p : Player) (ms : List ((Nat × Nat × Player) × (Nat × Nat × Player))) :
    Nat → Nat → Nat → Player → Bool
  | 0, _, _, _ => false
  | k + 1, bm, gm, tu =>
    if tu = p then
      closeIn10 p (k + 1) bm gm tu ||
        match replyIn10 ms bm gm tu with
        | none => false
        | some t =>
          live10 bm gm && (t.2.2 == tu.other) &&
            hasTarget10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)
              (if tu == .first then t.1 else t.2.1) (if tu == .first then t.2.1 else t.1) &&
            live10 t.1 t.2.1 && winIn10 p ms k t.1 t.2.1 t.2.2
    else
      if live10 bm gm then
        (succs10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)).all fun pr =>
          pr.2.2 &&
            winIn10 p ms k (if tu == .first then pr.1 else pr.2.1)
              (if tu == .first then pr.2.1 else pr.1) tu.other
      else true

private theorem winIn10_eq (p : Player) (ms : List (Board × Board)) :
    ∀ (k : Nat) (x : Board),
      winIn p ms k x = winIn10 p (encMoves ms) k x.black.encode x.gray.encode x.turn
  | 0, _ => rfl
  | k + 1, x => by
    unfold winIn winIn10
    by_cases htu : x.turn = p
    · simp only [htu, ↓reduceIte]
      rw [closeIn10_eq, htu]
      have hr := replyIn10_eq ms x
      rw [htu] at hr
      cases h1 : replyIn ms x with
      | none => rw [h1] at hr; simp only [Option.map_none] at hr; rw [← hr]
      | some t =>
        rw [h1] at hr; simp only [Option.map_some] at hr; rw [← hr]
        dsimp only [encBoard]
        cases hl : Rules.liveBoard x with
        | false =>
          have hl10 : live10 x.black.encode x.gray.encode = false := by rw [← liveBoard_eq]; exact hl
          simp [RSource.targets, hl, hl10]
        | true =>
          have hl10 : live10 x.black.encode x.gray.encode = true := by rw [← liveBoard_eq]; exact hl
          rw [RBaseGates.targets_contains_eq10 hl, liveBoard_eq, winIn10_eq p ms k t, hl10]
          cases hxt : x.turn <;> simp [Rules.own, Rules.opponent, ← htu, hxt]
    · simp only [htu, ↓reduceIte]
      cases hl : Rules.liveBoard x with
      | false =>
        have hl10 : live10 x.black.encode x.gray.encode = false := by rw [← liveBoard_eq]; exact hl
        simp [RSource.targets, hl, hl10]
      | true =>
        have hl10 : live10 x.black.encode x.gray.encode = true := by rw [← liveBoard_eq]; exact hl
        have hl10_own : live10 (Rules.own x).encode (Rules.opponent x).encode = true := by
          rcases x with ⟨bl, gr, tu⟩
          cases tu with
          | first => exact hl10
          | second =>
            simp only [Rules.own, Rules.opponent, live10, Bool.and_eq_true, beq_iff_eq] at hl10 ⊢
            exact ⟨⟨by rw [Nat.and_comm]; exact hl10.1.1, hl10.2⟩, hl10.1.2⟩
        simp only [hl10, ↓reduceIte]
        have hsucc : succs10 (Rules.own x).encode (Rules.opponent x).encode =
            succs10 (if x.turn == .first then x.black.encode else x.gray.encode)
              (if x.turn == .first then x.gray.encode else x.black.encode) := by
          cases hxt : x.turn <;> simp [Rules.own, Rules.opponent, hxt]
        rw [← hsucc]
        apply RBaseGates.targets_all_eq10 hl
        intro pr hpr
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10_own x.turn hpr
        rw [hb.2.1, winIn10_eq p ms k, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]

private def quietIn10 (k bm gm : Nat) (tu : Player) : Bool := winIn10 tu.other [] k bm gm tu

private theorem quietIn10_eq (k : Nat) (x : Board) :
    quietIn k x = quietIn10 k x.black.encode x.gray.encode x.turn := by
  unfold quietIn quietIn10; rw [winIn10_eq]; rfl

private def slowIn10 (bm gm : Nat) : Bool :=
  Frame4.all.any fun fr =>
    let yb := transform10 fr bm
    let yg := transform10 fr gm
    yb == 41 || (yb == 97 && yg &&& 6 == 6) || yb == 88

private theorem slowIn10_eq (x : Board) : slowIn x = slowIn10 x.black.encode x.gray.encode := by
  unfold slowIn slowIn10
  apply List.any_congr rfl
  intro fr
  have hm : cellsMask [b, c] = 6 := by decide
  have hbc : ((x.gray.transform fr).has b && (x.gray.transform fr).has c) =
      (transform10 fr x.gray.encode &&& 6 == 6) := by
    have := and_mask_eq_mask (x.gray.transform fr) [b, c]
    rw [transform_encode, hm] at this
    simpa [List.all_cons, List.all_nil, Bool.and_true] using this.symm
  dsimp only [transform]
  simp only [slowShapes, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
    Bool.and_true, Bool.or_false, RBaseGates.isWord_eq10, transform_encode, hbc, Bool.or_assoc]
  rfl

private def qStarBoards10 : List (Nat × Nat × Player) := [(532, 97, .first), (161, 28, .first), (532, 224, .first), (161, 536, .first)]
private theorem qStarBoards10_eq : encBoards qStarBoards = qStarBoards10 := by decide

private def xStarBoards10 : List (Nat × Nat × Player) := [(88, 161, .first), (104, 532, .first), (88, 161, .first), (104, 532, .first)]
private theorem xStarBoards10_eq : encBoards xStarBoards = xStarBoards10 := by decide

private def qpBoards10 : List (Nat × Nat × Player) := [(98, 532, .first), (26, 161, .first), (352, 532, .first), (280, 161, .first), (104, 532, .first), (88, 161, .first), (104, 532, .first), (88, 161, .first)]
private theorem qpBoards10_eq : encBoards qpBoards = qpBoards10 := by decide

private def tBoards10 : List (Nat × Nat × Player) := [(131, 88, .first), (518, 104, .first), (385, 88, .first), (772, 104, .first), (133, 88, .first), (517, 104, .first), (641, 88, .first), (644, 104, .first)]
private theorem tBoards10_eq : encBoards tBoards = tBoards10 := by decide

private def ebBoards10 : List (Nat × Nat × Player) := [(328, 131, .first), (328, 518, .first), (74, 385, .first), (74, 772, .first), (74, 133, .first), (74, 517, .first), (328, 641, .first), (328, 644, .first), (328, 133, .first), (328, 517, .first), (74, 641, .first), (74, 644, .first)]
private theorem ebBoards10_eq : encBoards ebBoards = ebBoards10 := by decide

private def bxSeven10 : List (Nat × Nat × Player) := [(145, 76, .first), (548, 73, .first), (145, 584, .first), (548, 200, .first), (145, 524, .first), (548, 193, .first), (145, 524, .first), (548, 193, .first), (145, 580, .first), (548, 137, .first), (145, 580, .first), (548, 137, .first)]
private theorem bxSeven10_eq : encBoards bxSeven = bxSeven10 := by decide

private def aehCfj10 : List (Nat × Nat × Player) := [(145, 548, .first), (548, 145, .first), (145, 548, .first), (548, 145, .first)]
private theorem aehCfj10_eq : encBoards (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first) = aehCfj10 := by decide

private def hwTable10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((273, 548, .first), (145, 548, .second)), ((292, 145, .first), (548, 145, .second)), ((146, 548, .first), (145, 548, .second)), ((546, 145, .first), (548, 145, .second)), ((548, 25, .first), (38, 25, .second)), ((145, 100, .first), (19, 100, .second)), ((548, 152, .first), (800, 152, .second)), ((145, 608, .first), (400, 608, .second)), ((548, 137, .first), (532, 137, .second)), ((145, 580, .first), (161, 580, .second)), ((548, 137, .first), (532, 137, .second)), ((145, 580, .first), (161, 580, .second)), ((548, 152, .first), (800, 152, .second)), ((145, 608, .first), (400, 608, .second)), ((548, 25, .first), (38, 25, .second)), ((145, 100, .first), (19, 100, .second)), ((608, 28, .first), (98, 28, .second)), ((152, 97, .first), (26, 97, .second)), ((100, 536, .first), (352, 536, .second)), ((25, 224, .first), (280, 224, .second)), ((88, 289, .first), (536, 289, .second)), ((104, 276, .first), (224, 276, .second)), ((88, 162, .first), (28, 162, .second)), ((104, 530, .first), (97, 530, .second)), ((88, 162, .first), (28, 162, .second)), ((104, 530, .first), (97, 530, .second)), ((88, 289, .first), (536, 289, .second)), ((104, 276, .first), (224, 276, .second))]
private theorem hwTable10_eq : encMoves hwTable = hwTable10 := by decide

private def bypassMoves10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((131, 328, .second), (131, 336, .first)), ((518, 328, .second), (518, 296, .first)), ((385, 74, .second), (385, 82, .first)), ((772, 74, .second), (772, 42, .first)), ((133, 74, .second), (133, 82, .first)), ((517, 74, .second), (517, 42, .first)), ((641, 328, .second), (641, 336, .first)), ((644, 328, .second), (644, 296, .first)), ((133, 328, .second), (133, 336, .first)), ((517, 328, .second), (517, 296, .first)), ((641, 74, .second), (641, 82, .first)), ((644, 74, .second), (644, 42, .first))]
private theorem bypassMoves10_eq : encMoves bypassMoves = bypassMoves10 := by decide

private def qpPairs10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((98, 532, .first), (97, 532, .second)), ((26, 161, .first), (28, 161, .second)), ((352, 532, .first), (224, 532, .second)), ((280, 161, .first), (536, 161, .second)), ((104, 532, .first), (97, 532, .second)), ((88, 161, .first), (28, 161, .second)), ((104, 532, .first), (224, 532, .second)), ((88, 161, .first), (536, 161, .second))]
private theorem qpPairs10_eq : encMoves (pairsIn qpRows) = qpPairs10 := by decide

private def nxPairs10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((88, 131, .second), (88, 161, .first)), ((104, 518, .second), (104, 532, .first)), ((88, 385, .second), (88, 161, .first)), ((104, 772, .second), (104, 532, .first)), ((88, 133, .second), (88, 161, .first)), ((104, 517, .second), (104, 532, .first)), ((88, 641, .second), (88, 161, .first)), ((104, 644, .second), (104, 532, .first)), ((88, 385, .second), (88, 161, .first)), ((104, 772, .second), (104, 532, .first)), ((88, 131, .second), (88, 161, .first)), ((104, 518, .second), (104, 532, .first)), ((88, 641, .second), (88, 161, .first)), ((104, 644, .second), (104, 532, .first)), ((88, 133, .second), (88, 161, .first)), ((104, 517, .second), (104, 532, .first))]
private theorem nxPairs10_eq : encMoves (pairsIn nxRows) = nxPairs10 := by decide

private def ebPairs10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((131, 328, .second), (131, 88, .first)), ((518, 328, .second), (518, 104, .first)), ((385, 74, .second), (385, 88, .first)), ((772, 74, .second), (772, 104, .first)), ((133, 74, .second), (133, 88, .first)), ((517, 74, .second), (517, 104, .first)), ((641, 328, .second), (641, 88, .first)), ((644, 328, .second), (644, 104, .first)), ((133, 328, .second), (133, 88, .first)), ((517, 328, .second), (517, 104, .first)), ((641, 74, .second), (641, 88, .first)), ((644, 74, .second), (644, 104, .first))]
private theorem ebPairs10_eq : encMoves (pairsIn ebRows) = ebPairs10 := by decide

private def smallQ10 : List ((Nat × Nat × Player) × Nat) := [((161, 580, .second), 6), ((19, 100, .second), 2), ((400, 608, .second), 2), ((289, 76, .second), 6), ((289, 524, .second), 6), ((22, 769, .second), 8), ((146, 776, .first), 2)]
private theorem smallQ10_eq : smallQ.map (fun r => (encBoard r.1, r.2)) = smallQ10 := by decide

private def sdArrivals10 : List ((Nat × Nat × Player) × Nat) := [((25, 38, .first), 2), ((100, 19, .first), 2), ((152, 800, .first), 2), ((608, 400, .first), 2), ((137, 532, .first), 6), ((580, 161, .first), 6), ((137, 532, .first), 6), ((580, 161, .first), 6), ((152, 800, .first), 2), ((608, 400, .first), 2), ((25, 38, .first), 2), ((100, 19, .first), 2), ((28, 98, .first), 8), ((97, 26, .first), 8), ((536, 352, .first), 8), ((224, 280, .first), 8), ((289, 536, .first), 8), ((276, 224, .first), 8), ((162, 28, .first), 8), ((530, 97, .first), 8), ((162, 28, .first), 8), ((530, 97, .first), 8), ((289, 536, .first), 8), ((276, 224, .first), 8)]
private theorem sdArrivals10_eq :
    ((sdRows.zip sdQ).flatMap fun r => Frame4.all.map fun fr => (encBoard (sdArrival r.1 fr), r.2)) =
      sdArrivals10 := by decide

private def isN10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .first && kindOf10 bm gm == .N

private theorem isN10_eq (x : Board) : isN x = isN10 x.black.encode x.gray.encode x.turn := by
  unfold isN isN10; rw [liveBoard_eq, kindOf10_eq]

private def slowOk10 (bm gm : Nat) : Bool :=
  !(live10 bm gm && oneCenter10 bm && closeIn10 .first 9 bm gm .first && !closeIn10 .first 7 bm gm .first) ||
    (slowIn10 bm gm && !(gm &&& 16 != 0) && !(gm &&& 32 != 0))

private def q8Ok10 (bm gm : Nat) : Bool :=
  !isS10 bm gm .first || !quiet10 bm gm .first || qStarBoards10.contains (bm, gm, .first) || quietIn10 8 bm gm .first

private def wqOk10 (bm gm : Nat) : Bool :=
  !isS10 bm gm .first || ((succs10 bm gm).all fun pr => !qStarBoards10.contains (pr.2.1, pr.1, .first)) ||
    (qpBoards10.contains (bm, gm, .first) && (imm10 bm gm || xStarBoards10.contains (bm, gm, .first)))

private def nxOk10 (bm gm : Nat) : Bool :=
  !isN10 bm gm .first || ((succs10 bm gm).all fun pr => !xStarBoards10.contains (pr.2.1, pr.1, .first)) ||
    tBoards10.contains (bm, gm, .first)

private def ebOk10 (bm gm : Nat) : Bool :=
  !isE10 bm gm .first || ((succs10 bm gm).all fun pr => !tBoards10.contains (pr.2.1, pr.1, .first)) ||
    ebBoards10.contains (bm, gm, .first)

private def upAll10 (bm gm : Nat) : Bool :=
  slowOk10 bm gm && q8Ok10 bm gm && wqOk10 bm gm && nxOk10 bm gm && ebOk10 bm gm

private theorem upAll10_first_eq (bl gr : CellSet) :
    upAll ⟨bl, gr, .first⟩ = upAll10 bl.encode gr.encode := by
  unfold upAll upAll10
  have h1 : slowOk ⟨bl, gr, .first⟩ = slowOk10 bl.encode gr.encode := by
    unfold slowOk slowOk10
    have hge : gr.has e = (gr.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq gr e
    have hgf : gr.has f = (gr.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq gr f
    rw [liveBoard_eq, oneCenter_eq, closeIn10_eq, closeIn10_eq, slowIn10_eq, hge, hgf]
    simp
  have h2 : q8Ok ⟨bl, gr, .first⟩ = q8Ok10 bl.encode gr.encode := by
    unfold q8Ok q8Ok10
    rw [isS10_eq, quiet10_eq, contains_encBoards, qStarBoards10_eq, quietIn10_eq]; rfl
  have hswapAll : ∀ (bs : List Board) (bs10 : List (Nat × Nat × Player)),
      encBoards bs = bs10 → Rules.liveBoard ⟨bl, gr, .first⟩ = true →
      (RSource.targets ⟨bl, gr, .first⟩).all (fun t => !bs.contains t.swapColors) =
      (succs10 bl.encode gr.encode).all (fun pr => !bs10.contains (pr.2.1, pr.1, .first)) := by
    intro bs bs10 hbs hl
    have hl10 : live10 bl.encode gr.encode = true := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
    apply RBaseGates.targets_all_eq10 hl
    intro pr hpr
    have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 .first hpr
    rw [contains_encBoards, hbs]
    simp only [encBoard, Board.swapColors, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, Player.other, beq_self_eq_true, ↓reduceIte]
  have h3 : wqOk ⟨bl, gr, .first⟩ = wqOk10 bl.encode gr.encode := by
    unfold wqOk wqOk10
    rw [isS10_eq]
    cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
    | false =>
      have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      simp [isS10, hl10]
    | true =>
      rw [hswapAll qStarBoards qStarBoards10 qStarBoards10_eq hl,
          contains_encBoards, qpBoards10_eq, immediate_first_eq, contains_encBoards, xStarBoards10_eq]; rfl
  have h4 : nxOk ⟨bl, gr, .first⟩ = nxOk10 bl.encode gr.encode := by
    unfold nxOk nxOk10
    rw [isN10_eq]
    cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
    | false =>
      have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      simp [isN10, hl10]
    | true =>
      rw [hswapAll xStarBoards xStarBoards10 xStarBoards10_eq hl, contains_encBoards, tBoards10_eq]; rfl
  have h5 : ebOk ⟨bl, gr, .first⟩ = ebOk10 bl.encode gr.encode := by
    unfold ebOk ebOk10
    rw [isE10_eq]
    cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
    | false =>
      have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      simp [isE10, hl10]
    | true =>
      rw [hswapAll tBoards tBoards10 tBoards10_eq hl, contains_encBoards, ebBoards10_eq]; rfl
  rw [h1, h2, h3, h4, h5]

private theorem upAll_second_true (bl gr : CellSet) : upAll ⟨bl, gr, .second⟩ = true := by
  simp [upAll, slowOk, q8Ok, wqOk, nxOk, ebOk, isS, isN, isE]

private theorem rowAll_upAll_ofList (xs : List Cell10) :
    RBaseGates.rowAll upAll (CellSet.ofList xs) =
      tripleMasks.all (fun gm => upAll10 (cellsMask xs) gm) :=
  RBaseGates.rowAll_first_ofList_eq10 upAll upAll10 upAll10_first_eq upAll_second_true xs

private theorem small_q_check_eq10 :
    smallQ.all (fun r => Rules.liveBoard r.1 && quiet r.1 && quietIn r.2 r.1) =
      smallQ10.all (fun r => live10 r.1.1 r.1.2.1 && quiet10 r.1.1 r.1.2.1 r.1.2.2 &&
        quietIn10 r.2 r.1.1 r.1.2.1 r.1.2.2) := by
  rw [← smallQ10_eq, List.all_map]
  apply List.all_congr rfl
  intro r; rw [liveBoard_eq, quiet10_eq, quietIn10_eq]; rfl

private theorem qstar_check_eq10 :
    qStarBoards.all (fun x => isS x && quiet x && quietIn 10 x && !quietIn 9 x) =
      qStarBoards10.all (fun x => isS10 x.1 x.2.1 x.2.2 && quiet10 x.1 x.2.1 x.2.2 &&
        quietIn10 10 x.1 x.2.1 x.2.2 && !quietIn10 9 x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => isS10 x.1 x.2.1 x.2.2 && quiet10 x.1 x.2.1 x.2.2 &&
        quietIn10 10 x.1 x.2.1 x.2.2 && !quietIn10 9 x.1 x.2.1 x.2.2), qStarBoards10_eq]
  intro x; rw [isS10_eq, quiet10_eq, quietIn10_eq, quietIn10_eq]; rfl

private theorem bx_within_check_eq10 :
    (bxWins.all (fun x => Rules.liveBoard x && winIn .first bxMoves 9 x) &&
      bx7Boards.all (fun x => Rules.liveBoard x && winIn .second [] 2 x) &&
      bxSeven.all (fun x => bxWins.contains x && winIn .first bxMoves 7 x)) =
    (bxWins10.all (fun x => live10 x.1 x.2.1 && winIn10 .first bxMoves10 9 x.1 x.2.1 x.2.2) &&
      bx7Boards10.all (fun x => live10 x.1 x.2.1 && winIn10 .second [] 2 x.1 x.2.1 x.2.2) &&
      bxSeven10.all (fun x => bxWins10.contains x && winIn10 .first bxMoves10 7 x.1 x.2.1 x.2.2)) := by
  have h1 : bxWins.all (fun x => Rules.liveBoard x && winIn .first bxMoves 9 x) =
      bxWins10.all (fun x => live10 x.1 x.2.1 && winIn10 .first bxMoves10 9 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winIn10 .first bxMoves10 9 x.1 x.2.1 x.2.2), bxWins10_eq]
    intro x; rw [liveBoard_eq, winIn10_eq, bxMoves10_eq]; rfl
  have h2 : bx7Boards.all (fun x => Rules.liveBoard x && winIn .second [] 2 x) =
      bx7Boards10.all (fun x => live10 x.1 x.2.1 && winIn10 .second [] 2 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winIn10 .second [] 2 x.1 x.2.1 x.2.2), bx7Boards10_eq]
    intro x; rw [liveBoard_eq, winIn10_eq]; rfl
  have h3 : bxSeven.all (fun x => bxWins.contains x && winIn .first bxMoves 7 x) =
      bxSeven10.all (fun x => bxWins10.contains x && winIn10 .first bxMoves10 7 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => bxWins10.contains x && winIn10 .first bxMoves10 7 x.1 x.2.1 x.2.2), bxSeven10_eq]
    intro x; rw [contains_encBoards, bxWins10_eq, winIn10_eq, bxMoves10_eq]; rfl
  rw [h1, h2, h3]

private theorem sd_q_check_eq10 :
    ((sdRows.zip sdQ).all fun r => Frame4.all.all fun fr =>
      Rules.liveBoard (sdArrival r.1 fr) && quiet (sdArrival r.1 fr) && quietIn r.2 (sdArrival r.1 fr)) =
    sdArrivals10.all (fun r => live10 r.1.1 r.1.2.1 && quiet10 r.1.1 r.1.2.1 r.1.2.2 &&
      quietIn10 r.2 r.1.1 r.1.2.1 r.1.2.2) := by
  rw [← sdArrivals10_eq]
  have hfm : ∀ (l : List ((List Cell10 × List Cell10 × List Cell10) × Nat)),
      (l.flatMap fun r => Frame4.all.map fun fr => (encBoard (sdArrival r.1 fr), r.2)).all
        (fun r => live10 r.1.1 r.1.2.1 && quiet10 r.1.1 r.1.2.1 r.1.2.2 && quietIn10 r.2 r.1.1 r.1.2.1 r.1.2.2) =
      l.all (fun r => Frame4.all.all fun fr =>
        Rules.liveBoard (sdArrival r.1 fr) && quiet (sdArrival r.1 fr) && quietIn r.2 (sdArrival r.1 fr)) := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.all_append, List.all_cons, List.all_map, ih]
      congr 1
      apply List.all_congr rfl
      intro fr
      dsimp only [Function.comp_apply, encBoard]
      rw [liveBoard_eq, quiet10_eq, quietIn10_eq]
  exact (hfm (sdRows.zip sdQ)).symm

private theorem hl_within_check_eq10 :
    (hlBoards.all (fun x => Rules.liveBoard x && winIn .second sdGray 10 x) &&
      (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).all (fun x =>
        hlBoards.contains x && winIn .second sdGray 8 x)) =
    (hlBoards10.all (fun x => live10 x.1 x.2.1 && winIn10 .second sdGray10 10 x.1 x.2.1 x.2.2) &&
      aehCfj10.all (fun x => hlBoards10.contains x && winIn10 .second sdGray10 8 x.1 x.2.1 x.2.2)) := by
  have h1 : hlBoards.all (fun x => Rules.liveBoard x && winIn .second sdGray 10 x) =
      hlBoards10.all (fun x => live10 x.1 x.2.1 && winIn10 .second sdGray10 10 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winIn10 .second sdGray10 10 x.1 x.2.1 x.2.2), hlBoards10_eq]
    intro x; rw [liveBoard_eq, winIn10_eq, sdGray10_eq]; rfl
  have h2 : (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).all (fun x =>
        hlBoards.contains x && winIn .second sdGray 8 x) =
      aehCfj10.all (fun x => hlBoards10.contains x && winIn10 .second sdGray10 8 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => hlBoards10.contains x && winIn10 .second sdGray10 8 x.1 x.2.1 x.2.2), aehCfj10_eq]
    intro x; rw [contains_encBoards, hlBoards10_eq, winIn10_eq, sdGray10_eq]; rfl
  rw [h1, h2]

private theorem hw_within_check_eq10 :
    hwBoards.all (fun x => Rules.liveBoard x && winIn .first hwTable 9 x) =
      hwBoards10.all (fun x => live10 x.1 x.2.1 && winIn10 .first hwTable10 9 x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winIn10 .first hwTable10 9 x.1 x.2.1 x.2.2), hwBoards10_eq]
  intro x; rw [liveBoard_eq, winIn10_eq, hwTable10_eq]; rfl

private theorem contains_target10_pair (m : Board × Board) :
    (RSource.targets m.1).contains m.2 =
      (live10 m.1.black.encode m.1.gray.encode && (m.2.turn == m.1.turn.other) &&
        hasTarget10 (if m.1.turn == .first then m.1.black.encode else m.1.gray.encode)
          (if m.1.turn == .first then m.1.gray.encode else m.1.black.encode)
          (if m.1.turn == .first then m.2.black.encode else m.2.gray.encode)
          (if m.1.turn == .first then m.2.gray.encode else m.2.black.encode)) := by
  cases hl : Rules.liveBoard m.1 with
  | false =>
    have hl10 : live10 m.1.black.encode m.1.gray.encode = false := by rw [← liveBoard_eq]; exact hl
    simp [RSource.targets, hl, hl10]
  | true =>
    have hl10 : live10 m.1.black.encode m.1.gray.encode = true := by rw [← liveBoard_eq]; exact hl
    rw [RBaseGates.targets_contains_eq10 hl, hl10]
    cases ht : m.1.turn <;> simp [Rules.own, Rules.opponent, ht]

private theorem qp_check_eq10 :
    ((pairsIn qpRows).all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 &&
        qStarBoards.contains m.2.swapColors) &&
      (pairsIn (qpRows.take 1)).all (fun m => RMemory.immediate m.1) &&
      (pairsIn (qpRows.drop 1)).all (fun m => xStarBoards.contains m.1) &&
      xStarBoards.all (fun x => isS x && qpBoards.contains x)) =
    (qpPairs10.all (fun m => isS10 m.1.1 m.1.2.1 m.1.2.2 &&
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        qStarBoards10.contains (m.2.2.1, m.2.1, m.2.2.2.other)) &&
      (pairsIn (qpRows.take 1)).all (fun m => RMemory.immediate m.1) &&
      (pairsIn (qpRows.drop 1)).all (fun m => xStarBoards.contains m.1) &&
      xStarBoards.all (fun x => isS x && qpBoards.contains x)) := by
  have h1 : (pairsIn qpRows).all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 &&
        qStarBoards.contains m.2.swapColors) =
      qpPairs10.all (fun m => isS10 m.1.1 m.1.2.1 m.1.2.2 &&
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        qStarBoards10.contains (m.2.2.1, m.2.1, m.2.2.2.other)) := by
    rw [← qpPairs10_eq, encMoves, List.all_map]
    apply List.all_congr rfl
    intro m
    dsimp only [Function.comp_apply, encBoard]
    rw [isS10_eq, contains_target10_pair, contains_encBoards qStarBoards, qStarBoards10_eq]
    rfl
  rw [h1]

private theorem nx_check_eq10 :
    ((pairsIn nxRows).all (fun m => (RSource.targets m.1).contains m.2 &&
        xStarBoards.contains m.2 && tBoards.contains m.1.swapColors) &&
      tBoards.all (fun x => isN x && (pairsIn nxRows).any fun m => m.1.swapColors == x)) =
    (nxPairs10.all (fun m =>
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        xStarBoards10.contains m.2 && tBoards10.contains (m.1.2.1, m.1.1, m.1.2.2.other)) &&
      tBoards.all (fun x => isN x && (pairsIn nxRows).any fun m => m.1.swapColors == x)) := by
  have h1 : (pairsIn nxRows).all (fun m => (RSource.targets m.1).contains m.2 &&
        xStarBoards.contains m.2 && tBoards.contains m.1.swapColors) =
      nxPairs10.all (fun m =>
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        xStarBoards10.contains m.2 && tBoards10.contains (m.1.2.1, m.1.1, m.1.2.2.other)) := by
    rw [← nxPairs10_eq, encMoves, List.all_map]
    apply List.all_congr rfl
    intro m
    dsimp only [Function.comp_apply, encBoard]
    rw [contains_target10_pair, contains_encBoards xStarBoards, xStarBoards10_eq, contains_encBoards tBoards, tBoards10_eq]
    rfl
  rw [h1]

private theorem eb_check_eq10 :
    ((pairsIn ebRows).all (fun m => (RSource.targets m.1).contains m.2 && tBoards.contains m.2) &&
      ebBoards.all (fun x => isE x && winIn .second bypassMoves 11 x.swapColors)) =
    (ebPairs10.all (fun m =>
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        tBoards10.contains m.2) &&
      ebBoards10.all (fun x => isE10 x.1 x.2.1 x.2.2 &&
        winIn10 .second bypassMoves10 11 x.2.1 x.1 x.2.2.other)) := by
  have h1 : (pairsIn ebRows).all (fun m => (RSource.targets m.1).contains m.2 && tBoards.contains m.2) =
      ebPairs10.all (fun m =>
        (live10 m.1.1 m.1.2.1 && (m.2.2.2 == m.1.2.2.other) &&
          hasTarget10 (if m.1.2.2 == .first then m.1.1 else m.1.2.1)
            (if m.1.2.2 == .first then m.1.2.1 else m.1.1)
            (if m.1.2.2 == .first then m.2.1 else m.2.2.1)
            (if m.1.2.2 == .first then m.2.2.1 else m.2.1)) &&
        tBoards10.contains m.2) := by
    rw [← ebPairs10_eq, encMoves, List.all_map]
    apply List.all_congr rfl
    intro m
    dsimp only [Function.comp_apply, encBoard]
    rw [contains_target10_pair, contains_encBoards tBoards, tBoards10_eq]; rfl
  have h2 : ebBoards.all (fun x => isE x && winIn .second bypassMoves 11 x.swapColors) =
      ebBoards10.all (fun x => isE10 x.1 x.2.1 x.2.2 &&
        winIn10 .second bypassMoves10 11 x.2.1 x.1 x.2.2.other) := by
    rw [all_encBoards _ _ (fun x => isE10 x.1 x.2.1 x.2.2 &&
        winIn10 .second bypassMoves10 11 x.2.1 x.1 x.2.2.other), ebBoards10_eq]
    intro x
    rw [isE10_eq, winIn10_eq, bypassMoves10_eq]; rfl
  rw [h1, h2]

private theorem targets_length_eq10 {x : Board} (hlive : Rules.liveBoard x = true) :
    (RSource.targets x).length =
      (dedupSuccs10 (Rules.own x).encode (Rules.opponent x).encode).length := by
  unfold RSource.targets
  rw [dite_eq_left hlive, successors_map_val_eraseDups ⟨x, by simp only [Rules.validBoard, hlive, Bool.true_or]⟩ hlive,
    List.length_map]

private def qeOk10 (r : List Cell10 × List Cell10 × List (List Cell10 × Bool)) (fr : Frame4) : Bool :=
  let xb := transform10 fr (cellsMask r.1)
  let xg := transform10 fr (cellsMask r.2.1)
  live10 xb xg && !imm10 xb xg && (dedupSuccs10 xb xg).length == r.2.2.length &&
    r.2.2.all fun m =>
      let yb := transform10 fr (cellsMask m.1)
      hasTarget10 xb xg yb xg && live10 yb xg &&
        ((r.2.2.filter fun m' => m'.1 == m.1).length == 1) &&
        (if m.2 then imm10 xg yb else !imm10 xg yb && entry10 .second yb xg .second)

private theorem qeOk10_eq (r : List Cell10 × List Cell10 × List (List Cell10 × Bool)) (fr : Frame4) :
    qeOk r fr = qeOk10 r fr := by
  unfold qeOk qeOk10
  dsimp only
  have hxb : (transform fr (board r.1 r.2.1 .first)).black.encode = transform10 fr (cellsMask r.1) := by
    simp [transform, board, transform_encode, encode_ofList]
  have hxg : (transform fr (board r.1 r.2.1 .first)).gray.encode = transform10 fr (cellsMask r.2.1) := by
    simp [transform, board, transform_encode, encode_ofList]
  have hxt : (transform fr (board r.1 r.2.1 .first)).turn = .first := rfl
  rw [liveBoard_eq, hxb, hxg]
  cases hl : live10 (transform10 fr (cellsMask r.1)) (transform10 fr (cellsMask r.2.1)) with
  | false => simp
  | true =>
    have hlive : Rules.liveBoard (transform fr (board r.1 r.2.1 .first)) = true := by
      rw [liveBoard_eq, hxb, hxg]; exact hl
    have him : RMemory.immediate (transform fr (board r.1 r.2.1 .first)) =
        imm10 (transform10 fr (cellsMask r.1)) (transform10 fr (cellsMask r.2.1)) := by
      rw [immediate_eq, hxt, hxb, hxg]; rfl
    have hlen : (RSource.targets (transform fr (board r.1 r.2.1 .first))).length =
        (dedupSuccs10 (transform10 fr (cellsMask r.1)) (transform10 fr (cellsMask r.2.1))).length := by
      rw [targets_length_eq10 hlive]
      simp [Rules.own, Rules.opponent, hxt, hxb, hxg]
    simp only [Bool.true_and, him, hlen]
    congr 1
    apply List.all_congr rfl
    intro m
    have hyb : (transform fr (board m.1 r.2.1 .second)).black.encode = transform10 fr (cellsMask m.1) := by
      simp [transform, board, transform_encode, encode_ofList]
    have hyg : (transform fr (board m.1 r.2.1 .second)).gray.encode = transform10 fr (cellsMask r.2.1) := by
      simp [transform, board, transform_encode, encode_ofList]
    have hyt : (transform fr (board m.1 r.2.1 .second)).turn = .second := rfl
    rw [RBaseGates.targets_contains_eq10 hlive, liveBoard_eq, immediate_eq, entry10_eq,
      hyb, hyg, hyt]
    simp [Rules.own, Rules.opponent, Player.other, hxt, hxb, hxg]

private theorem qe_check_eq10 :
    qeRows.all (fun r => Frame4.all.all (qeOk r)) =
      qeRows.all (fun r => Frame4.all.all (qeOk10 r)) := by
  apply List.all_congr rfl
  intro r
  apply List.all_congr rfl
  intro fr
  exact qeOk10_eq r fr

end Fast10Bridge

set_option maxRecDepth 100000 in
theorem k_abc : RBaseGates.rowAll upAll (CellSet.ofList [a,b,c]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abd : RBaseGates.rowAll upAll (CellSet.ofList [a,b,d]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abe : RBaseGates.rowAll upAll (CellSet.ofList [a,b,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abf : RBaseGates.rowAll upAll (CellSet.ofList [a,b,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abg : RBaseGates.rowAll upAll (CellSet.ofList [a,b,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abh : RBaseGates.rowAll upAll (CellSet.ofList [a,b,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abi : RBaseGates.rowAll upAll (CellSet.ofList [a,b,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abj : RBaseGates.rowAll upAll (CellSet.ofList [a,b,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acd : RBaseGates.rowAll upAll (CellSet.ofList [a,c,d]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ace : RBaseGates.rowAll upAll (CellSet.ofList [a,c,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acf : RBaseGates.rowAll upAll (CellSet.ofList [a,c,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acg : RBaseGates.rowAll upAll (CellSet.ofList [a,c,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ach : RBaseGates.rowAll upAll (CellSet.ofList [a,c,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aci : RBaseGates.rowAll upAll (CellSet.ofList [a,c,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acj : RBaseGates.rowAll upAll (CellSet.ofList [a,c,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ade : RBaseGates.rowAll upAll (CellSet.ofList [a,d,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adf : RBaseGates.rowAll upAll (CellSet.ofList [a,d,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adg : RBaseGates.rowAll upAll (CellSet.ofList [a,d,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adh : RBaseGates.rowAll upAll (CellSet.ofList [a,d,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adi : RBaseGates.rowAll upAll (CellSet.ofList [a,d,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adj : RBaseGates.rowAll upAll (CellSet.ofList [a,d,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aef : RBaseGates.rowAll upAll (CellSet.ofList [a,e,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeg : RBaseGates.rowAll upAll (CellSet.ofList [a,e,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeh : RBaseGates.rowAll upAll (CellSet.ofList [a,e,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aei : RBaseGates.rowAll upAll (CellSet.ofList [a,e,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aej : RBaseGates.rowAll upAll (CellSet.ofList [a,e,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afg : RBaseGates.rowAll upAll (CellSet.ofList [a,f,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afh : RBaseGates.rowAll upAll (CellSet.ofList [a,f,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afi : RBaseGates.rowAll upAll (CellSet.ofList [a,f,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afj : RBaseGates.rowAll upAll (CellSet.ofList [a,f,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agh : RBaseGates.rowAll upAll (CellSet.ofList [a,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agi : RBaseGates.rowAll upAll (CellSet.ofList [a,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agj : RBaseGates.rowAll upAll (CellSet.ofList [a,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahi : RBaseGates.rowAll upAll (CellSet.ofList [a,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahj : RBaseGates.rowAll upAll (CellSet.ofList [a,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aij : RBaseGates.rowAll upAll (CellSet.ofList [a,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcd : RBaseGates.rowAll upAll (CellSet.ofList [b,c,d]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bce : RBaseGates.rowAll upAll (CellSet.ofList [b,c,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcf : RBaseGates.rowAll upAll (CellSet.ofList [b,c,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcg : RBaseGates.rowAll upAll (CellSet.ofList [b,c,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bch : RBaseGates.rowAll upAll (CellSet.ofList [b,c,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bci : RBaseGates.rowAll upAll (CellSet.ofList [b,c,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcj : RBaseGates.rowAll upAll (CellSet.ofList [b,c,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bde : RBaseGates.rowAll upAll (CellSet.ofList [b,d,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdf : RBaseGates.rowAll upAll (CellSet.ofList [b,d,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdg : RBaseGates.rowAll upAll (CellSet.ofList [b,d,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdh : RBaseGates.rowAll upAll (CellSet.ofList [b,d,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdi : RBaseGates.rowAll upAll (CellSet.ofList [b,d,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdj : RBaseGates.rowAll upAll (CellSet.ofList [b,d,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bef : RBaseGates.rowAll upAll (CellSet.ofList [b,e,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beg : RBaseGates.rowAll upAll (CellSet.ofList [b,e,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beh : RBaseGates.rowAll upAll (CellSet.ofList [b,e,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bei : RBaseGates.rowAll upAll (CellSet.ofList [b,e,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bej : RBaseGates.rowAll upAll (CellSet.ofList [b,e,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfg : RBaseGates.rowAll upAll (CellSet.ofList [b,f,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfh : RBaseGates.rowAll upAll (CellSet.ofList [b,f,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfi : RBaseGates.rowAll upAll (CellSet.ofList [b,f,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfj : RBaseGates.rowAll upAll (CellSet.ofList [b,f,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgh : RBaseGates.rowAll upAll (CellSet.ofList [b,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgi : RBaseGates.rowAll upAll (CellSet.ofList [b,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgj : RBaseGates.rowAll upAll (CellSet.ofList [b,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhi : RBaseGates.rowAll upAll (CellSet.ofList [b,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhj : RBaseGates.rowAll upAll (CellSet.ofList [b,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bij : RBaseGates.rowAll upAll (CellSet.ofList [b,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cde : RBaseGates.rowAll upAll (CellSet.ofList [c,d,e]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdf : RBaseGates.rowAll upAll (CellSet.ofList [c,d,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdg : RBaseGates.rowAll upAll (CellSet.ofList [c,d,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdh : RBaseGates.rowAll upAll (CellSet.ofList [c,d,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdi : RBaseGates.rowAll upAll (CellSet.ofList [c,d,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdj : RBaseGates.rowAll upAll (CellSet.ofList [c,d,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cef : RBaseGates.rowAll upAll (CellSet.ofList [c,e,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceg : RBaseGates.rowAll upAll (CellSet.ofList [c,e,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceh : RBaseGates.rowAll upAll (CellSet.ofList [c,e,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cei : RBaseGates.rowAll upAll (CellSet.ofList [c,e,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cej : RBaseGates.rowAll upAll (CellSet.ofList [c,e,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfg : RBaseGates.rowAll upAll (CellSet.ofList [c,f,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfh : RBaseGates.rowAll upAll (CellSet.ofList [c,f,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfi : RBaseGates.rowAll upAll (CellSet.ofList [c,f,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfj : RBaseGates.rowAll upAll (CellSet.ofList [c,f,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgh : RBaseGates.rowAll upAll (CellSet.ofList [c,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgi : RBaseGates.rowAll upAll (CellSet.ofList [c,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgj : RBaseGates.rowAll upAll (CellSet.ofList [c,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chi : RBaseGates.rowAll upAll (CellSet.ofList [c,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chj : RBaseGates.rowAll upAll (CellSet.ofList [c,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cij : RBaseGates.rowAll upAll (CellSet.ofList [c,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_def : RBaseGates.rowAll upAll (CellSet.ofList [d,e,f]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deg : RBaseGates.rowAll upAll (CellSet.ofList [d,e,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deh : RBaseGates.rowAll upAll (CellSet.ofList [d,e,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dei : RBaseGates.rowAll upAll (CellSet.ofList [d,e,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dej : RBaseGates.rowAll upAll (CellSet.ofList [d,e,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfg : RBaseGates.rowAll upAll (CellSet.ofList [d,f,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfh : RBaseGates.rowAll upAll (CellSet.ofList [d,f,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfi : RBaseGates.rowAll upAll (CellSet.ofList [d,f,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfj : RBaseGates.rowAll upAll (CellSet.ofList [d,f,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgh : RBaseGates.rowAll upAll (CellSet.ofList [d,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgi : RBaseGates.rowAll upAll (CellSet.ofList [d,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgj : RBaseGates.rowAll upAll (CellSet.ofList [d,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhi : RBaseGates.rowAll upAll (CellSet.ofList [d,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhj : RBaseGates.rowAll upAll (CellSet.ofList [d,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dij : RBaseGates.rowAll upAll (CellSet.ofList [d,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efg : RBaseGates.rowAll upAll (CellSet.ofList [e,f,g]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efh : RBaseGates.rowAll upAll (CellSet.ofList [e,f,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efi : RBaseGates.rowAll upAll (CellSet.ofList [e,f,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efj : RBaseGates.rowAll upAll (CellSet.ofList [e,f,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egh : RBaseGates.rowAll upAll (CellSet.ofList [e,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egi : RBaseGates.rowAll upAll (CellSet.ofList [e,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egj : RBaseGates.rowAll upAll (CellSet.ofList [e,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehi : RBaseGates.rowAll upAll (CellSet.ofList [e,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehj : RBaseGates.rowAll upAll (CellSet.ofList [e,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_eij : RBaseGates.rowAll upAll (CellSet.ofList [e,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgh : RBaseGates.rowAll upAll (CellSet.ofList [f,g,h]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgi : RBaseGates.rowAll upAll (CellSet.ofList [f,g,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgj : RBaseGates.rowAll upAll (CellSet.ofList [f,g,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhi : RBaseGates.rowAll upAll (CellSet.ofList [f,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhj : RBaseGates.rowAll upAll (CellSet.ofList [f,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fij : RBaseGates.rowAll upAll (CellSet.ofList [f,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghi : RBaseGates.rowAll upAll (CellSet.ofList [g,h,i]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghj : RBaseGates.rowAll upAll (CellSet.ofList [g,h,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_gij : RBaseGates.rowAll upAll (CellSet.ofList [g,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_hij : RBaseGates.rowAll upAll (CellSet.ofList [h,i,j]) = true := by rw [rowAll_upAll_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem check_all : RBaseGates.everyBoard upAll = true := by
  show XFoundation.triples.all (RBaseGates.rowAll upAll) = true
  rw [XFoundation.triples, RBaseGates.tripleWords_eq]
  simp only [RBaseGates.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    k_abc, k_abd, k_abe, k_abf, k_abg, k_abh, k_abi, k_abj, k_acd, k_ace, k_acf, k_acg, k_ach, k_aci, k_acj, k_ade, k_adf, k_adg, k_adh, k_adi, k_adj, k_aef, k_aeg, k_aeh, k_aei, k_aej, k_afg, k_afh, k_afi, k_afj, k_agh, k_agi, k_agj, k_ahi, k_ahj, k_aij, k_bcd, k_bce, k_bcf, k_bcg, k_bch, k_bci, k_bcj, k_bde, k_bdf, k_bdg, k_bdh, k_bdi, k_bdj, k_bef, k_beg, k_beh, k_bei, k_bej, k_bfg, k_bfh, k_bfi, k_bfj, k_bgh, k_bgi, k_bgj, k_bhi, k_bhj, k_bij, k_cde, k_cdf, k_cdg, k_cdh, k_cdi, k_cdj, k_cef, k_ceg, k_ceh, k_cei, k_cej, k_cfg, k_cfh, k_cfi, k_cfj, k_cgh, k_cgi, k_cgj, k_chi, k_chj, k_cij, k_def, k_deg, k_deh, k_dei, k_dej, k_dfg, k_dfh, k_dfi, k_dfj, k_dgh, k_dgi, k_dgj, k_dhi, k_dhj, k_dij, k_efg, k_efh, k_efi, k_efj, k_egh, k_egi, k_egj, k_ehi, k_ehj, k_eij, k_fgh, k_fgi, k_fgj, k_fhi, k_fhj, k_fij, k_ghi, k_ghj, k_gij, k_hij, Bool.true_and]

theorem up_at {x : Board} (live : Rules.liveBoard x = true) : upAll x = true :=
  RBaseGates.everyBoard_at check_all x live

theorem slow_at {x : Board} (live : Rules.liveBoard x = true) : slowOk x = true := by
  have c := up_at live
  simp only [upAll, Bool.and_eq_true] at c
  exact c.1.1.1.1

theorem q8_at {x : Board} (live : Rules.liveBoard x = true) : q8Ok x = true := by
  have c := up_at live
  simp only [upAll, Bool.and_eq_true] at c
  exact c.1.1.1.2

theorem wq_at {x : Board} (live : Rules.liveBoard x = true) : wqOk x = true := by
  have c := up_at live
  simp only [upAll, Bool.and_eq_true] at c
  exact c.1.1.2

theorem nx_at {x : Board} (live : Rules.liveBoard x = true) : nxOk x = true := by
  have c := up_at live
  simp only [upAll, Bool.and_eq_true] at c
  exact c.1.2

theorem eb_at {x : Board} (live : Rules.liveBoard x = true) : ebOk x = true := by
  have c := up_at live
  simp only [upAll, Bool.and_eq_true] at c
  exact c.2

/-! ## The tables, checked on their boards -/

set_option maxRecDepth 100000 in
/-- 1.2: each small Q is Q, and its q is at most the stated one. -/
theorem small_q_check : smallQ.all (fun r => Rules.liveBoard r.1 && quiet r.1 && quietIn r.2 r.1) = true := by
  rw [small_q_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 3: Q* is a Black turn of S and Q, with q = 10. -/
theorem qstar_check : qStarBoards.all (fun x => isS x && quiet x && quietIn 10 x && !quietIn 9 x) = true := by
  rw [qstar_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 4: BX1–BX6 within 9, BX7 within 2, BX2–BX4 within 7. -/
theorem bx_within_check : (bxWins.all (fun x => Rules.liveBoard x && winIn .first bxMoves 9 x) &&
    bx7Boards.all (fun x => Rules.liveBoard x && winIn .second [] 2 x) &&
    bxSeven.all (fun x => bxWins.contains x && winIn .first bxMoves 7 x)) = true := by rw [bx_within_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 5.1: the arrivals of SD1–SD6 have q at most 2, 6, 2, 8, 8, 8. -/
theorem sd_q_check : (sdRows.zip sdQ).all (fun r => Frame4.all.all fun fr =>
    Rules.liveBoard (sdArrival r.1 fr) && quiet (sdArrival r.1 fr) && quietIn r.2 (sdArrival r.1 fr)) = true := by
  rw [sd_q_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 5.1: H_L within 10, `aeh/cfj;흑` within 8. -/
theorem hl_within_check : (hlBoards.all (fun x => Rules.liveBoard x && winIn .second sdGray 10 x) &&
    (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).all (fun x =>
      hlBoards.contains x && winIn .second sdGray 8 x)) = true := by rw [hl_within_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 5.1: H_W within 9. -/
theorem hw_within_check : hwBoards.all (fun x => Rules.liveBoard x && winIn .first hwTable 9 x) = true := by
  rw [hw_within_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 5.2: QP1, QP2 are Black turns of S with an actual move into Q*; QP1 has W0, QP2 is X*. X* is a
Black turn of S and a QP board. -/
theorem qp_check : ((pairsIn qpRows).all (fun m => isS m.1 && (RSource.targets m.1).contains m.2 &&
      qStarBoards.contains m.2.swapColors) &&
    (pairsIn (qpRows.take 1)).all (fun m => RMemory.immediate m.1) &&
    (pairsIn (qpRows.drop 1)).all (fun m => xStarBoards.contains m.1) &&
    xStarBoards.all (fun x => isS x && qpBoards.contains x)) = true := by rw [qp_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 6: NX1–NX4 are actual moves into X*, their boards are T1, T2 with the colours swapped, and every
copy of T1, T2 is such a board and a Black turn of N. -/
theorem nx_check : ((pairsIn nxRows).all (fun m => (RSource.targets m.1).contains m.2 &&
      xStarBoards.contains m.2 && tBoards.contains m.1.swapColors) &&
    tBoards.all (fun x => isN x && (pairsIn nxRows).any fun m => m.1.swapColors == x)) = true := by
  rw [nx_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 7.1: EB1–EB3 are actual moves into T1, T2. Read for Black they are Black turns of E, and on the
boards themselves (Gray to move) Gray wins within 11 by the bypass. -/
theorem eb_check : ((pairsIn ebRows).all (fun m => (RSource.targets m.1).contains m.2 &&
      tBoards.contains m.2) &&
    ebBoards.all (fun x => isE x && winIn .second bypassMoves 11 x.swapColors)) = true := by
  rw [eb_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- 7.1: QE1–QE3, the fourteen Black moves and Gray's evidence. -/
theorem qe_check : qeRows.all (fun r => Frame4.all.all (qeOk r)) = true := by rw [qe_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
/-- The bypass arrivals are the QE boards. -/
theorem bypass_qe : (bypassRows.map Prod.snd == qeRows.map fun r => board r.1 r.2.1 .first) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The table sizes: the chapter's rows in four frames. -/
theorem tables_facts : (qStarBoards.length == 4 && xStarBoards.length == 4 && tBoards.length == 8 &&
    ebBoards.length == 12 && bypassMoves.length == 12 && qpBoards.length == 8 &&
    (pairsIn nxRows).length == 16 && hwTable.length == 28 && bxSeven.length == 12 &&
    (qeRows.map fun r => r.2.2.length) == [5, 4, 5]) = true := by decide +kernel

/-! ## 2. Lemma (slow C1) -/

/-- **Lemma (slow C1).** A Black turn with one Black centre and b = 9: Black's cells are a copy of
`adf`, `afg` (Gray on b, c) or `deg`, and the other centre is empty. -/
theorem slow_c1 (s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
    (one : RMemory.oneCenter s.val.black = true) (nine : closeIn .first 9 s.val = true)
    (seven : closeIn .first 7 s.val = false) :
    slowIn s.val = true ∧ s.val.gray.has e = false ∧ s.val.gray.has f = false := by
  have c := slow_at live
  simp only [slowOk, live, turn, one, nine, seven, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.not_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at c
  exact ⟨c.1.1, c.1.2, c.2⟩

/-! ## 3. Lemma Q8 -/

/-- **Lemma Q8.** A Black turn of S that is Q and not Q*: Gray wins within 8 plies. -/
theorem q8 (s : Rules.Position) (h : isS s.val = true) (q : quiet s.val = true)
    (out : qStarBoards.contains s.val = false) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 8 := by
  obtain ⟨live, turn⟩ := isS_parts h
  have c := q8_at live
  simp only [q8Ok, h, q, out, Bool.not_true, Bool.false_or] at c
  have w := quietIn_sound live c
  rw [turn] at w
  exact w

/-! ## 4. B -/

/-- BX1–BX6: Black wins within 9 plies. -/
theorem bx_nine (s : Rules.Position) (h : bxWins.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 9 := by
  have c := bx_within_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.1.1 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  exact winIn_sound .first bxMoves 9 s row.1 row.2

/-- BX2, BX3, BX4: Black wins within 7 plies. -/
theorem bx_seven (s : Rules.Position) (h : bxSeven.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 7 := by
  have c := bx_within_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.2 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  have big := List.all_eq_true.mp c.1.1 s.val (by simpa using row.1)
  simp only [Bool.and_eq_true] at big
  exact winIn_sound .first bxMoves 7 s big.1 row.2

/-- BX7: Gray wins within 2 plies. -/
theorem bx7_two (s : Rules.Position) (h : bx7Boards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 2 := by
  have c := bx_within_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.1.2 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  exact winIn_sound .second [] 2 s row.1 row.2

/-! ## 5.1. H_L and H_W -/

/-- H_L: Gray wins within 10 plies. -/
theorem hl_ten (s : Rules.Position) (h : hlBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 10 := by
  have c := hl_within_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.1 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  exact winIn_sound .second sdGray 10 s row.1 row.2

/-- `aeh/cfj;흑`: Gray wins within 8 plies. -/
theorem hl_eight (s : Rules.Position)
    (h : (boardsIn Frame4.all [([a,e,h], [c,f,j])] .first).contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 8 := by
  have c := hl_within_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.2 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  have big := List.all_eq_true.mp c.1 s.val (by simpa using row.1)
  simp only [Bool.and_eq_true] at big
  exact winIn_sound .second sdGray 8 s big.1 row.2

/-- H_W: Black wins within 9 plies. -/
theorem hw_nine (s : Rules.Position) (h : hwBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 9 := by
  have row := List.all_eq_true.mp hw_within_check s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  exact winIn_sound .first hwTable 9 s row.1 row.2

/-! ## 7.1. The bypass -/

/-- EB1–EB3, Black to move: Black wins within 11 plies (d→e, then QE). -/
theorem eb_eleven (s : Rules.Position) (h : ebBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 11 := by
  have c := eb_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.2 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  have live := (isE_parts row.1).1
  have l2 : Rules.liveBoard (ColorSwap.swap s).val = true := by
    rw [ColorSwap.swap_val, ColorSwap.live_swap]
    exact live
  exact swap_win (winIn_sound .second bypassMoves 11 (ColorSwap.swap s) l2 row.2)

/-! ## The budgets -/

theorem nine_le_budgetS (x : Board) : 9 ≤ budgetS x := by
  unfold budgetS
  split <;> decide

theorem budgetS_le (x : Board) : budgetS x ≤ 11 := by
  unfold budgetS
  split <;> decide

theorem budgetS_out {x : Board} (h : xStarBoards.contains x = false) : budgetS x = 9 := by
  unfold budgetS
  rw [h]
  rfl

theorem budgetS_in {x : Board} (h : xStarBoards.contains x = true) : budgetS x = 11 := by
  unfold budgetS
  rw [h]
  rfl

theorem ten_le_budgetN (x : Board) : 10 ≤ budgetN x := by
  unfold budgetN
  split <;> decide

theorem budgetN_le (x : Board) : budgetN x ≤ 12 := by
  unfold budgetN
  split <;> decide

theorem budgetN_out {x : Board} (h : tBoards.contains x = false) : budgetN x = 10 := by
  unfold budgetN
  rw [h]
  rfl

theorem budgetN_in {x : Board} (h : tBoards.contains x = true) : budgetN x = 12 := by
  unfold budgetN
  rw [h]
  rfl

/-! ## 8. Theorem DB-G, Black to move -/

/-- A Q of class A: the other side holds both centres. -/
theorem quiet_A {s : Rules.Position} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
    (hk : kindOf s.val = .A) (q : quiet s.val = true) : lossA s.val = true := by
  have nim : RMemory.immediate s.val = false := by
    simp only [quiet, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at q
    exact q.1
  rcases Bool.or_eq_true _ _ |>.mp (kind_A hk) with hb | hg
  · exfalso
    obtain ⟨σ1, w1⟩ := CenterWin.owner_to_move .first s (no_winner live) turn
      (by simpa [CenterWin.Owns] using hb)
    have w2 := quiet_lost live q
    rw [turn] at w2
    obtain ⟨σ2, w2⟩ := w2
    exact (FiniteWin.not_nonloss_other ⟨σ1, w1.winFrom⟩) w2.nonloss
  · simp [lossA, hg, nim]

section
variable (s : Rules.Position) (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
include live turn

/-- A, W: within 7. -/
theorem winA_seven (h : winA s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 7 := by
  simp only [winA, Bool.or_eq_true] at h
  rcases h with im | own
  · obtain ⟨σ, w⟩ := w0_one live turn im
    exact ⟨σ, w.weaken (by decide)⟩
  · exact CenterWin.owner_to_move .first s (no_winner live) turn (by simpa [CenterWin.Owns] using own)

/-- B, W: within 9. -/
theorem winB_nine (h : winB s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 9 := by
  simp only [winB, Bool.or_eq_true] at h
  rcases h with (im | en) | bx
  · exact exit_win live turn (by simp [im])
  · exact exit_win live turn (by simp [en])
  · exact bx_nine s bx

omit live turn in
/-- B, L: within 2. -/
theorem lossB_two (h : lossB s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 2 := bx7_two s h

/-- S, W (Lemma W9 and 5.3): within 9, on X* within 11. -/
theorem winS_within (hk : kindOf s.val = .S) (h : winS s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s (budgetS s.val) := by
  simp only [winS, Bool.or_eq_true] at h
  rcases h with ((im | en) | hw) | qe
  · obtain ⟨σ, w⟩ := exit_win live turn (by simp [im])
    exact ⟨σ, w.weaken (nine_le_budgetS _)⟩
  · obtain ⟨σ, w⟩ := exit_win live turn (by simp [en])
    exact ⟨σ, w.weaken (nine_le_budgetS _)⟩
  · obtain ⟨σ, w⟩ := hw_nine s hw
    exact ⟨σ, w.weaken (nine_le_budgetS _)⟩
  · obtain ⟨t, mem, ht⟩ := List.any_eq_true.mp qe
    simp only [Bool.and_eq_true] at ht
    obtain ⟨q, legal, rfl⟩ := (RSource.mem_targets_iff live t).mp mem
    obtain ⟨l2, t2⟩ := swap_parts turn legal ht.1
    cases inQ : qStarBoards.contains q.val.swapColors
    · -- the arrival is a Q of A, B or S, not Q*: Gray loses there within 8
      have w : ∃ σ : Strategy Rules.game .second, WinWithin σ (ColorSwap.swap q) 8 := by
        have tr := trans_at live turn mem ht.1
        rw [hk] at tr
        cases hk2 : kindOf q.val.swapColors
        · exact lossA_sound (ColorSwap.swap q) l2 t2 (quiet_A l2 t2 hk2 ht.2)
        · obtain ⟨σ, w⟩ := bx7_two (ColorSwap.swap q) (q_b (ColorSwap.swap q) (isB_of l2 t2 hk2) ht.2)
          exact ⟨σ, w.weaken (by decide)⟩
        · exact q8 (ColorSwap.swap q) (isS_of l2 t2 hk2) ht.2 inQ
        · rw [hk2] at tr
          exact absurd tr (by decide)
        · rw [hk2] at tr
          exact absurd tr (by decide)
      obtain ⟨σ, w2⟩ := move_into turn legal w
      exact ⟨σ, w2.weaken (nine_le_budgetS _)⟩
    · -- the arrival is Q*: the board has W0 or is X*
      have c := wq_at live
      simp only [wqOk, isS_of live turn hk, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true] at c
      rcases c with far | ⟨_, im | x⟩
      · have row := List.all_eq_true.mp far q.val mem
        rw [inQ] at row
        exact absurd row (by decide)
      · obtain ⟨σ, w⟩ := w0_one live turn im
        exact ⟨σ, w.weaken (Nat.le_trans (by decide) (nine_le_budgetS _))⟩
      · have w := quiet_lost l2 ht.2
        rw [t2] at w
        obtain ⟨σ, w2⟩ := move_into turn legal w
        rw [budgetS_in x]
        exact ⟨σ, w2⟩

/-- S, L: within 10. -/
theorem lossS_ten (h : lossS s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 10 := by
  simp only [lossS, Bool.or_eq_true] at h
  rcases h with hl | q
  · exact hl_ten s hl
  · have w := quiet_lost live q
    rw [turn] at w
    exact w

/-- The W of A, B, S: within 9, on X* within 11. -/
theorem winLow_within (h : winLow s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s (budgetS s.val) := by
  cases hk : kindOf s.val <;> simp only [winLow, hk, Bool.false_eq_true] at h
  · obtain ⟨σ, w⟩ := winA_seven s live turn h
    exact ⟨σ, w.weaken (Nat.le_trans (by decide) (nine_le_budgetS _))⟩
  · obtain ⟨σ, w⟩ := winB_nine s live turn h
    exact ⟨σ, w.weaken (nine_le_budgetS _)⟩
  · exact winS_within s live turn hk h

/-- The L of A, B, S: within 10. -/
theorem lossLow_ten (h : lossLow s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 10 := by
  cases hk : kindOf s.val <;> simp only [lossLow, hk, Bool.false_eq_true] at h
  · obtain ⟨σ, w⟩ := lossA_sound s live turn h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := lossB_two s h
    exact ⟨σ, w.weaken (by decide)⟩
  · exact lossS_ten s live turn h

/-- N, W: within 11. -/
theorem winN_eleven (h : winN s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 11 := by
  simp only [winN, Bool.or_eq_true] at h
  rcases h with im | lo
  · obtain ⟨σ, w⟩ := w0_one live turn im
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨t, mem, ht⟩ := List.any_eq_true.mp lo
    simp only [Bool.and_eq_true] at ht
    obtain ⟨q, legal, rfl⟩ := (RSource.mem_targets_iff live t).mp mem
    obtain ⟨l2, t2⟩ := swap_parts turn legal ht.1
    exact move_into turn legal (lossLow_ten (ColorSwap.swap q) l2 t2 ht.2)

/-- N, L: within 10, on T1, T2 within 12. -/
theorem lossN_within (hk : kindOf s.val = .N) (h : lossN s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s (budgetN s.val) := by
  simp only [lossN, Bool.and_eq_true] at h
  have isn : isN s.val = true := by simp [isN, live, turn, hk]
  have c := nx_at live
  simp only [nxOk, isn, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c
  rcases c with far | inT
  · -- no move into X*: every move goes into a W within 9
    have w : ∃ σ : Strategy Rules.game .second, WinWithin σ s (9 + 1) :=
      all_moves_winWithin (G := Rules.game) (no_winner live) (not_second turn) fun q legal => by
        have mem := move_target live legal
        have hq := List.all_eq_true.mp h.2 q.val mem
        simp only [Bool.and_eq_true] at hq
        obtain ⟨l2, t2⟩ := swap_parts turn legal hq.1
        have nx := List.all_eq_true.mp far q.val mem
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at nx
        obtain ⟨σ, w⟩ := winLow_within (ColorSwap.swap q) l2 t2 hq.2
        have e : budgetS (ColorSwap.swap q).val = 9 := budgetS_out nx
        rw [e] at w
        exact swap_win ⟨σ, w⟩
    obtain ⟨σ, w⟩ := w
    exact ⟨σ, w.weaken (ten_le_budgetN _)⟩
  · have w : ∃ σ : Strategy Rules.game .second, WinWithin σ s (11 + 1) :=
      all_moves_winWithin (G := Rules.game) (no_winner live) (not_second turn) fun q legal => by
        have hq := List.all_eq_true.mp h.2 q.val (move_target live legal)
        simp only [Bool.and_eq_true] at hq
        obtain ⟨l2, t2⟩ := swap_parts turn legal hq.1
        obtain ⟨σ, w⟩ := winLow_within (ColorSwap.swap q) l2 t2 hq.2
        exact swap_win ⟨σ, w.weaken (budgetS_le _)⟩
    rw [budgetN_in inT]
    exact w

/-- The L of A, N: within 10, on T1, T2 within 12. -/
theorem lossMid_within (h : lossMid s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s (budgetN s.val) := by
  cases hk : kindOf s.val <;> simp only [lossMid, hk, Bool.false_eq_true] at h
  · obtain ⟨σ, w⟩ := lossA_sound s live turn h
    exact ⟨σ, w.weaken (Nat.le_trans (by decide) (ten_le_budgetN _))⟩
  · exact lossN_within s live turn hk h

/-- E, W: within 11. -/
theorem winE_eleven (hk : kindOf s.val = .E) (h : winE s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 11 := by
  simp only [winE, Bool.or_eq_true] at h
  rcases h with im | lo
  · obtain ⟨σ, w⟩ := w0_one live turn im
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨t, mem, ht⟩ := List.any_eq_true.mp lo
    simp only [Bool.and_eq_true] at ht
    obtain ⟨q, legal, rfl⟩ := (RSource.mem_targets_iff live t).mp mem
    obtain ⟨l2, t2⟩ := swap_parts turn legal ht.1
    cases inT : tBoards.contains q.val.swapColors
    · obtain ⟨σ, w⟩ := lossMid_within (ColorSwap.swap q) l2 t2 ht.2
      have e : budgetN (ColorSwap.swap q).val = 10 := budgetN_out inT
      rw [e] at w
      exact move_into turn legal ⟨σ, w⟩
    · -- the witness goes into T1, T2: the board is EB1–EB3, and the bypass wins within 11
      have c := eb_at live
      simp only [ebOk, isE_of live turn hk, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c
      rcases c with far | eb
      · have row := List.all_eq_true.mp far q.val mem
        rw [inT] at row
        exact absurd row (by decide)
      · exact eb_eleven s eb

/-- **Theorem DB-G**, W, Black to move: within 11. -/
theorem winAt_eleven (h : winAt s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 11 := by
  cases hk : kindOf s.val <;> simp only [winAt, hk] at h
  · obtain ⟨σ, w⟩ := winA_seven s live turn h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := winB_nine s live turn h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := winS_within s live turn hk h
    exact ⟨σ, w.weaken (budgetS_le _)⟩
  · exact winN_eleven s live turn h
  · exact winE_eleven s live turn hk h

end

/-- **Theorem DB-G**, W: the side to move wins within 11 plies. -/
theorem W_win_eleven (s : Rules.Position) (live : Rules.winner s = none)
    (w : StrongHuman.W s.val = true) :
    ∃ σ : Strategy Rules.game s.val.turn, WinWithin σ s 11 := by
  have lb := Rules.live_of_no_winner s live
  cases ht : s.val.turn with
  | first =>
    rw [StrongHuman.W, toBlack_first ht] at w
    exact winAt_eleven s lb ht w
  | second =>
    rw [StrongHuman.W, toBlack_second ht] at w
    obtain ⟨l2, t2⟩ := swap_first lb ht
    exact swap_win (winAt_eleven (ColorSwap.swap s) l2 t2 w)

/-- E, L (7.2): on K_E every Black move goes into a W, so Gray wins within 12. -/
theorem ke_twelve (s : Rules.Position) (live : Rules.liveBoard s.val = true)
    (turn : s.val.turn = .first) (h : inKE s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 12 := by
  obtain ⟨τ, lost⟩ := ke_lost s h
  have gray : FiniteWin Rules.game .second s := ⟨τ, lost.winFrom⟩
  have safe : ¬ Nonloss Rules.game .first s := gray.not_nonloss_other
  exact all_moves_winWithin (G := Rules.game) (no_winner live) (not_second turn) fun q legal => by
    have tq : q.val.turn = .second := by
      rw [turn_after legal, turn]
      rfl
    by_cases lq : Rules.liveBoard q.val = true
    · rcases strong_solution q (no_winner lq) with ⟨w, _⟩ | ⟨_, hw⟩ | ⟨_, n1, _⟩
      · have w11 := W_win_eleven q (no_winner lq) w
        rw [tq] at w11
        exact w11
      · exfalso
        rw [tq] at hw
        obtain ⟨σ, win⟩ := hw
        exact safe (nonloss_move turn legal win.nonloss)
      · exact absurd (nonloss_move turn legal n1) safe
    · exfalso
      have im := dead_immediate live legal (by simpa using lq)
      obtain ⟨σ, w⟩ := w0_one live turn im
      exact safe w.nonloss

/-- **Theorem DB-G**, L, Black to move: within 12. -/
theorem lossAt_twelve (s : Rules.Position) (live : Rules.liveBoard s.val = true)
    (turn : s.val.turn = .first) (h : lossAt s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 12 := by
  cases hk : kindOf s.val <;> simp only [lossAt, hk] at h
  · obtain ⟨σ, w⟩ := lossA_sound s live turn h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := lossB_two s h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := lossS_ten s live turn h
    exact ⟨σ, w.weaken (by decide)⟩
  · obtain ⟨σ, w⟩ := lossN_within s live turn hk h
    exact ⟨σ, w.weaken (budgetN_le _)⟩
  · exact ke_twelve s live turn h

/-- **Theorem DB-G**, L: the other side wins within 12 plies. -/
theorem L_win_twelve (s : Rules.Position) (live : Rules.winner s = none)
    (l : StrongHuman.L s.val = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 12 := by
  have lb := Rules.live_of_no_winner s live
  cases ht : s.val.turn with
  | first =>
    rw [StrongHuman.L, toBlack_first ht] at l
    exact lossAt_twelve s lb ht l
  | second =>
    rw [StrongHuman.L, toBlack_second ht] at l
    obtain ⟨l2, t2⟩ := swap_first lb ht
    exact swap_win (lossAt_twelve (ColorSwap.swap s) l2 t2 l)

/-! ## 9. The longest win takes exactly 12 plies -/

/-- From every live position, a side that can force a win at all can do so within `n` plies. -/
def AllWinsWithin (n : Nat) : Prop :=
  ∀ (s : Rules.Position) (p : Player), Rules.winner s = none →
    FiniteWin Rules.game p s → ∃ σ : Strategy Rules.game p, WinWithin σ s n

/-- Two sides cannot both force a win. -/
theorem winner_unique {s : Rules.Position} {p q : Player}
    (hp : FiniteWin Rules.game p s) (hq : FiniteWin Rules.game q s) : p = q := by
  obtain ⟨τ, win⟩ := hq
  cases p <;> cases q
  · rfl
  · exact absurd ⟨τ, win.1⟩ hp.not_nonloss_other
  · exact absurd ⟨τ, win.1⟩ hp.not_nonloss_other
  · rfl

/-- The upper half: 12 plies are always enough. -/
theorem all_wins_within_twelve : AllWinsWithin 12 := fun s p live fw => by
  rcases strong_solution s live with ⟨w, _⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
  · obtain ⟨σ, win⟩ := W_win_eleven s live w
    have same : p = s.val.turn := winner_unique fw ⟨σ, win.winFrom⟩
    subst same
    exact ⟨σ, win.weaken (by decide)⟩
  · obtain ⟨σ, win⟩ := L_win_twelve s live l
    have same : p = s.val.turn.other := winner_unique fw ⟨σ, win.winFrom⟩
    subst same
    exact ⟨σ, win⟩
  · cases p
    · exact absurd n2 fw.not_nonloss_other
    · exact absurd n1 fw.not_nonloss_other

set_option maxRecDepth 100000 in
/-- The three roots of the lower bound are L: T1, T2 (N) and a copy of `ach/gij;흑` (K_E). -/
theorem roots_L : (StrongHuman.L LowerHuman.h01.val && StrongHuman.L LowerHuman.h02.val &&
    StrongHuman.L LowerHuman.h03.val && tBoards.contains LowerHuman.h01.val &&
    tBoards.contains LowerHuman.h02.val && inKE LowerHuman.h03.val) = true := by decide +kernel

/-- At each root Gray (the opponent of Black to move) wins within 12 plies but not within 11. -/
theorem root_exact (s : Rules.Position)
    (h : s = LowerHuman.h01 ∨ s = LowerHuman.h02 ∨ s = LowerHuman.h03) :
    (∃ σ : Strategy Rules.game .second, WinWithin σ s 12) ∧
    ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s 11 := by
  have c := roots_L
  simp only [Bool.and_eq_true] at c
  rcases h with rfl | rfl | rfl
  · exact ⟨L_win_twelve LowerHuman.h01 (by decide) c.1.1.1.1.1, LowerHuman.h01_no_eleven⟩
  · exact ⟨L_win_twelve LowerHuman.h02 (by decide) c.1.1.1.1.2, LowerHuman.h02_no_eleven⟩
  · exact ⟨L_win_twelve LowerHuman.h03 (by decide) c.1.1.1.2, LowerHuman.h03_no_eleven⟩

/-- The lower half: a bound that holds for every forced win is at least 12. -/
theorem twelve_needed {n : Nat} (bound : AllWinsWithin n) : 12 ≤ n := by
  obtain ⟨⟨σ, win⟩, slow⟩ := root_exact LowerHuman.h01 (Or.inl rfl)
  refine Nat.le_of_not_lt fun lt => slow ?_
  exact exists_winWithin_weaken (bound LowerHuman.h01 .second (by decide) ⟨σ, win.winFrom⟩) (by omega)

/-- 12 is the least bound on the forced wins of the game. -/
theorem maximum_twelve : AllWinsWithin 12 ∧ ∀ n, AllWinsWithin n → 12 ≤ n :=
  ⟨all_wins_within_twelve, fun _ => twelve_needed⟩

end Abalone.UpperHuman
