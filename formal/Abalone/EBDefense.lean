import Abalone.RBaseGates
import AbstractGame.WinTail
import AbstractGame.Composition

/-!
# Empty centres and one centre: defence and the move before a loss (2026-11-28)

The Lean side of `proofs_v2/EB_DEFENSE.ko.md`. Black is the side to move in the class: Black to move
on E (both centres empty) and the owner of the one centre on B. Each item of the chapter is one
definition here, and the kernel looks at **one move per board**: the move the chapter's table or
rule names. The other side's moves are all the actual moves (`RSource.targets`, the successors).

| chapter | Lean |
|---|---|
| 0, W0, W1, the closings of Black | `RMemory.immediate`, `entry` / `safeArrival`, `closes` (from `RBaseGates`' W1, base and gates) |
| 0, colour swap, Gray's closings | `Board.swapColors`, `ColorSwap.swap`, `RColorNonloss.nonloss_iff`, `gray_closes_nonloss` |
| 1, Q and Lemma Q | `quiet`, `quiet_lost`; the thirteen Q of the chapter: `qRows`, `q_check` |
| a winner's table, checked | `winWith` (one move of the table on the winner's turn, every move on the loser's), `winWith_sound` (any table) |
| 2.1–2.3, E and its rule | `isE`, `centersEmpty`, `lineShapes`, `lineRule`, `eeShapes`, `eeRule` (two lines changed), `eMove`, `eTarget`, `eGood` |
| 2.4, K_E and H_L | `keRows`, `keBoards`, `inKE`, Gray's table `keGray`, `keMoves`; `ke_lost`, `hl_lost` |
| 2.5, Theorem E-DIRECT | `eCheck`, `e_direct`, `e_nonloss` |
| 2.6, Lemma EF and Theorem E-DN | `efCheck`, `e_dn` |
| 3.1, Theorem 11 | `isB`, `t11Rows`, `candidates`, `t11Check`, `t11`, `candidates_exact` |
| 3.2, BX1–BX7 | Black's table `bxRows`, `bxMoves`, `bxWins`, `bx7Boards`; `bx_won`, `bx7_lost` |
| 3.3, the nine | `nineRows`, `nineMoves`, `nineBoards`, Gray's table `nineGrayRows`, `nineGray`; `b9` |
| 3.4, Corollary Q_B | `qbCheck`, `q_b` |
| 3.5, Theorem B-DN | `b_dn` |

`allCheck x` is `eCheck`, `efCheck`, `t11Check` and `qbCheck` at one board. The kernel computes it
on every live board, one block per Black triple (`k_abc` … `k_hij`); off E and B each part is
`true` at once. The checks take the tables as arguments and are sound for every table
(`winWith_sound`, `nonloss_move`, `nonloss_all`), so a wrong, missing or illegal move can only make a
check fail. No move is searched: a table names it, and the kernel finds it among the actual moves.

Not used: R's starts (`RSource.admitted`, `RSource.Source`, `RSource.protectedSource`) and R's
non-loss (`RColorNonloss.protected_nonloss`, `RWhole…`, `RStartOuter…`), the strong solution, the
level and distance tables, the old E and B proofs. `RBaseGates` is used as it is. The DN for the
moves of E that enter a centre is the next unit's.
-/

namespace Abalone.EBDefense
open AbstractGame Abalone Cell10
open Abalone.RBaseGates (isWord go Step frameOf)

abbrev Pos := Rules.Position

/-! ## 0. Boards, tables and the closings -/

def board (bl gr : List Cell10) (tu : Player) : Board := ⟨CellSet.ofList bl, CellSet.ofList gr, tu⟩

/-- Rows `(Black, Gray)` in the frames `fs`, `tu` to move. -/
def boardsIn (fs : List Frame4) (rs : List (List Cell10 × List Cell10)) (tu : Player) : List Board :=
  rs.flatMap fun (bl, gr) => fs.map fun fr => transform fr (board bl gr tu)

/-- Black's moves: Black to move at `(Black, Gray)`, Black's cells after (Gray's do not change). -/
def blackIn (fs : List Frame4) (rs : List (List Cell10 × List Cell10 × List Cell10)) :
    List (Board × Board) :=
  rs.flatMap fun (bl, gr, to) => fs.map fun fr =>
    (transform fr (board bl gr .first), transform fr (board to gr .second))

/-- Gray's moves: Gray to move at `(Black, Gray)`, Gray's cells after (Black's do not change). -/
def grayIn (fs : List Frame4) (rs : List (List Cell10 × List Cell10 × List Cell10)) :
    List (Board × Board) :=
  rs.flatMap fun (bl, gr, to) => fs.map fun fr =>
    (transform fr (board bl gr .second), transform fr (board bl to .first))

/-- The board a table `ms` names for `u`, if it names one. -/
def replyIn (ms : List (Board × Board)) (u : Board) : Option Board :=
  (ms.find? fun m => m.1 == u).map Prod.snd

/-- Black's closings: a W1 arrival, or a base or gate board of height at most 3. -/
def closes (t : Board) : Bool :=
  RBaseGates.centerSafe t || decide (RBaseGates.level t < RBaseGates.outside)

theorem closes_nonloss {t : Pos} (hc : closes t.val = true) : Nonloss Rules.game .first t := by
  simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with w1 | lt
  · exact RBaseGates.w1_nonloss w1
  · by_cases z : RBaseGates.level t.val = 0
    · exact RBaseGates.base_nonloss z
    · exact RBaseGates.gate_nonloss t (Nat.one_le_iff_ne_zero.mpr z) lt

/-- Gray's closings: Black turns whose colour swap is a closing of Black. -/
theorem gray_closes_nonloss {t : Pos} (hc : closes t.val.swapColors = true) :
    Nonloss Rules.game .second t :=
  (RColorNonloss.nonloss_iff .second t).mpr (closes_nonloss (t := ColorSwap.swap t) hc)

/-! ## Moves -/

theorem no_winner {s : Pos} (live : Rules.liveBoard s.val = true) : Rules.winner s = none :=
  Rules.live_board_no_winner _ live

theorem target_move {s : Pos} (live : Rules.liveBoard s.val = true) {t : Board}
    (h : (RSource.targets s.val).contains t = true) : ∃ q : Pos, Rules.game.Move s q ∧ q.val = t :=
  (RSource.mem_targets_iff live t).mp (by simpa using h)

theorem move_target {s q : Pos} (live : Rules.liveBoard s.val = true) (legal : Rules.game.Move s q) :
    q.val ∈ RSource.targets s.val :=
  (RSource.mem_targets_iff live _).mpr ⟨q, legal, rfl⟩

theorem turn_after {u t : Pos} (legal : Rules.game.Move u t) : t.val.turn = u.val.turn.other :=
  Rules.move_turn legal

/-! ## Non-loss one move back -/

/-- The side to move plays into a board it does not lose. -/
theorem nonloss_move {p : Player} {s t : Pos} (turn : s.val.turn = p) (legal : Rules.game.Move s t)
    (safe : Nonloss Rules.game p t) : Nonloss Rules.game p s := by
  refine nl_nonloss (H := fun x => x = s) (B := Nonloss Rules.game p) ?_ (fun b => b.property) rfl
  exact
    { live := fun x hx => by subst hx; exact Rules.game.move_live legal
      own := fun x hx _ => by subst hx; exact ⟨t, legal, Or.inr safe⟩
      opponent := fun x y hx nt _ => by subst hx; exact absurd turn nt }

/-- Every move of the other side leads to a board `p` does not lose. -/
theorem nonloss_all {p : Player} {s : Pos} (live : Rules.winner s = none) (turn : s.val.turn ≠ p)
    (all : ∀ t, Rules.game.Move s t → Nonloss Rules.game p t) : Nonloss Rules.game p s := by
  refine nl_nonloss (H := fun x => x = s) (B := Nonloss Rules.game p) ?_ (fun b => b.property) rfl
  exact
    { live := fun x hx => by subst hx; exact live
      own := fun x hx tp => by subst hx; exact absurd tp turn
      opponent := fun x y hx _ legal => by subst hx; exact Or.inr (all y legal) }

/-- W0 for whichever side moves. -/
theorem w0_nonloss_any {s : Pos} (live : Rules.liveBoard s.val = true)
    (imm : RMemory.immediate s.val = true) : Nonloss Rules.game s.val.turn s := by
  obtain ⟨σ, win⟩ := ImmediateWin.immediate_finiteWin s (no_winner live) imm
  exact ⟨σ, win.1⟩

/-- The table's move of the side to move lands on one of its closings. -/
def blackAnswer (ms : List (Board × Board)) (x : Board) : Bool :=
  match replyIn ms x with
  | none => false
  | some t => (RSource.targets x).contains t && closes t

/-- Gray ejects at once, or Gray's table move lands on one of Gray's closings. -/
def grayAnswer (ms : List (Board × Board)) (z : Board) : Bool :=
  RMemory.immediate z ||
    match replyIn ms z with
    | none => false
    | some y => (RSource.targets z).contains y && closes y.swapColors

theorem blackAnswer_nonloss {ms : List (Board × Board)} {s : Pos} (live : Rules.liveBoard s.val = true)
    (turn : s.val.turn = .first) (h : blackAnswer ms s.val = true) : Nonloss Rules.game .first s := by
  unfold blackAnswer at h
  cases hr : replyIn ms s.val with
  | none => simp [hr] at h
  | some t =>
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨q, legal, eq⟩ := target_move live h.1
    exact nonloss_move turn legal (closes_nonloss (by rw [eq]; exact h.2))

theorem grayAnswer_nonloss {ms : List (Board × Board)} {z : Pos} (live : Rules.liveBoard z.val = true)
    (turn : z.val.turn = .second) (h : grayAnswer ms z.val = true) : Nonloss Rules.game .second z := by
  unfold grayAnswer at h
  by_cases imm : RMemory.immediate z.val = true
  · have nl := w0_nonloss_any live imm
    rw [turn] at nl
    exact nl
  · simp only [imm, Bool.false_or] at h
    cases hr : replyIn ms z.val with
    | none => simp [hr] at h
    | some y =>
      simp only [hr, Bool.and_eq_true] at h
      obtain ⟨q, legal, eq⟩ := target_move live h.1
      exact nonloss_move turn legal (gray_closes_nonloss (by rw [eq]; exact h.2))

/-! ## A winner's table

`winWith p ms n x`: on `p`'s turn, `p` ejects at once, has a W1 move (`entry`), or the move `ms`
names for `x` is an actual move to a live board that passes with `n - 1`; on the other side's turn,
every actual move leads to a live board that passes with `n - 1`. With `n = 0` only W0 and W1
count. -/

/-- After `p`'s move: `p` holds both centres, the other side moves and has no ejection. -/
def safeArrival (p : Player) (t : Board) : Bool :=
  Rules.liveBoard t && t.turn == p.other && CenterWin.Owns p t && !RMemory.immediate t

/-- W1 for the side to move `p`: one of its actual moves is a safe arrival. -/
def entry (p : Player) (x : Board) : Bool := (RSource.targets x).any (safeArrival p)

def winWith (p : Player) (ms : List (Board × Board)) : Nat → Board → Bool
  | 0, x => x.turn == p && (RMemory.immediate x || entry p x)
  | n + 1, x =>
    if x.turn = p then
      RMemory.immediate x || entry p x ||
        match replyIn ms x with
        | none => false
        | some t => (RSource.targets x).contains t && Rules.liveBoard t && winWith p ms n t
    else (RSource.targets x).all fun y => Rules.liveBoard y && winWith p ms n y

theorem exit_win {p : Player} {s : Pos} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = p)
    (h : (RMemory.immediate s.val || entry p s.val) = true) :
    ∃ σ : Strategy Rules.game p, WinWithin σ s 9 := by
  rcases Bool.or_eq_true _ _ |>.mp h with imm | ent
  · subst turn
    exact ⟨_, (ImmediateWin.immediate_winWithin_one s (no_winner live) imm).weaken (by decide)⟩
  · obtain ⟨t, mem, safe⟩ := List.any_eq_true.mp ent
    obtain ⟨q, legal, eq⟩ := (RSource.mem_targets_iff live t).mp mem
    subst eq
    simp only [safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at safe
    obtain ⟨⟨⟨tl, tt⟩, own⟩, qt⟩ := safe
    exact CenterWin.safe_entry p s (no_winner live) turn ⟨q, legal, ⟨no_winner tl, tt, own, qt⟩⟩

/-- **Soundness, for every table.** A live board that passes is a win for `p` within `n + 9`. -/
theorem winWith_sound (p : Player) (ms : List (Board × Board)) : ∀ (n : Nat) (s : Pos),
    Rules.liveBoard s.val = true → winWith p ms n s.val = true →
      ∃ σ : Strategy Rules.game p, WinWithin σ s (n + 9)
  | 0, s, live, hw => by
    simp only [winWith, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨σ, w⟩ := exit_win live hw.1 hw.2
    exact ⟨σ, w.weaken (by omega)⟩
  | n + 1, s, live, hw => by
    unfold winWith at hw
    by_cases tp : s.val.turn = p
    · simp only [tp, ↓reduceIte] at hw
      rcases Bool.or_eq_true _ _ |>.mp hw with ex | tab
      · obtain ⟨σ, w⟩ := exit_win live tp ex
        exact ⟨σ, w.weaken (by omega)⟩
      · cases hr : replyIn ms s.val with
        | none => simp [hr] at tab
        | some t =>
          simp only [hr, Bool.and_eq_true] at tab
          obtain ⟨⟨mem, tl⟩, tw⟩ := tab
          obtain ⟨q, legal, eq⟩ := target_move live mem
          subst eq
          obtain ⟨σ, w⟩ := move_winWithin (G := Rules.game) tp legal (winWith_sound p ms n q tl tw)
          exact ⟨σ, w.weaken (by omega)⟩
    · simp only [tp, ↓reduceIte] at hw
      have all := List.all_eq_true.mp hw
      obtain ⟨σ, w⟩ := all_moves_winWithin (G := Rules.game) (p := p) (no_winner live) tp fun q legal => by
        have hq := all q.val (move_target live legal)
        simp only [Bool.and_eq_true] at hq
        exact winWith_sound p ms n q hq.1 hq.2
      exact ⟨σ, w.weaken (by omega)⟩

/-! ## 1. Q -/

/-- Q: the side to move has no W0, and after each of its moves the other side has W0 or W1. -/
def quiet (x : Board) : Bool := !RMemory.immediate x && winWith x.turn.other [] 1 x

/-- **Lemma Q.** The other side wins, within 10 plies. -/
theorem quiet_lost {s : Pos} (live : Rules.liveBoard s.val = true) (h : quiet s.val = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 10 := by
  simp only [quiet, Bool.and_eq_true] at h
  exact winWith_sound _ [] 1 s live h.2

/-- The thirteen Q of the chapter (section 1), with the side to move. -/
def qRows : List (List Cell10 × List Cell10 × Player) :=
  [([a,b,e], [f,g,j], .first),   -- after EL1
   ([a,b,f], [e,h,i], .first),   -- after EL2
   ([a,d,f], [e,h,i], .first),   -- after EL4
   ([a,d,f], [c,e,h], .first),   -- after EL5
   ([a,d,f], [e,g,h], .first),   -- after EL6
   ([c,d,e], [b,f,g], .first),   -- after H_L
   ([a,f,i], [c,d,g], .second),  -- after BX2
   ([a,f,i], [c,d,j], .second),  -- after BX3
   ([a,f,h], [c,g,j], .second),  -- after BX4
   ([b,c,e], [a,i,j], .second),  -- after BX6
   ([e,h,i], [f,g,j], .second),  -- after BX1
   ([a,b,e], [c,f,g], .second),  -- after BX5
   ([b,e,h], [d,i,j], .first)]   -- BX7

def qBoards : List Board :=
  qRows.flatMap fun (bl, gr, tu) => Frame4.all.map fun fr => transform fr (board bl gr tu)

/-! ## 2.1–2.3. E and its rule -/

def centersEmpty (x : Board) : Bool :=
  !x.black.has e && !x.black.has f && !x.gray.has e && !x.gray.has f

/-- A Black turn of E. -/
def isE (x : Board) : Bool := Rules.liveBoard x && x.turn == .first && centersEmpty x

/-- 2.1: the six shapes with a row pair, the pair on ab. -/
def lineShapes : List (List Cell10) := [[a,b,c], [a,b,d], [a,b,g], [a,b,h], [a,b,i], [a,b,j]]

/-- 2.2: ab→ef, except two placements that enter a gate. -/
def lineRule (bl gr : CellSet) : Option Step :=
  if lineShapes.any (isWord bl) then
    some <|
      if isWord bl [a,b,h] && isWord gr [d,i,j] then go [h] [e]
      else if isWord bl [a,b,j] && isWord gr [g,h,i] then go [j] [f]
      else go [a,b] [e,f]
  else none

/-- 2.1: the eleven EE shapes (those of the previous chapter's 5.2.1). -/
def eeShapes : List (List Cell10) :=
  [[a,c,d], [a,c,h], [a,c,i], [a,d,g], [b,d,g], [b,d,h], [b,d,i], [b,d,j], [c,d,j],
   [a,d,h], [c,d,h]]

/-- 2.3: the previous chapter's EE rule with two lines changed (cdj and adh): a victim a or c
steps into a centre itself. -/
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
  else if isWord bl [c,d,j] then some (if gr.has a && gr.has b then go [c] [f] else go [j] [f])
  else if isWord bl [a,d,h] then
    some (if W [b,g,j] || (gr.has b && gr.has c) then go [a] [e] else go [h] [e])
  else if isWord bl [c,d,h] then some <|
    if W [b,g,i] || W [b,i,j] then go [d,h] [a,e] else if W [b,g,j] then go [c] [f] else go [h] [e]
  else none

def eShapes : List (List Cell10) := lineShapes ++ eeShapes

def eRule (bl gr : CellSet) : Option Step :=
  match lineRule bl gr with
  | some m => some m
  | none => eeRule bl gr

/-- Play a rule's move in frame `fr` and carry the result back (every frame is its own inverse). -/
def playIn (fr : Frame4) (rule : CellSet → CellSet → Option Step) (x : Board) : Option Board :=
  let u := transform fr x
  match rule u.black u.gray with
  | none => none
  | some m => some (transform fr (m.play u))

/-- The rule's move, read in the first frame of I, L, H, R that carries Black onto a shape. -/
def eMove (x : Board) : Option Board :=
  match frameOf eShapes x.black with
  | none => none
  | some fr => playIn fr eRule x

def eTarget (x : Board) : Board := (eMove x).getD x

/-- The rule applies, its move is an actual move, and it lands on a closing. -/
def eGood (x : Board) : Bool :=
  (eMove x).isSome && (RSource.targets x).contains (eTarget x) && closes (eTarget x)

/-! ## 2.4. K_E and H_L -/

/-- EL1–EL6, Black to move. -/
def keRows : List (List Cell10 × List Cell10) :=
  [([a,b,h], [g,i,j]), ([a,b,j], [d,h,i]), ([a,c,h], [g,i,j]),
   ([a,d,j], [b,h,i]), ([a,d,j], [c,h,i]), ([a,d,j], [g,h,i])]

def keBoards : List Board := boardsIn Frame4.all keRows .first

def inKE (x : Board) : Bool := keBoards.contains x

/-- Gray's table: the reply after the centre escape of EL1–EL6 (six rows), and fj→bf after H_L's
a→d. -/
def keGray : List (List Cell10 × List Cell10 × List Cell10) :=
  [([a,b,e], [g,i,j], [f,g,j]),   -- EL1 h→e, then i→f
   ([a,b,f], [d,h,i], [e,h,i]),   -- EL2 j→f, then d→e
   ([a,c,e], [g,i,j], [f,g,j]),   -- EL3 h→e, then i→f (H_L)
   ([a,d,f], [b,h,i], [e,h,i]),   -- EL4 j→f, then b→e
   ([a,d,f], [c,h,i], [c,e,h]),   -- EL5 j→f, then i→e
   ([a,d,f], [g,h,i], [e,g,h]),   -- EL6 j→f, then i→e
   ([c,d,e], [f,g,j], [b,f,g])]   -- H_L a→d, then fj→bf

def keMoves : List (Board × Board) := grayIn Frame4.all keGray

/-! ## 2.5–2.6. The checks on E -/

/-- Theorem E-DIRECT at one board. -/
def eCheck (x : Board) : Bool := !isE x || RMemory.immediate x || inKE x || eGood x

/-- Lemma EF at one board: without W0, no waiting move reaches the colour swap of K_E. -/
def efCheck (x : Board) : Bool :=
  !isE x || RMemory.immediate x ||
    (RSource.targets x).all fun l => !isE l.swapColors || !inKE l.swapColors

/-! ## 3. B -/

/-- A Black turn of B: Black holds one centre, Gray none. -/
def isB (x : Board) : Bool :=
  Rules.liveBoard x && x.turn == .first && RMemory.oneCenter x.black && !x.gray.has e && !x.gray.has f

/-- 3.1: the sixteen shapes (the thirty candidates) of Theorem 11 in the e-frame. -/
def t11Rows : List (List Cell10 × List Cell10) :=
  [([a,e,h], [c,d,g]), ([a,e,h], [c,d,j]), ([a,e,h], [c,g,j]),
   ([a,d,e], [b,c,g]), ([a,d,e], [b,c,h]), ([a,d,e], [b,c,j]),
   ([a,e,g], [b,c,d]), ([a,e,g], [b,c,h]), ([a,e,g], [b,c,j]),
   ([a,e,i], [b,c,d]), ([a,e,i], [b,c,g]), ([a,e,i], [b,c,h]), ([a,e,i], [b,c,j]),
   ([a,e,j], [b,c,d]), ([a,e,j], [b,c,g]), ([a,e,j], [b,c,h])]

def candidates : List Board := boardsIn Frame4.all t11Rows .first

/-- Theorem 11 at one board. -/
def t11Check (x : Board) : Bool :=
  !isB x || RMemory.immediate x || entry .first x || candidates.contains x

/-- 3.2: Black's table, the first moves of BX1–BX6 and the second moves of BX1 and BX5. -/
def bxRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([a,d,e], [b,c,j], [d,e,i]),   -- BX1 ae→ei
   ([a,e,h], [c,d,g], [a,f,i]),   -- BX2 eh→fi
   ([a,e,h], [c,d,j], [a,f,i]),   -- BX3 eh→fi
   ([a,e,h], [c,g,j], [a,f,h]),   -- BX4 e→f
   ([b,e,h], [c,i,j], [b,d,e]),   -- BX5 h→d
   ([c,e,h], [a,i,j], [b,c,e]),   -- BX6 eh→be
   ([d,e,i], [f,g,j], [e,h,i]),   -- BX1 after bc→fg: d→h
   ([b,d,e], [c,f,g], [a,b,e])]   -- BX5 after ij→fg: d→a

def bxMoves : List (Board × Board) := blackIn Frame4.all bxRows

def bxWins : List Board := boardsIn Frame4.all (bxRows.take 6 |>.map fun (bl, gr, _) => (bl, gr)) .first

def bx7Boards : List Board := boardsIn Frame4.all [([b,e,h], [d,i,j])] .first

/-- 3.3: Black's rule on the nine, "a→d if d is empty, else ae→ei". -/
def nineRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([a,d,e], [b,c,g], [d,e,i]),   -- ae→ei
   ([a,d,e], [b,c,h], [d,e,i]),   -- ae→ei
   ([a,e,g], [b,c,d], [e,g,i]),   -- ae→ei
   ([a,e,j], [b,c,d], [e,i,j]),   -- ae→ei
   ([a,e,g], [b,c,h], [d,e,g]),   -- a→d
   ([a,e,g], [b,c,j], [d,e,g]),   -- a→d
   ([a,e,i], [b,c,g], [d,e,i]),   -- a→d
   ([a,e,i], [b,c,h], [d,e,i]),   -- a→d
   ([a,e,j], [b,c,g], [d,e,j])]   -- a→d

def nineMoves : List (Board × Board) := blackIn Frame4.all nineRows

def nineBoards : List Board := boardsIn Frame4.all (nineRows.map fun (bl, gr, _) => (bl, gr)) .first

/-- 3.3: Gray's rule at the thirteen arrivals of Black's escapes, "bc→ef after ae→dh, bc→fg at
dei/bch, b→f elsewhere". -/
def nineGrayRows : List (List Cell10 × List Cell10 × List Cell10) :=
  [([d,g,h], [b,c,j], [e,f,j]),   -- bc→ef
   ([d,h,i], [b,c,g], [e,f,g]),   -- bc→ef
   ([d,h,j], [b,c,g], [e,f,g]),   -- bc→ef
   ([d,e,i], [b,c,h], [f,g,h]),   -- bc→fg
   ([d,e,i], [b,c,g], [c,f,g]),   -- b→f
   ([e,g,i], [b,c,d], [c,d,f]),   -- b→f
   ([e,i,j], [b,c,d], [c,d,f]),   -- b→f
   ([d,e,j], [b,c,g], [c,f,g]),   -- b→f
   ([e,i,j], [b,c,g], [c,f,g]),   -- b→f
   ([d,e,g], [b,c,h], [c,f,h]),   -- b→f
   ([e,g,i], [b,c,h], [c,f,h]),   -- b→f
   ([d,e,g], [b,c,j], [c,f,j]),   -- b→f
   ([e,g,i], [b,c,j], [c,f,j])]   -- b→f

def nineGray : List (Board × Board) := grayIn Frame4.all nineGrayRows

/-- Corollary Q_B at one board. -/
def qbCheck (x : Board) : Bool := !isB x || bx7Boards.contains x || !quiet x

/-! ## The kernel check, one block per Black triple -/

def allCheck (x : Board) : Bool := eCheck x && efCheck x && t11Check x && qbCheck x


/-! ## Fast 10-bit bridge (`Abalone.XFoundation.Fast10`) -/

section Fast10Bridge
open Abalone.XFoundation.Fast10

/-- Encode a `Board` as `(blackMask, grayMask, turn)`. -/
def encBoard (x : Board) : Nat × Nat × Player := (x.black.encode, x.gray.encode, x.turn)

/-- Encode a list of boards into 10-bit triples. -/
def encBoards (bs : List Board) : List (Nat × Nat × Player) := bs.map encBoard

/-- Encode a table of board-to-board moves into 10-bit triples. -/
def encMoves (ms : List (Board × Board)) : List ((Nat × Nat × Player) × (Nat × Nat × Player)) :=
  ms.map fun m => (encBoard m.1, encBoard m.2)

theorem encBoard_inj {x y : Board} (h : encBoard x = encBoard y) : x = y := by
  rcases x with ⟨xb, xg, xt⟩
  rcases y with ⟨yb, yg, yt⟩
  simp only [encBoard, Prod.mk.injEq] at h
  rw [CellSet.encode_injective h.1, CellSet.encode_injective h.2.1, h.2.2]

theorem contains_encBoards (bs : List Board) (x : Board) :
    bs.contains x = (encBoards bs).contains (encBoard x) := by
  unfold encBoards
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, heq⟩ => encBoard_inj heq ▸ hy⟩

theorem all_encBoards (bs : List Board) (P : Board → Bool) (P10 : Nat × Nat × Player → Bool)
    (hP : ∀ x : Board, P x = P10 (encBoard x)) :
    bs.all P = (encBoards bs).all P10 := by
  unfold encBoards
  rw [List.all_map]
  apply List.all_congr rfl
  intro x; exact hP x

/-- Fast 10-bit `replyIn`. -/
def replyIn10 (ms : List ((Nat × Nat × Player) × (Nat × Nat × Player)))
    (bm gm : Nat) (tu : Player) : Option (Nat × Nat × Player) :=
  (ms.find? fun m => m.1 == (bm, gm, tu)).map Prod.snd

theorem replyIn10_eq (ms : List (Board × Board)) (u : Board) :
    (replyIn ms u).map encBoard = replyIn10 (encMoves ms) u.black.encode u.gray.encode u.turn := by
  unfold replyIn replyIn10 encMoves
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    have hbeq : (hd.1 == u) = (encBoard hd.1 == (u.black.encode, u.gray.encode, u.turn)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => by subst h; rfl, fun h => encBoard_inj h⟩
    rw [hbeq]
    cases (encBoard hd.1 == (u.black.encode, u.gray.encode, u.turn))
    · exact ih
    · rfl

/-- Fast 10-bit `closes`. -/
def closes10 (bm gm : Nat) (tu : Player) : Bool :=
  RBaseGates.centerSafe10 bm gm tu || decide (RBaseGates.level10 bm gm tu < RBaseGates.outside)

theorem closes10_eq (t : Board) :
    closes t = closes10 t.black.encode t.gray.encode t.turn := by
  unfold closes closes10
  rw [RBaseGates.centerSafe10_eq, RBaseGates.level10_eq]

/-- Fast 10-bit `entry`. -/
def entry10 (p : Player) (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == p && (if p == .first then safeCenter10 bm gm else safeCenter10 gm bm)

theorem entry10_eq (p : Player) (x : Board) :
    entry p x = entry10 p x.black.encode x.gray.encode x.turn := by
  unfold entry entry10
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
    by_cases htu : x.turn = p
    · have hown_eq : (if p == .first then safeCenter10 x.black.encode x.gray.encode
          else safeCenter10 x.gray.encode x.black.encode) =
          safeCenter10 (Rules.own x).encode (Rules.opponent x).encode := by
        cases hp : p <;> simp [Rules.own, Rules.opponent, htu, hp]
      simp only [hl10, htu, beq_self_eq_true, Bool.true_and, hown_eq]
      unfold safeCenter10
      apply RBaseGates.targets_any_eq10 hl
      intro pr hpr
      have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10_own x.turn hpr
      unfold safeArrival
      have hsf : (Player.second == Player.first) = false := rfl
      have hown10 : CenterWin.Owns p (decodeNext x.turn pr) = bothCenters10 pr.1 := by
        cases hp : p
        · dsimp only [CenterWin.Owns]; rw [bothCenters_eq, hb.2.2.2.2.1, htu, hp]; rfl
        · dsimp only [CenterWin.Owns]; rw [bothCenters_eq, hb.2.2.2.2.2, htu, hp]; rfl
      rw [hb.2.1, hb.2.2.2.1, hown10, immediate_eq, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, htu]
      cases p <;> simp only [Player.other, beq_self_eq_true, hsf, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    · have hbeq : (x.turn == p) = false := beq_false_of_ne htu
      simp only [hl10, hbeq, Bool.and_false, Bool.false_and]
      have hfalse : (succs10 (Rules.own x).encode (Rules.opponent x).encode).any (fun _ => false) = false := by
        apply List.any_eq_false.mpr; intro _ _; decide
      rw [RBaseGates.targets_any_eq10 hl (safeArrival p) (fun _ => false)]
      · exact hfalse
      · intro pr hpr
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10_own x.turn hpr
        have hne : x.turn.other ≠ p.other := by
          cases hx : x.turn <;> cases hp : p <;> simp_all [Player.other]
        simp [safeArrival, hb.2.2.2.1, beq_false_of_ne hne]

/-- Fast 10-bit `winWith`. -/
def winWith10 (p : Player) (ms : List ((Nat × Nat × Player) × (Nat × Nat × Player))) :
    Nat → Nat → Nat → Player → Bool
  | 0, bm, gm, tu =>
    tu == p && ((if tu == .first then imm10 bm gm else imm10 gm bm) || entry10 p bm gm tu)
  | n + 1, bm, gm, tu =>
    if tu = p then
      (if tu == .first then imm10 bm gm else imm10 gm bm) || entry10 p bm gm tu ||
        match replyIn10 ms bm gm tu with
        | none => false
        | some t =>
          live10 bm gm && (t.2.2 == tu.other) &&
            hasTarget10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)
              (if tu == .first then t.1 else t.2.1) (if tu == .first then t.2.1 else t.1) &&
            live10 t.1 t.2.1 && winWith10 p ms n t.1 t.2.1 t.2.2
    else
      if live10 bm gm then
        (succs10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)).all fun pr =>
          pr.2.2 &&
            winWith10 p ms n (if tu == .first then pr.1 else pr.2.1)
              (if tu == .first then pr.2.1 else pr.1) tu.other
      else true

theorem winWith10_eq (p : Player) (ms : List (Board × Board)) :
    ∀ (n : Nat) (x : Board),
      winWith p ms n x = winWith10 p (encMoves ms) n x.black.encode x.gray.encode x.turn
  | 0, x => by
    unfold winWith winWith10
    rw [immediate_eq, entry10_eq]
  | n + 1, x => by
    unfold winWith winWith10
    by_cases htu : x.turn = p
    · simp only [htu, ↓reduceIte]
      rw [immediate_eq, entry10_eq, htu]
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
          rw [RBaseGates.targets_contains_eq10 hl, liveBoard_eq, winWith10_eq p ms n t, hl10]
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
        rw [hb.2.1, winWith10_eq p ms n, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]

/-- Fast 10-bit `quiet`. -/
def quiet10 (bm gm : Nat) (tu : Player) : Bool :=
  !(if tu == .first then imm10 bm gm else imm10 gm bm) && winWith10 tu.other [] 1 bm gm tu

theorem quiet10_eq (x : Board) :
    quiet x = quiet10 x.black.encode x.gray.encode x.turn := by
  unfold quiet quiet10
  rw [immediate_eq, winWith10_eq]
  rfl

/-- Fast 10-bit `playIn`. -/
def playIn10 (fr : Frame4) (r10 : Nat → Nat → Option (Nat × Nat × Nat × Nat)) (bm gm : Nat) :
    Option (Nat × Nat) :=
  let ub := transform10 fr bm
  let ug := transform10 fr gm
  match r10 ub ug with
  | none => none
  | some m =>
    let res := RBaseGates.applyStepMasks10 m ub ug
    some (transform10 fr res.1, transform10 fr res.2)

theorem playIn10_eq (fr : Frame4) (r : CellSet → CellSet → Option Step)
    (r10 : Nat → Nat → Option (Nat × Nat × Nat × Nat))
    (hr : ∀ bl gr, (r bl gr).map RBaseGates.stepMasks = r10 bl.encode gr.encode)
    (x : Board) :
    (playIn fr r x).map encBoard =
      (playIn10 fr r10 x.black.encode x.gray.encode).map fun pr => (pr.1, pr.2, .second) := by
  unfold playIn playIn10
  dsimp only [transform]
  have h1 := hr (x.black.transform fr) (x.gray.transform fr)
  rw [transform_encode, transform_encode] at h1
  cases h2 : r (x.black.transform fr) (x.gray.transform fr) with
  | none => rw [h2] at h1; simp only [Option.map_none] at h1; rw [← h1]; rfl
  | some m =>
    rw [h2] at h1; simp only [Option.map_some] at h1; rw [← h1]
    dsimp only [Option.map_some, encBoard, transform, Step.play, RBaseGates.applyStepMasks10, RBaseGates.stepMasks]
    rw [transform_encode, transform_encode, replace_encode, replace_encode,
      transform_encode, transform_encode]

private def blackAnswer10 (ms : List ((Nat × Nat × Player) × (Nat × Nat × Player)))
    (bm gm : Nat) (tu : Player) : Bool :=
  match replyIn10 ms bm gm tu with
  | none => false
  | some t =>
    live10 bm gm && (t.2.2 == tu.other) &&
      hasTarget10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)
        (if tu == .first then t.1 else t.2.1) (if tu == .first then t.2.1 else t.1) &&
      closes10 t.1 t.2.1 t.2.2

private theorem blackAnswer10_eq (ms : List (Board × Board)) (x : Board) :
    blackAnswer ms x = blackAnswer10 (encMoves ms) x.black.encode x.gray.encode x.turn := by
  unfold blackAnswer blackAnswer10
  have hr := replyIn10_eq ms x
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
      rw [RBaseGates.targets_contains_eq10 hl, closes10_eq, hl10]
      cases hxt : x.turn <;> simp [Rules.own, Rules.opponent, hxt]

private def grayAnswer10 (ms : List ((Nat × Nat × Player) × (Nat × Nat × Player)))
    (bm gm : Nat) (tu : Player) : Bool :=
  (if tu == .first then imm10 bm gm else imm10 gm bm) ||
    match replyIn10 ms bm gm tu with
    | none => false
    | some y =>
      live10 bm gm && (y.2.2 == tu.other) &&
        hasTarget10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)
          (if tu == .first then y.1 else y.2.1) (if tu == .first then y.2.1 else y.1) &&
        closes10 y.2.1 y.1 y.2.2.other

private theorem grayAnswer10_eq (ms : List (Board × Board)) (z : Board) :
    grayAnswer ms z = grayAnswer10 (encMoves ms) z.black.encode z.gray.encode z.turn := by
  unfold grayAnswer grayAnswer10
  rw [immediate_eq]
  have hr := replyIn10_eq ms z
  cases h1 : replyIn ms z with
  | none => rw [h1] at hr; simp only [Option.map_none] at hr; rw [← hr]
  | some y =>
    rw [h1] at hr; simp only [Option.map_some] at hr; rw [← hr]
    dsimp only [encBoard]
    cases hl : Rules.liveBoard z with
    | false =>
      have hl10 : live10 z.black.encode z.gray.encode = false := by rw [← liveBoard_eq]; exact hl
      simp [RSource.targets, hl, hl10]
    | true =>
      have hl10 : live10 z.black.encode z.gray.encode = true := by rw [← liveBoard_eq]; exact hl
      rw [RBaseGates.targets_contains_eq10 hl, closes10_eq, hl10]
      cases hzt : z.turn <;> simp [Rules.own, Rules.opponent, Board.swapColors, hzt]

/-- Fast 10-bit `centersEmpty`. -/
def centersEmpty10 (bm gm : Nat) : Bool :=
  !(bm &&& 16 != 0) && !(bm &&& 32 != 0) && !(gm &&& 16 != 0) && !(gm &&& 32 != 0)

theorem centersEmpty10_eq (x : Board) :
    centersEmpty x = centersEmpty10 x.black.encode x.gray.encode := by
  unfold centersEmpty centersEmpty10
  have h1 : x.black.has e = (x.black.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black e
  have h2 : x.black.has f = (x.black.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.black f
  have h3 : x.gray.has e = (x.gray.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray e
  have h4 : x.gray.has f = (x.gray.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray f
  rw [h1, h2, h3, h4]

/-- Fast 10-bit `isE`. -/
def isE10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .first && centersEmpty10 bm gm

theorem isE10_eq (x : Board) : isE x = isE10 x.black.encode x.gray.encode x.turn := by
  unfold isE isE10; rw [liveBoard_eq, centersEmpty10_eq]

/-- Fast 10-bit `isB`. -/
def isB10 (bm gm : Nat) (tu : Player) : Bool :=
  live10 bm gm && tu == .first && oneCenter10 bm && !(gm &&& 16 != 0) && !(gm &&& 32 != 0)

theorem isB10_eq (x : Board) : isB x = isB10 x.black.encode x.gray.encode x.turn := by
  unfold isB isB10
  have h3 : x.gray.has e = (x.gray.encode &&& 16 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray e
  have h4 : x.gray.has f = (x.gray.encode &&& 32 != 0) := by simpa [hasCell10, Cell10.index] using hasCell10_eq x.gray f
  rw [liveBoard_eq, oneCenter_eq, h3, h4]

private def lineShapeMasks : List Nat := [7, 11, 67, 131, 259, 515]
private theorem lineShapeMasks_eq : lineShapes.map cellsMask = lineShapeMasks := by decide

private def eShapeMasks : List Nat :=
  [7, 11, 67, 131, 259, 515, 13, 133, 261, 73, 74, 138, 266, 522, 524, 137, 140]
private theorem eShapeMasks_eq : eShapes.map cellsMask = eShapeMasks := by decide

private def lineRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if lineShapeMasks.any (fun sh => bm == sh) then
    some <|
      if bm == 131 && gm == 776 then (128, 16, 0, 0)
      else if bm == 515 && gm == 448 then (512, 32, 0, 0)
      else (3, 48, 0, 0)
  else none

private theorem lineRule10_eq (bl gr : CellSet) :
    (lineRule bl gr).map RBaseGates.stepMasks = lineRule10 bl.encode gr.encode := by
  unfold lineRule lineRule10
  have hany : lineShapes.any (isWord bl) = lineShapeMasks.any (fun sh => bl.encode == sh) := by
    rw [← lineShapeMasks_eq, List.any_map]
    apply List.any_congr rfl
    intro xs; exact RBaseGates.isWord_eq10 bl xs
  rw [hany]
  simp only [RBaseGates.isWord_eq10, RBaseGates.option_map_if, Option.map_some, Option.map_none, RBaseGates.stepMasks_if]
  rfl

private def ee10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let H (bit : Nat) := gm &&& bit != 0
  if bm == 13 then some (if gm == 578 || gm == 832 then (4, 32, 0, 0) else (8, 16, 0, 0))
  else if bm == 133 then some (if gm == 578 then (1, 16, 0, 0) else (128, 16, 0, 0))
  else if bm == 261 then some (if gm == 578 then (256, 32, 0, 0) else (256, 16, 0, 0))
  else if bm == 73 then some (1, 16, 0, 0)
  else if bm == 74 then some (2, 16, 0, 0)
  else if bm == 138 then some (128, 16, 0, 0)
  else if bm == 266 then some (256, 16, 0, 0)
  else if bm == 522 then some (512, 32, 0, 0)
  else if bm == 524 then some (if H 1 && H 2 then (4, 32, 0, 0) else (512, 32, 0, 0))
  else if bm == 137 then some (if gm == 578 || (H 2 && H 4) then (1, 16, 0, 0) else (128, 16, 0, 0))
  else if bm == 140 then some <|
    if gm == 322 || gm == 770 then (136, 17, 0, 0) else if gm == 578 then (4, 32, 0, 0) else (128, 16, 0, 0)
  else none

private theorem ee10_eq (bl gr : CellSet) :
    (eeRule bl gr).map RBaseGates.stepMasks = ee10 bl.encode gr.encode := by
  unfold eeRule ee10
  have hcell : ∀ cell : Cell10, gr.has cell = (gr.encode &&& (1 <<< cell.index) != 0) :=
    fun cell => hasCell10_eq gr cell
  simp only [RBaseGates.isWord_eq10, hcell, RBaseGates.option_map_if, Option.map_some, Option.map_none, RBaseGates.stepMasks_if]
  rfl

private def eRule10 (bm gm : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match lineRule10 bm gm with
  | some m => some m
  | none => ee10 bm gm

private theorem eRule10_eq (bl gr : CellSet) :
    (eRule bl gr).map RBaseGates.stepMasks = eRule10 bl.encode gr.encode := by
  unfold eRule eRule10
  have h1 := lineRule10_eq bl gr
  have h2 := ee10_eq bl gr
  cases hc : lineRule bl gr with
  | some m => rw [hc] at h1; simp [← h1]
  | none => rw [hc] at h1; simp only [Option.map_none] at h1; rw [← h1, ← h2]

private def eMove10 (bm gm : Nat) : Option (Nat × Nat) :=
  match RBaseGates.frameOf10 eShapeMasks bm with
  | none => none
  | some fr => playIn10 fr eRule10 bm gm

private theorem eMove10_eq (x : Board) :
    (eMove x).map encBoard = (eMove10 x.black.encode x.gray.encode).map fun pr => (pr.1, pr.2, .second) := by
  unfold eMove eMove10
  rw [RBaseGates.frameOf10_eq, eShapeMasks_eq]
  cases RBaseGates.frameOf10 eShapeMasks x.black.encode with
  | none => rfl
  | some fr => exact playIn10_eq fr eRule eRule10 eRule10_eq x

private def eGood10 (bm gm : Nat) : Bool :=
  match eMove10 bm gm with
  | none => false
  | some pr => live10 bm gm && hasTarget10 bm gm pr.1 pr.2 && closes10 pr.1 pr.2 .second

private theorem eGood10_eq (bl gr : CellSet) :
    eGood ⟨bl, gr, .first⟩ = eGood10 bl.encode gr.encode := by
  unfold eGood eTarget eGood10
  have hm := eMove10_eq ⟨bl, gr, .first⟩
  cases h1 : eMove ⟨bl, gr, .first⟩ with
  | none => rw [h1] at hm; simp only [Option.map_none] at hm; cases h2 : eMove10 bl.encode gr.encode <;> simp [h2] at hm ⊢
  | some t =>
    rw [h1] at hm; simp only [Option.map_some] at hm
    cases h2 : eMove10 bl.encode gr.encode with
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

/-- Encoded `keBoards`, `candidates`, `bx7Boards`, `bxWins`, `nineBoards`, `qBoards`, and move tables. -/
def keBoards10 : List (Nat × Nat × Player) := [(131, 832, .first), (518, 392, .first), (385, 70, .first), (772, 11, .first), (515, 392, .first), (134, 832, .first), (388, 11, .first), (769, 70, .first), (133, 832, .first), (517, 392, .first), (641, 70, .first), (644, 11, .first), (521, 386, .first), (196, 770, .first), (140, 259, .first), (577, 262, .first), (521, 388, .first), (196, 769, .first), (140, 515, .first), (577, 134, .first), (521, 448, .first), (196, 776, .first), (140, 67, .first), (577, 14, .first)]
theorem keBoards10_eq : encBoards keBoards = keBoards10 := by decide

def candidates10 : List (Nat × Nat × Player) := [(145, 76, .first), (548, 73, .first), (145, 584, .first), (548, 200, .first), (145, 524, .first), (548, 193, .first), (145, 524, .first), (548, 193, .first), (145, 580, .first), (548, 137, .first), (145, 580, .first), (548, 137, .first), (25, 70, .first), (100, 11, .first), (152, 832, .first), (608, 392, .first), (25, 134, .first), (100, 515, .first), (152, 769, .first), (608, 388, .first), (25, 518, .first), (100, 131, .first), (152, 772, .first), (608, 385, .first), (81, 14, .first), (44, 67, .first), (208, 776, .first), (552, 448, .first), (81, 134, .first), (44, 515, .first), (208, 769, .first), (552, 388, .first), (81, 518, .first), (44, 131, .first), (208, 772, .first), (552, 385, .first), (273, 14, .first), (292, 67, .first), (146, 776, .first), (546, 448, .first), (273, 70, .first), (292, 11, .first), (146, 832, .first), (546, 392, .first), (273, 134, .first), (292, 515, .first), (146, 769, .first), (546, 388, .first), (273, 518, .first), (292, 131, .first), (146, 772, .first), (546, 385, .first), (529, 14, .first), (164, 67, .first), (148, 776, .first), (545, 448, .first), (529, 70, .first), (164, 11, .first), (148, 832, .first), (545, 392, .first), (529, 134, .first), (164, 515, .first), (148, 769, .first), (545, 388, .first)]
private theorem candidates10_eq : encBoards candidates = candidates10 := by decide

def bx7Boards10 : List (Nat × Nat × Player) := [(146, 776, .first), (546, 448, .first), (273, 14, .first), (292, 67, .first)]
theorem bx7Boards10_eq : encBoards bx7Boards = bx7Boards10 := by decide

def bxWins10 : List (Nat × Nat × Player) := [(25, 518, .first), (100, 131, .first), (152, 772, .first), (608, 385, .first), (145, 76, .first), (548, 73, .first), (145, 584, .first), (548, 200, .first), (145, 524, .first), (548, 193, .first), (145, 524, .first), (548, 193, .first), (145, 580, .first), (548, 137, .first), (145, 580, .first), (548, 137, .first), (146, 772, .first), (546, 385, .first), (273, 518, .first), (292, 131, .first), (148, 769, .first), (545, 388, .first), (529, 134, .first), (164, 515, .first)]
theorem bxWins10_eq : encBoards bxWins = bxWins10 := by decide

private def nineBoards10 : List (Nat × Nat × Player) := [(25, 70, .first), (100, 11, .first), (152, 832, .first), (608, 392, .first), (25, 134, .first), (100, 515, .first), (152, 769, .first), (608, 388, .first), (81, 14, .first), (44, 67, .first), (208, 776, .first), (552, 448, .first), (529, 14, .first), (164, 67, .first), (148, 776, .first), (545, 448, .first), (81, 134, .first), (44, 515, .first), (208, 769, .first), (552, 388, .first), (81, 518, .first), (44, 131, .first), (208, 772, .first), (552, 385, .first), (273, 70, .first), (292, 11, .first), (146, 832, .first), (546, 392, .first), (273, 134, .first), (292, 515, .first), (146, 769, .first), (546, 388, .first), (529, 70, .first), (164, 11, .first), (148, 832, .first), (545, 392, .first)]
private theorem nineBoards10_eq : encBoards nineBoards = nineBoards10 := by decide

private def qBoards10 : List (Nat × Nat × Player) := [(19, 608, .first), (38, 152, .first), (400, 100, .first), (800, 25, .first), (35, 400, .first), (22, 800, .first), (416, 19, .first), (784, 38, .first), (41, 400, .first), (84, 800, .first), (168, 19, .first), (592, 38, .first), (41, 148, .first), (84, 545, .first), (168, 529, .first), (592, 164, .first), (41, 208, .first), (84, 552, .first), (168, 81, .first), (592, 44, .first), (28, 98, .first), (97, 26, .first), (536, 352, .first), (224, 280, .first), (289, 76, .second), (276, 73, .second), (162, 584, .second), (530, 200, .second), (289, 524, .second), (276, 193, .second), (162, 524, .second), (530, 193, .second), (161, 580, .second), (532, 137, .second), (161, 580, .second), (532, 137, .second), (22, 769, .second), (35, 388, .second), (784, 134, .second), (416, 515, .second), (400, 608, .second), (800, 152, .second), (19, 100, .second), (38, 25, .second), (19, 100, .second), (38, 25, .second), (400, 608, .second), (800, 152, .second), (146, 776, .first), (546, 448, .first), (273, 14, .first), (292, 67, .first)]
private theorem qBoards10_eq : encBoards qBoards = qBoards10 := by decide

private def keMoves10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((19, 832, .second), (19, 608, .first)), ((38, 392, .second), (38, 152, .first)), ((400, 70, .second), (400, 100, .first)), ((800, 11, .second), (800, 25, .first)), ((35, 392, .second), (35, 400, .first)), ((22, 832, .second), (22, 800, .first)), ((416, 11, .second), (416, 19, .first)), ((784, 70, .second), (784, 38, .first)), ((21, 832, .second), (21, 608, .first)), ((37, 392, .second), (37, 152, .first)), ((656, 70, .second), (656, 100, .first)), ((672, 11, .second), (672, 25, .first)), ((41, 386, .second), (41, 400, .first)), ((84, 770, .second), (84, 800, .first)), ((168, 259, .second), (168, 19, .first)), ((592, 262, .second), (592, 38, .first)), ((41, 388, .second), (41, 148, .first)), ((84, 769, .second), (84, 545, .first)), ((168, 515, .second), (168, 529, .first)), ((592, 134, .second), (592, 164, .first)), ((41, 448, .second), (41, 208, .first)), ((84, 776, .second), (84, 552, .first)), ((168, 67, .second), (168, 81, .first)), ((592, 14, .second), (592, 44, .first)), ((28, 608, .second), (28, 98, .first)), ((97, 152, .second), (97, 26, .first)), ((536, 100, .second), (536, 352, .first)), ((224, 25, .second), (224, 280, .first))]
private theorem keMoves10_eq : encMoves keMoves = keMoves10 := by decide

def bxMoves10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((25, 518, .first), (280, 518, .second)), ((100, 131, .first), (352, 131, .second)), ((152, 772, .first), (26, 772, .second)), ((608, 385, .first), (98, 385, .second)), ((145, 76, .first), (289, 76, .second)), ((548, 73, .first), (276, 73, .second)), ((145, 584, .first), (162, 584, .second)), ((548, 200, .first), (530, 200, .second)), ((145, 524, .first), (289, 524, .second)), ((548, 193, .first), (276, 193, .second)), ((145, 524, .first), (162, 524, .second)), ((548, 193, .first), (530, 193, .second)), ((145, 580, .first), (161, 580, .second)), ((548, 137, .first), (532, 137, .second)), ((145, 580, .first), (161, 580, .second)), ((548, 137, .first), (532, 137, .second)), ((146, 772, .first), (26, 772, .second)), ((546, 385, .first), (98, 385, .second)), ((273, 518, .first), (280, 518, .second)), ((292, 131, .first), (352, 131, .second)), ((148, 769, .first), (22, 769, .second)), ((545, 388, .first), (35, 388, .second)), ((529, 134, .first), (784, 134, .second)), ((164, 515, .first), (416, 515, .second)), ((280, 608, .first), (400, 608, .second)), ((352, 152, .first), (800, 152, .second)), ((26, 100, .first), (19, 100, .second)), ((98, 25, .first), (38, 25, .second)), ((26, 100, .first), (19, 100, .second)), ((98, 25, .first), (38, 25, .second)), ((280, 608, .first), (400, 608, .second)), ((352, 152, .first), (800, 152, .second))]
theorem bxMoves10_eq : encMoves bxMoves = bxMoves10 := by decide

private def nineMoves10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((25, 70, .first), (280, 70, .second)), ((100, 11, .first), (352, 11, .second)), ((152, 832, .first), (26, 832, .second)), ((608, 392, .first), (98, 392, .second)), ((25, 134, .first), (280, 134, .second)), ((100, 515, .first), (352, 515, .second)), ((152, 769, .first), (26, 769, .second)), ((608, 388, .first), (98, 388, .second)), ((81, 14, .first), (336, 14, .second)), ((44, 67, .first), (296, 67, .second)), ((208, 776, .first), (82, 776, .second)), ((552, 448, .first), (42, 448, .second)), ((529, 14, .first), (784, 14, .second)), ((164, 67, .first), (416, 67, .second)), ((148, 776, .first), (22, 776, .second)), ((545, 448, .first), (35, 448, .second)), ((81, 134, .first), (88, 134, .second)), ((44, 515, .first), (104, 515, .second)), ((208, 769, .first), (88, 769, .second)), ((552, 388, .first), (104, 388, .second)), ((81, 518, .first), (88, 518, .second)), ((44, 131, .first), (104, 131, .second)), ((208, 772, .first), (88, 772, .second)), ((552, 385, .first), (104, 385, .second)), ((273, 70, .first), (280, 70, .second)), ((292, 11, .first), (352, 11, .second)), ((146, 832, .first), (26, 832, .second)), ((546, 392, .first), (98, 392, .second)), ((273, 134, .first), (280, 134, .second)), ((292, 515, .first), (352, 515, .second)), ((146, 769, .first), (26, 769, .second)), ((546, 388, .first), (98, 388, .second)), ((529, 70, .first), (536, 70, .second)), ((164, 11, .first), (224, 11, .second)), ((148, 832, .first), (28, 832, .second)), ((545, 392, .first), (97, 392, .second))]
private theorem nineMoves10_eq : encMoves nineMoves = nineMoves10 := by decide

private def nineGray10 : List ((Nat × Nat × Player) × (Nat × Nat × Player)) := [((200, 518, .second), (200, 560, .first)), ((584, 131, .second), (584, 176, .first)), ((73, 772, .second), (73, 52, .first)), ((76, 385, .second), (76, 49, .first)), ((392, 70, .second), (392, 112, .first)), ((832, 11, .second), (832, 56, .first)), ((11, 832, .second), (11, 112, .first)), ((70, 392, .second), (70, 56, .first)), ((648, 70, .second), (648, 112, .first)), ((704, 11, .second), (704, 56, .first)), ((13, 832, .second), (13, 112, .first)), ((69, 392, .second), (69, 56, .first)), ((280, 134, .second), (280, 224, .first)), ((352, 515, .second), (352, 536, .first)), ((26, 769, .second), (26, 97, .first)), ((98, 388, .second), (98, 28, .first)), ((280, 70, .second), (280, 100, .first)), ((352, 11, .second), (352, 25, .first)), ((26, 832, .second), (26, 608, .first)), ((98, 392, .second), (98, 152, .first)), ((336, 14, .second), (336, 44, .first)), ((296, 67, .second), (296, 81, .first)), ((82, 776, .second), (82, 552, .first)), ((42, 448, .second), (42, 208, .first)), ((784, 14, .second), (784, 44, .first)), ((416, 67, .second), (416, 81, .first)), ((22, 776, .second), (22, 552, .first)), ((35, 448, .second), (35, 208, .first)), ((536, 70, .second), (536, 100, .first)), ((224, 11, .second), (224, 25, .first)), ((28, 832, .second), (28, 608, .first)), ((97, 392, .second), (97, 152, .first)), ((784, 70, .second), (784, 100, .first)), ((416, 11, .second), (416, 25, .first)), ((22, 832, .second), (22, 608, .first)), ((35, 392, .second), (35, 152, .first)), ((88, 134, .second), (88, 164, .first)), ((104, 515, .second), (104, 529, .first)), ((88, 769, .second), (88, 545, .first)), ((104, 388, .second), (104, 148, .first)), ((336, 134, .second), (336, 164, .first)), ((296, 515, .second), (296, 529, .first)), ((82, 769, .second), (82, 545, .first)), ((42, 388, .second), (42, 148, .first)), ((88, 518, .second), (88, 548, .first)), ((104, 131, .second), (104, 145, .first)), ((88, 772, .second), (88, 548, .first)), ((104, 385, .second), (104, 145, .first)), ((336, 518, .second), (336, 548, .first)), ((296, 131, .second), (296, 145, .first)), ((82, 772, .second), (82, 548, .first)), ((42, 385, .second), (42, 145, .first))]
private theorem nineGray10_eq : encMoves nineGray = nineGray10 := by decide

theorem inKE10_eq (x : Board) :
    inKE x = keBoards10.contains (x.black.encode, x.gray.encode, x.turn) := by
  unfold inKE; rw [contains_encBoards, keBoards10_eq]; rfl

private def eCheck10 (bm gm : Nat) : Bool :=
  !isE10 bm gm .first || imm10 bm gm || keBoards10.contains (bm, gm, .first) || eGood10 bm gm

private def efCheck10 (bm gm : Nat) : Bool :=
  !isE10 bm gm .first || imm10 bm gm ||
    (succs10 bm gm).all fun pr => !isE10 pr.2.1 pr.1 .first || !keBoards10.contains (pr.2.1, pr.1, .first)

private def t11Check10 (bm gm : Nat) : Bool :=
  !isB10 bm gm .first || imm10 bm gm || entry10 .first bm gm .first || candidates10.contains (bm, gm, .first)

private def qbCheck10 (bm gm : Nat) : Bool :=
  !isB10 bm gm .first || bx7Boards10.contains (bm, gm, .first) || !quiet10 bm gm .first

private def allCheck10 (bm gm : Nat) : Bool :=
  eCheck10 bm gm && efCheck10 bm gm && t11Check10 bm gm && qbCheck10 bm gm

private theorem allCheck10_first_eq (bl gr : CellSet) :
    allCheck ⟨bl, gr, .first⟩ = allCheck10 bl.encode gr.encode := by
  unfold allCheck allCheck10
  have he : eCheck ⟨bl, gr, .first⟩ = eCheck10 bl.encode gr.encode := by
    unfold eCheck eCheck10
    rw [isE10_eq, immediate_first_eq, inKE10_eq, eGood10_eq]
  have hef : efCheck ⟨bl, gr, .first⟩ = efCheck10 bl.encode gr.encode := by
    unfold efCheck efCheck10
    rw [isE10_eq, immediate_first_eq]
    cases hl : Rules.liveBoard ⟨bl, gr, .first⟩ with
    | false =>
      have hl10 : live10 bl.encode gr.encode = false := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      simp [isE10, hl10]
    | true =>
      have hl10 : live10 bl.encode gr.encode = true := by rw [← liveBoard_eq ⟨bl, gr, .first⟩]; exact hl
      congr 1
      apply RBaseGates.targets_all_eq10 hl
      intro pr hpr
      have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 .first hpr
      rw [isE10_eq, inKE10_eq]
      simp only [Board.swapColors, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, Player.other, beq_self_eq_true, ↓reduceIte]
  have ht11 : t11Check ⟨bl, gr, .first⟩ = t11Check10 bl.encode gr.encode := by
    unfold t11Check t11Check10
    rw [isB10_eq, immediate_first_eq, entry10_eq, contains_encBoards, candidates10_eq]; rfl
  have hqb : qbCheck ⟨bl, gr, .first⟩ = qbCheck10 bl.encode gr.encode := by
    unfold qbCheck qbCheck10
    rw [isB10_eq, contains_encBoards, bx7Boards10_eq, quiet10_eq]; rfl
  rw [he, hef, ht11, hqb]

private theorem allCheck_second_true (bl gr : CellSet) :
    allCheck ⟨bl, gr, .second⟩ = true := by
  simp [allCheck, eCheck, efCheck, t11Check, qbCheck, isE, isB]

private theorem rowAll_allCheck_ofList (xs : List Cell10) :
    RBaseGates.rowAll allCheck (CellSet.ofList xs) =
      tripleMasks.all (fun gm => allCheck10 (cellsMask xs) gm) :=
  RBaseGates.rowAll_first_ofList_eq10 allCheck allCheck10 allCheck10_first_eq allCheck_second_true xs

private theorem q_check_eq10 :
    qBoards.all (fun x => Rules.liveBoard x && quiet x) =
      qBoards10.all (fun x => live10 x.1 x.2.1 && quiet10 x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && quiet10 x.1 x.2.1 x.2.2), qBoards10_eq]
  intro x; rw [liveBoard_eq, quiet10_eq]; rfl

private theorem ke_check_eq10 :
    keBoards.all (fun x => Rules.liveBoard x && winWith .second keMoves 5 x) =
      keBoards10.all (fun x => live10 x.1 x.2.1 && winWith10 .second keMoves10 5 x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winWith10 .second keMoves10 5 x.1 x.2.1 x.2.2), keBoards10_eq]
  intro x; rw [liveBoard_eq, winWith10_eq, keMoves10_eq]; rfl

private theorem hl_check_eq10 :
    winWith .second keMoves 3 (board [a,c,e] [f,g,j] .first) =
      winWith10 .second keMoves10 3 21 608 .first := by
  have hb : (board [a,c,e] [f,g,j] .first).black.encode = 21 := by decide
  have hg : (board [a,c,e] [f,g,j] .first).gray.encode = 608 := by decide
  have ht : (board [a,c,e] [f,g,j] .first).turn = .first := rfl
  rw [winWith10_eq, keMoves10_eq, hb, hg, ht]

private theorem bx_check_eq10 :
    (bxWins.all (fun x => Rules.liveBoard x && winWith .first bxMoves 4 x) &&
      bx7Boards.all (fun x => Rules.liveBoard x && x.turn == .first && quiet x)) =
    (bxWins10.all (fun x => live10 x.1 x.2.1 && winWith10 .first bxMoves10 4 x.1 x.2.1 x.2.2) &&
      bx7Boards10.all (fun x => live10 x.1 x.2.1 && x.2.2 == .first && quiet10 x.1 x.2.1 x.2.2)) := by
  have h1 : bxWins.all (fun x => Rules.liveBoard x && winWith .first bxMoves 4 x) =
      bxWins10.all (fun x => live10 x.1 x.2.1 && winWith10 .first bxMoves10 4 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && winWith10 .first bxMoves10 4 x.1 x.2.1 x.2.2), bxWins10_eq]
    intro x; rw [liveBoard_eq, winWith10_eq, bxMoves10_eq]; rfl
  have h2 : bx7Boards.all (fun x => Rules.liveBoard x && x.turn == .first && quiet x) =
      bx7Boards10.all (fun x => live10 x.1 x.2.1 && x.2.2 == .first && quiet10 x.1 x.2.1 x.2.2) := by
    rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && x.2.2 == .first && quiet10 x.1 x.2.1 x.2.2), bx7Boards10_eq]
    intro x; rw [liveBoard_eq, quiet10_eq]; rfl
  rw [h1, h2]

private theorem nine_check_eq10 :
    nineBoards.all (fun x => Rules.liveBoard x && x.turn == .first &&
      blackAnswer nineMoves x &&
      (RSource.targets x).all fun z => Rules.liveBoard z && grayAnswer nineGray z) =
    nineBoards10.all (fun x => live10 x.1 x.2.1 && x.2.2 == .first &&
      blackAnswer10 nineMoves10 x.1 x.2.1 x.2.2 &&
      (succs10 x.1 x.2.1).all fun pr => pr.2.2 && grayAnswer10 nineGray10 pr.1 pr.2.1 .second) := by
  rw [all_encBoards _ _ (fun x => live10 x.1 x.2.1 && x.2.2 == .first &&
      blackAnswer10 nineMoves10 x.1 x.2.1 x.2.2 &&
      (succs10 x.1 x.2.1).all fun pr => pr.2.2 && grayAnswer10 nineGray10 pr.1 pr.2.1 .second), nineBoards10_eq]
  intro x
  dsimp only [encBoard]
  rw [liveBoard_eq, blackAnswer10_eq, nineMoves10_eq]
  cases hl : live10 x.black.encode x.gray.encode with
  | false => simp
  | true =>
    cases ht : x.turn with
    | second =>
      have hsf : (Player.second == Player.first) = false := rfl
      simp only [hsf, Bool.and_false, Bool.false_and]
    | first =>
      have hlive : Rules.liveBoard x = true := by rw [liveBoard_eq]; exact hl
      have hown : Rules.own x = x.black := by unfold Rules.own; simp [ht]
      have hopp : Rules.opponent x = x.gray := by unfold Rules.opponent; simp [ht]
      simp only [beq_self_eq_true, Bool.true_and]
      congr 1
      rw [RBaseGates.targets_all_eq10 hlive _ (fun pr => pr.2.2 && grayAnswer10 nineGray10 pr.1 pr.2.1 .second)]
      · rw [hown, hopp]
      · intro pr hpr
        rw [hown, hopp] at hpr
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl .first hpr
        rw [ht]
        rw [hb.2.1, grayAnswer10_eq, nineGray10_eq, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
        rfl

private theorem candidates_exact_eq10 :
    candidates.all (fun x => isB x && !RMemory.immediate x && !entry .first x) =
      candidates10.all (fun x => isB10 x.1 x.2.1 x.2.2 &&
        !(if x.2.2 == .first then imm10 x.1 x.2.1 else imm10 x.2.1 x.1) &&
        !entry10 .first x.1 x.2.1 x.2.2) := by
  rw [all_encBoards _ _ (fun x => isB10 x.1 x.2.1 x.2.2 &&
        !(if x.2.2 == .first then imm10 x.1 x.2.1 else imm10 x.2.1 x.1) &&
        !entry10 .first x.1 x.2.1 x.2.2), candidates10_eq]
  intro x; rw [isB10_eq, immediate_eq, entry10_eq]; rfl

end Fast10Bridge

set_option maxRecDepth 100000 in
theorem k_abc : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,c]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abd : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,d]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abe : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abf : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abg : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abh : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abi : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_abj : RBaseGates.rowAll allCheck (CellSet.ofList [a,b,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acd : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,d]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ace : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acf : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acg : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ach : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aci : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_acj : RBaseGates.rowAll allCheck (CellSet.ofList [a,c,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ade : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adf : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adg : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adh : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adi : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_adj : RBaseGates.rowAll allCheck (CellSet.ofList [a,d,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aef : RBaseGates.rowAll allCheck (CellSet.ofList [a,e,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeg : RBaseGates.rowAll allCheck (CellSet.ofList [a,e,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aeh : RBaseGates.rowAll allCheck (CellSet.ofList [a,e,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aei : RBaseGates.rowAll allCheck (CellSet.ofList [a,e,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aej : RBaseGates.rowAll allCheck (CellSet.ofList [a,e,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afg : RBaseGates.rowAll allCheck (CellSet.ofList [a,f,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afh : RBaseGates.rowAll allCheck (CellSet.ofList [a,f,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afi : RBaseGates.rowAll allCheck (CellSet.ofList [a,f,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_afj : RBaseGates.rowAll allCheck (CellSet.ofList [a,f,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agh : RBaseGates.rowAll allCheck (CellSet.ofList [a,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agi : RBaseGates.rowAll allCheck (CellSet.ofList [a,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_agj : RBaseGates.rowAll allCheck (CellSet.ofList [a,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahi : RBaseGates.rowAll allCheck (CellSet.ofList [a,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ahj : RBaseGates.rowAll allCheck (CellSet.ofList [a,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_aij : RBaseGates.rowAll allCheck (CellSet.ofList [a,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcd : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,d]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bce : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcf : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcg : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bch : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bci : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bcj : RBaseGates.rowAll allCheck (CellSet.ofList [b,c,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bde : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdf : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdg : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdh : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdi : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bdj : RBaseGates.rowAll allCheck (CellSet.ofList [b,d,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bef : RBaseGates.rowAll allCheck (CellSet.ofList [b,e,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beg : RBaseGates.rowAll allCheck (CellSet.ofList [b,e,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_beh : RBaseGates.rowAll allCheck (CellSet.ofList [b,e,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bei : RBaseGates.rowAll allCheck (CellSet.ofList [b,e,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bej : RBaseGates.rowAll allCheck (CellSet.ofList [b,e,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfg : RBaseGates.rowAll allCheck (CellSet.ofList [b,f,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfh : RBaseGates.rowAll allCheck (CellSet.ofList [b,f,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfi : RBaseGates.rowAll allCheck (CellSet.ofList [b,f,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bfj : RBaseGates.rowAll allCheck (CellSet.ofList [b,f,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgh : RBaseGates.rowAll allCheck (CellSet.ofList [b,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgi : RBaseGates.rowAll allCheck (CellSet.ofList [b,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bgj : RBaseGates.rowAll allCheck (CellSet.ofList [b,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhi : RBaseGates.rowAll allCheck (CellSet.ofList [b,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bhj : RBaseGates.rowAll allCheck (CellSet.ofList [b,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_bij : RBaseGates.rowAll allCheck (CellSet.ofList [b,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cde : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,e]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdf : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdg : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdh : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdi : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cdj : RBaseGates.rowAll allCheck (CellSet.ofList [c,d,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cef : RBaseGates.rowAll allCheck (CellSet.ofList [c,e,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceg : RBaseGates.rowAll allCheck (CellSet.ofList [c,e,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ceh : RBaseGates.rowAll allCheck (CellSet.ofList [c,e,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cei : RBaseGates.rowAll allCheck (CellSet.ofList [c,e,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cej : RBaseGates.rowAll allCheck (CellSet.ofList [c,e,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfg : RBaseGates.rowAll allCheck (CellSet.ofList [c,f,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfh : RBaseGates.rowAll allCheck (CellSet.ofList [c,f,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfi : RBaseGates.rowAll allCheck (CellSet.ofList [c,f,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cfj : RBaseGates.rowAll allCheck (CellSet.ofList [c,f,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgh : RBaseGates.rowAll allCheck (CellSet.ofList [c,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgi : RBaseGates.rowAll allCheck (CellSet.ofList [c,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cgj : RBaseGates.rowAll allCheck (CellSet.ofList [c,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chi : RBaseGates.rowAll allCheck (CellSet.ofList [c,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_chj : RBaseGates.rowAll allCheck (CellSet.ofList [c,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_cij : RBaseGates.rowAll allCheck (CellSet.ofList [c,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_def : RBaseGates.rowAll allCheck (CellSet.ofList [d,e,f]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deg : RBaseGates.rowAll allCheck (CellSet.ofList [d,e,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_deh : RBaseGates.rowAll allCheck (CellSet.ofList [d,e,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dei : RBaseGates.rowAll allCheck (CellSet.ofList [d,e,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dej : RBaseGates.rowAll allCheck (CellSet.ofList [d,e,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfg : RBaseGates.rowAll allCheck (CellSet.ofList [d,f,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfh : RBaseGates.rowAll allCheck (CellSet.ofList [d,f,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfi : RBaseGates.rowAll allCheck (CellSet.ofList [d,f,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dfj : RBaseGates.rowAll allCheck (CellSet.ofList [d,f,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgh : RBaseGates.rowAll allCheck (CellSet.ofList [d,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgi : RBaseGates.rowAll allCheck (CellSet.ofList [d,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dgj : RBaseGates.rowAll allCheck (CellSet.ofList [d,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhi : RBaseGates.rowAll allCheck (CellSet.ofList [d,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dhj : RBaseGates.rowAll allCheck (CellSet.ofList [d,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_dij : RBaseGates.rowAll allCheck (CellSet.ofList [d,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efg : RBaseGates.rowAll allCheck (CellSet.ofList [e,f,g]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efh : RBaseGates.rowAll allCheck (CellSet.ofList [e,f,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efi : RBaseGates.rowAll allCheck (CellSet.ofList [e,f,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_efj : RBaseGates.rowAll allCheck (CellSet.ofList [e,f,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egh : RBaseGates.rowAll allCheck (CellSet.ofList [e,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egi : RBaseGates.rowAll allCheck (CellSet.ofList [e,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_egj : RBaseGates.rowAll allCheck (CellSet.ofList [e,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehi : RBaseGates.rowAll allCheck (CellSet.ofList [e,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ehj : RBaseGates.rowAll allCheck (CellSet.ofList [e,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_eij : RBaseGates.rowAll allCheck (CellSet.ofList [e,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgh : RBaseGates.rowAll allCheck (CellSet.ofList [f,g,h]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgi : RBaseGates.rowAll allCheck (CellSet.ofList [f,g,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fgj : RBaseGates.rowAll allCheck (CellSet.ofList [f,g,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhi : RBaseGates.rowAll allCheck (CellSet.ofList [f,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fhj : RBaseGates.rowAll allCheck (CellSet.ofList [f,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_fij : RBaseGates.rowAll allCheck (CellSet.ofList [f,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghi : RBaseGates.rowAll allCheck (CellSet.ofList [g,h,i]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_ghj : RBaseGates.rowAll allCheck (CellSet.ofList [g,h,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_gij : RBaseGates.rowAll allCheck (CellSet.ofList [g,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel
set_option maxRecDepth 100000 in
theorem k_hij : RBaseGates.rowAll allCheck (CellSet.ofList [h,i,j]) = true := by rw [rowAll_allCheck_ofList]; decide +kernel

set_option maxRecDepth 100000 in
/-- `allCheck` holds on every live board. -/
theorem check_all : RBaseGates.everyBoard allCheck = true := by
  show XFoundation.triples.all (RBaseGates.rowAll allCheck) = true
  rw [XFoundation.triples, RBaseGates.tripleWords_eq]
  simp only [RBaseGates.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    k_abc, k_abd, k_abe, k_abf, k_abg, k_abh, k_abi, k_abj, k_acd, k_ace, k_acf, k_acg, k_ach, k_aci, k_acj, k_ade, k_adf, k_adg, k_adh, k_adi, k_adj, k_aef, k_aeg, k_aeh, k_aei, k_aej, k_afg, k_afh, k_afi, k_afj, k_agh, k_agi, k_agj, k_ahi, k_ahj, k_aij, k_bcd, k_bce, k_bcf, k_bcg, k_bch, k_bci, k_bcj, k_bde, k_bdf, k_bdg, k_bdh, k_bdi, k_bdj, k_bef, k_beg, k_beh, k_bei, k_bej, k_bfg, k_bfh, k_bfi, k_bfj, k_bgh, k_bgi, k_bgj, k_bhi, k_bhj, k_bij, k_cde, k_cdf, k_cdg, k_cdh, k_cdi, k_cdj, k_cef, k_ceg, k_ceh, k_cei, k_cej, k_cfg, k_cfh, k_cfi, k_cfj, k_cgh, k_cgi, k_cgj, k_chi, k_chj, k_cij, k_def, k_deg, k_deh, k_dei, k_dej, k_dfg, k_dfh, k_dfi, k_dfj, k_dgh, k_dgi, k_dgj, k_dhi, k_dhj, k_dij, k_efg, k_efh, k_efi, k_efj, k_egh, k_egi, k_egj, k_ehi, k_ehj, k_eij, k_fgh, k_fgi, k_fgj, k_fhi, k_fhj, k_fij, k_ghi, k_ghj, k_gij, k_hij, Bool.true_and]

theorem all_at {x : Board} (live : Rules.liveBoard x = true) : allCheck x = true :=
  RBaseGates.everyBoard_at check_all x live

theorem e_at {x : Board} (live : Rules.liveBoard x = true) : eCheck x = true := by
  have c := all_at live
  simp only [allCheck, Bool.and_eq_true] at c
  exact c.1.1.1

theorem ef_at {x : Board} (live : Rules.liveBoard x = true) : efCheck x = true := by
  have c := all_at live
  simp only [allCheck, Bool.and_eq_true] at c
  exact c.1.1.2

theorem t11_at {x : Board} (live : Rules.liveBoard x = true) : t11Check x = true := by
  have c := all_at live
  simp only [allCheck, Bool.and_eq_true] at c
  exact c.1.2

theorem qb_at {x : Board} (live : Rules.liveBoard x = true) : qbCheck x = true := by
  have c := all_at live
  simp only [allCheck, Bool.and_eq_true] at c
  exact c.2

/-! ## The tables, checked on their boards -/

set_option maxRecDepth 100000 in
theorem q_check : qBoards.all (fun x => Rules.liveBoard x && quiet x) = true := by rw [q_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem ke_check : keBoards.all (fun x => Rules.liveBoard x && winWith .second keMoves 5 x) = true := by
  rw [ke_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem hl_check : winWith .second keMoves 3 (board [a,c,e] [f,g,j] .first) = true := by rw [hl_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem bx_check : (bxWins.all (fun x => Rules.liveBoard x && winWith .first bxMoves 4 x) &&
    bx7Boards.all (fun x => Rules.liveBoard x && x.turn == .first && quiet x)) = true := by rw [bx_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem nine_check : nineBoards.all (fun x => Rules.liveBoard x && x.turn == .first &&
    blackAnswer nineMoves x &&
    (RSource.targets x).all fun z => Rules.liveBoard z && grayAnswer nineGray z) = true := by
  rw [nine_check_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem candidates_exact : candidates.all (fun x => isB x && !RMemory.immediate x && !entry .first x) = true := by
  rw [candidates_exact_eq10]; decide +kernel

set_option maxRecDepth 100000 in
theorem candidates_split : candidates.all (fun x =>
    bxWins.contains x || bx7Boards.contains x || nineBoards.contains x) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The table sizes: the chapter's rows in four frames. -/
theorem tables_facts : (keMoves.length == 28 && bxMoves.length == 32 && nineMoves.length == 36 &&
    nineGray.length == 52 && keBoards.length == 24 && candidates.length == 64 &&
    qBoards.length == 52) = true := by decide +kernel

/-! ## 1. The thirteen Q -/

theorem q_lost (s : Pos) (h : qBoards.contains s.val = true) :
    ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s 10 := by
  have c := List.all_eq_true.mp q_check s.val (by simpa using h)
  simp only [Bool.and_eq_true] at c
  exact quiet_lost c.1 c.2

/-! ## 2. E -/

theorem isE_parts {x : Board} (h : isE x = true) :
    Rules.liveBoard x = true ∧ x.turn = .first ∧ centersEmpty x = true := by
  simp only [isE, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Theorem E-DIRECT.** -/
theorem e_direct (s : Pos) (h : isE s.val = true) :
    RMemory.immediate s.val = true ∨ inKE s.val = true ∨ eGood s.val = true := by
  have c := e_at (isE_parts h).1
  simp only [eCheck, h, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c
  rcases c with (im | kk) | gd
  · exact Or.inl im
  · exact Or.inr (Or.inl kk)
  · exact Or.inr (Or.inr gd)

theorem eGood_nonloss {s : Pos} (live : Rules.liveBoard s.val = true) (turn : s.val.turn = .first)
    (h : eGood s.val = true) : Nonloss Rules.game .first s := by
  simp only [eGood, Bool.and_eq_true] at h
  obtain ⟨q, legal, eq⟩ := target_move live h.1.2
  exact nonloss_move turn legal (closes_nonloss (by rw [eq]; exact h.2))

/-- Outside K_E Black does not lose. -/
theorem e_nonloss (s : Pos) (h : isE s.val = true) (out : inKE s.val = false) :
    Nonloss Rules.game .first s := by
  obtain ⟨live, turn, _⟩ := isE_parts h
  rcases e_direct s h with im | kk | gd
  · exact RBaseGates.w0_nonloss ⟨live, turn, im⟩
  · rw [out] at kk
    cases kk
  · exact eGood_nonloss live turn gd

/-- **Lemma K_E.** Gray wins on K_E within 14 plies. -/
theorem ke_lost (s : Pos) (h : inKE s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 14 := by
  have c := List.all_eq_true.mp ke_check s.val (by simpa [inKE] using h)
  simp only [Bool.and_eq_true] at c
  exact winWith_sound .second keMoves 5 s c.1 c.2

def hl : Pos := ⟨board [a,c,e] [f,g,j] .first, by decide⟩

/-- **Lemma H_L.** Gray wins at `ace/fgj;B` within 12 plies. -/
theorem hl_lost : ∃ σ : Strategy Rules.game .second, WinWithin σ hl 12 :=
  winWith_sound .second keMoves 3 hl (by decide) hl_check

theorem centersEmpty_swap (x : Board) : centersEmpty x.swapColors = centersEmpty x := by
  rcases x with ⟨bl, gr, tu⟩
  simp only [centersEmpty, Board.swapColors]
  cases bl.has e <;> cases bl.has f <;> cases gr.has e <;> cases gr.has f <;> rfl

/-- **Theorem E-DN.** A Black turn of E with a waiting move to a finite win of Black has W0. -/
theorem e_dn (p ℓ : Pos) (h : isE p.val = true) (legal : Rules.game.Move p ℓ)
    (wait : centersEmpty ℓ.val = true) (win : FiniteWin Rules.game .first ℓ) :
    RMemory.immediate p.val = true := by
  obtain ⟨plive, pturn, _⟩ := isE_parts h
  by_cases lw : Rules.winner ℓ = none
  · by_cases imm : RMemory.immediate p.val = true
    · exact imm
    exfalso
    have lose : ¬ Nonloss Rules.game .second ℓ := win.not_nonloss_other
    have llive := Rules.live_of_no_winner ℓ lw
    have lturn : ℓ.val.turn = .second := by rw [turn_after legal, pturn]; rfl
    have l1 : Rules.liveBoard ℓ.val.swapColors = true := by rw [ColorSwap.live_swap]; exact llive
    have l2 : ℓ.val.swapColors.turn = .first := by
      show ℓ.val.turn.other = .first
      rw [lturn]; rfl
    have l3 : centersEmpty ℓ.val.swapColors = true := by rw [centersEmpty_swap]; exact wait
    have sE : isE ℓ.val.swapColors = true := by simp [isE, l1, l2, l3]
    have back : Nonloss Rules.game .first (ColorSwap.swap ℓ) → False := fun nl =>
      lose ((RColorNonloss.nonloss_iff .second ℓ).mpr nl)
    rcases e_direct (ColorSwap.swap ℓ) sE with im | kk | gd
    · exact back (RBaseGates.w0_nonloss ⟨l1, l2, im⟩)
    · have ef := ef_at plive
      have imm' : RMemory.immediate p.val = false := by simpa using imm
      simp only [efCheck, h, imm', Bool.not_true, Bool.false_or, List.all_eq_true] at ef
      have row := ef ℓ.val (move_target plive legal)
      simp only [ColorSwap.swap_val] at kk
      rw [sE, kk] at row
      cases row
    · exact back (eGood_nonloss l1 l2 gd)
  · have won := Rules.ejection_winner_is_mover legal lw
    exact (ImmediateWin.winning_move_iff p (no_winner plive)).mp ⟨ℓ, legal, won⟩

/-! ## 3. B -/

theorem isB_parts {x : Board} (h : isB x = true) : Rules.liveBoard x = true ∧ x.turn = .first := by
  simp only [isB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

/-- **Theorem 11.** A Black turn of B without W0 and W1 is a candidate. -/
theorem t11 (s : Pos) (h : isB s.val = true) :
    RMemory.immediate s.val = true ∨ entry .first s.val = true ∨ candidates.contains s.val = true := by
  have c := t11_at (isB_parts h).1
  simp only [t11Check, h, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c
  rcases c with (i | w) | k
  · exact Or.inl i
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr k)

/-- **Lemma BX**, BX1–BX6: Black wins within 13 plies. -/
theorem bx_won (s : Pos) (h : bxWins.contains s.val = true) :
    ∃ σ : Strategy Rules.game .first, WinWithin σ s 13 := by
  have c := bx_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.1 s.val (by simpa using h)
  simp only [Bool.and_eq_true] at row
  exact winWith_sound .first bxMoves 4 s row.1 row.2

/-- **Lemma BX**, BX7: Gray wins within 10 plies. -/
theorem bx7_lost (s : Pos) (h : bx7Boards.contains s.val = true) :
    ∃ σ : Strategy Rules.game .second, WinWithin σ s 10 := by
  have c := bx_check
  simp only [Bool.and_eq_true] at c
  have row := List.all_eq_true.mp c.2 s.val (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq] at row
  have w := quiet_lost row.1.1 row.2
  rw [row.1.2] at w
  exact w

/-- **Theorem B9.** On the nine neither side loses. -/
theorem b9 (s : Pos) (h : nineBoards.contains s.val = true) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s := by
  have row := List.all_eq_true.mp nine_check s.val (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at row
  obtain ⟨⟨⟨live, turn⟩, black⟩, gray⟩ := row
  refine ⟨blackAnswer_nonloss live turn black, ?_⟩
  refine nonloss_all (no_winner live) (by rw [turn]; decide) fun z legal => ?_
  have hz := gray z.val (move_target live legal)
  have zturn : z.val.turn = .second := by rw [turn_after legal, turn]; rfl
  exact grayAnswer_nonloss hz.1 zturn hz.2

/-- **Corollary Q_B.** A Black turn of B that is Q is a copy of BX7. -/
theorem q_b (s : Pos) (h : isB s.val = true) (q : quiet s.val = true) :
    bx7Boards.contains s.val = true := by
  have c := qb_at (isB_parts h).1
  simp only [qbCheck, h, q, Bool.not_true, Bool.false_or, Bool.or_false] at c
  exact c

/-- **Theorem B-DN.** A Black turn of B with a move to a finite win of Black has W0, W1, or is a
copy of BX1–BX6. -/
theorem b_dn (p ℓ : Pos) (h : isB p.val = true) (legal : Rules.game.Move p ℓ)
    (win : FiniteWin Rules.game .first ℓ) :
    RMemory.immediate p.val = true ∨ entry .first p.val = true ∨ bxWins.contains p.val = true := by
  have pturn := (isB_parts h).2
  rcases t11 p h with i | w | k
  · exact Or.inl i
  · exact Or.inr (Or.inl w)
  · have part := List.all_eq_true.mp candidates_split p.val (by simpa using k)
    simp only [Bool.or_eq_true] at part
    rcases part with (x | x) | x
    · exact Or.inr (Or.inr x)
    · exfalso
      obtain ⟨σ, w⟩ := bx7_lost p x
      obtain ⟨τ, tw⟩ := w.step legal (fun t => by rw [Rules.game_turn, pturn] at t; cases t)
      exact win.not_nonloss_other tw.nonloss
    · exfalso
      obtain ⟨τ, safe⟩ := (b9 p x).2
      have reach : Reach τ p 1 (τ.update τ.init p ℓ) ℓ :=
        Reach.step Reach.root legal (fun t => by rw [Rules.game_turn, pturn] at t; cases t)
      exact win.not_nonloss_other (safe.tail_nonloss reach)

end Abalone.EBDefense
