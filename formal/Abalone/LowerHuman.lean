import Abalone.RBaseGates
import AbstractGame.WinTail
import AbstractGame.Composition

/-!
# The lower bound 12, for a human reader (2026-11-27)

The Lean side of `proofs_v2/DISTANCE_LOWER.ko.md`. Black defends and Gray attacks, as in the two
chapters before it, so the three roots are read as written and the base and gates of
`RBaseGates` are used without a colour swap.

| chapter | Lean |
|---|---|
| 0, "Gray cannot win within n plies" | `GrayNoWin` |
| 1.1, W0 | `RMemory.immediate`, won by `RBaseGates.w0_nonloss` |
| 1.1, entry (W1, base, gate of height at most 3) | `closes`: `RBaseGates.centerSafe`, or `RBaseGates.level` below `outside` |
| 1.1, row; 1.2, floor (a dodging move) | `rows`, `moves`, `replyIn`: the chapter's Black moves in the four frames |
| 1.1 Lemma 1, 1.2 Lemma 2 | `holdWith`, `holdGWith`, `holdWith_sound` (any table); `holdB`, `holdG`, `hold_sound`, `holdG_sound` (the chapter's) |
| 2–6, Theorems V3, V5, M1, M2, L | `v3_no_four`, `v5_no_six`, `h05_no_ten`, `h04_no_ten`, `h01_no_eleven`–`h03_no_eleven` |

`holdB n u` is computed on a Black turn with budget `n`. Either Black ejects at once, or the move
the table names for `u` is one of the actual moves (`Rules.successors`) and its board is a W1
arrival, a base or gate board, or a Gray turn whose every Gray move leaves the game live and is again
`holdB (n - 2)`. Budgets 0 and 1 hold trivially, so the floor of the chapter (budget at most 3: a move
after which Gray has no ejection) is the cases `n = 2, 3`, where Gray's moves only have to be
non-ejecting.
Black's move is never searched: the table gives one move per board, and the kernel only finds that
board among the actual moves. Gray's moves are all the actual moves. The check takes the table as an
argument and is sound for every table (`holdWith_sound`), so the table itself is not trusted: a wrong,
missing or illegal move can only make the check fail.

Not used: the R starts (`RSource.admitted`, `RSource.Source`, `RSource.protectedSource`) and R's
nonloss modules, the strong solution, appendix C and the DL rows, the dodge rule of `LowerDodge` and
its 4,200-board computations, the level and distance tables. The copies of V3 and V5 and the second
lap of section 4 are explanations in the chapter; Lean recomputes them through the same recursion.
-/

namespace Abalone.LowerHuman
open AbstractGame Abalone Cell10

abbrev Pos := Rules.Position

/-! ## 0. Gray cannot win within `n` plies -/

/-- Gray (the attacker) has no strategy that wins from `s` within `n` plies. -/
def GrayNoWin (s : Pos) (n : Nat) : Prop :=
  ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s n

theorem GrayNoWin.zero {s : Pos} (live : Rules.winner s = none) : GrayNoWin s 0 :=
  fun ⟨_, win⟩ => absurd (win.2 0 _ _ Reach.root live) (Nat.lt_irrefl 0)

theorem GrayNoWin.down {s : Pos} {n m : Nat} (h : GrayNoWin s n) (le : m ≤ n) : GrayNoWin s m :=
  fun win => h (exists_winWithin_weaken win le)

/-- A game Black has already won. -/
theorem GrayNoWin.ended {s : Pos} (h : Rules.winner s = some .first) (n : Nat) : GrayNoWin s n := by
  rintro ⟨σ, win⟩
  exact win.1 0 _ _ Reach.root h

/-- A side that never loses gives the other side no win. -/
theorem GrayNoWin.of_nonloss {s : Pos} (safe : Nonloss Rules.game .first s) (n : Nat) :
    GrayNoWin s n := by
  rintro ⟨σ, win⟩
  exact FiniteWin.not_nonloss_other (p := .second) ⟨σ, win.winFrom⟩ safe

/-- Black, the loser, picks one move. -/
theorem GrayNoWin.loser {s t : Pos} {n : Nat} (live : Rules.winner s = none)
    (turn : s.val.turn = .first) (mem : t ∈ Rules.successors s) (h : GrayNoWin t n) :
    GrayNoWin s (n + 1) := by
  rintro ⟨σ, win⟩
  obtain ⟨τ, tw⟩ := win.step (⟨live, mem⟩ : Rules.game.Move s t)
    (fun e => by rw [Rules.game_turn, turn] at e; cases e)
  exact h ⟨τ, tw⟩

/-- Gray, the winner, may play anything. -/
theorem GrayNoWin.winner {s : Pos} {n : Nat} (live : Rules.winner s = none)
    (turn : s.val.turn = .second) (all : ∀ t ∈ Rules.successors s, GrayNoWin t n) :
    GrayNoWin s (n + 1) := by
  rintro ⟨σ, win⟩
  have legal : Rules.game.Move s (σ.choose σ.init s) := σ.legal σ.init s live turn
  obtain ⟨τ, tw⟩ := win.step legal (fun _ => rfl)
  exact all _ legal.2 ⟨τ, tw⟩

theorem turn_after {u t : Pos} (legal : Rules.game.Move u t) : t.val.turn = u.val.turn.other :=
  Rules.move_turn legal

/-- After a Black move the game is live, or Black has just won. -/
theorem after_black {u t : Pos} (turn : u.val.turn = .first) (legal : Rules.game.Move u t) (n : Nat)
    (h : Rules.winner t = none → GrayNoWin t n) : GrayNoWin t n := by
  by_cases w : Rules.winner t = none
  · exact h w
  · have won := Rules.ejection_winner_is_mover legal w
    rw [Rules.game_turn, turn] at won
    exact GrayNoWin.ended won n

/-- On a live Black turn Gray cannot win within one ply. -/
theorem black_one {u : Pos} (live : Rules.winner u = none) (turn : u.val.turn = .first) :
    GrayNoWin u 1 := by
  obtain ⟨t, legal⟩ := Rules.game.live_move u live
  exact GrayNoWin.loser live turn legal.2 (after_black turn legal 0 GrayNoWin.zero)

/-! ## 1. The chapter's Black moves -/

/-- Each row: Black's cells and Gray's cells with Black to move, and Black's cells after the
chapter's move (Gray's cells do not change: no move of the table pushes). One row per symmetry
class, in the order of the chapter. -/
def rows : List (List Cell10 × List Cell10 × List Cell10) :=
  [
   ([a,c,i], [b,d,e], [a,c,f]),  -- aci/bde;B i→f (V3 floor)
   ([a,c,i], [b,d,f], [a,c,e]),  -- aci/bdf;B i→e (V3 floor)
   ([a,c,i], [b,f,h], [a,c,e]),  -- aci/bfh;B i→e (V3 floor)
   ([a,c,i], [e,f,h], [a,c,j]),  -- aci/efh;B i→j (V3 floor)
   ([a,b,j], [d,e,f], [a,b,i]),  -- abj/def;B j→i (V5 row)
   ([a,b,i], [d,e,g], [a,c,i]),  -- abi/deg;B b→c (V5 floor)
   ([a,b,i], [d,f,g], [a,c,i]),  -- abi/dfg;B b→c (V5 floor)
   ([a,b,i], [e,f,g], [a,c,i]),  -- abi/efg;B b→c (V5 floor)
   ([a,b,i], [d,f,h], [a,c,i]),  -- abi/dfh;B b→c (V5 floor)
   ([a,b,i], [e,f,h], [a,c,i]),  -- abi/efh;B b→c (V5 floor)
   ([a,b,i], [d,e,j], [a,c,i]),  -- abi/dej;B b→c (V5 floor)
   ([a,b,j], [d,e,g], [a,b,f]),  -- abj/deg;B j→f (V5 entry)
   ([a,b,j], [d,f,g], [a,e,j]),  -- abj/dfg;B b→e (V5 entry)
   ([a,b,j], [f,g,h], [a,b,i]),  -- abj/fgh;B j→i (V5 row)
   ([a,b,i], [e,g,h], [a,c,i]),  -- abi/egh;B b→c (V5 floor)
   ([a,b,i], [f,h,j], [a,c,i]),  -- abi/fhj;B b→c (V5 floor)
   ([a,b,i], [g,h,j], [a,c,i]),  -- abi/ghj;B b→c (V5 floor)
   ([a,b,j], [e,g,i], [b,d,j]),  -- abj/egi;B a→d (V5 row)
   ([b,d,j], [a,e,g], [b,h,j]),  -- bdj/aeg;B d→h (V5 floor)
   ([b,d,j], [e,f,g], [a,b,j]),  -- bdj/efg;B d→a (V5 floor)
   ([b,d,j], [e,g,h], [d,f,j]),  -- bdj/egh;B b→f (V5 floor)
   ([b,d,j], [c,e,i], [b,h,j]),  -- bdj/cei;B d→h (V5 floor)
   ([b,d,j], [e,f,i], [b,h,j]),  -- bdj/efi;B d→h (V5 floor)
   ([b,d,j], [a,g,i], [b,h,j]),  -- bdj/agi;B d→h (V5 floor)
   ([b,d,j], [f,g,i], [b,h,j]),  -- bdj/fgi;B d→h (V5 floor)
   ([b,d,j], [g,h,i], [b,d,f]),  -- bdj/ghi;B j→f (V5 floor)
   ([a,b,j], [f,g,i], [d,e,j]),  -- abj/fgi;B ab→de (V5 entry)
   ([a,b,j], [g,h,i], [a,b,f]),  -- abj/ghi;B j→f (V5 entry)
   ([a,b,h], [d,e,g], [a,f,h]),  -- abh/deg;B b→f (M1 row)
   ([a,f,h], [c,d,e], [a,b,h]),  -- afh/cde;B f→b (M1 row)
   ([a,b,h], [d,e,f], [b,c,h]),  -- abh/def;B ab→bc (M1 row)
   ([a,f,h], [b,d,g], [a,e,f]),  -- afh/bdg;B h→e (M1 entry)
   ([a,c,h], [d,e,g], [a,f,h]),  -- ach/deg;B c→f (M1 row)
   ([c,h,j], [a,b,d], [f,h,j]),  -- chj/abd;B c→f (M2 row)
   ([f,h,j], [a,c,d], [e,f,j]),  -- fhj/acd;B h→e (M2 entry)
   ([f,h,j], [a,d,e], [f,g,h]),  -- fhj/ade;B j→g (M2 row)
   ([f,g,h], [a,b,d], [e,f,g]),  -- fgh/abd;B h→e (M2 entry)
   ([f,g,h], [b,d,e], [f,g,i]),  -- fgh/bde;B h→i (M2 entry)
   ([f,g,h], [a,d,i], [e,f,g]),  -- fgh/adi;B h→e (M2 entry)
   ([f,g,h], [d,e,i], [b,g,h]),  -- fgh/dei;B f→b (M2 row)
   ([b,g,h], [a,d,e], [b,c,h]),  -- bgh/ade;B g→c (M2 entry)
   ([b,g,h], [a,d,i], [b,e,g]),  -- bgh/adi;B h→e (M2 entry)
   ([b,g,h], [a,e,i], [b,c,h]),  -- bgh/aei;B g→c (M2 entry)
   ([b,g,h], [d,f,i], [b,e,g]),  -- bgh/dfi;B h→e (M2 entry)
   ([b,g,h], [d,e,j], [f,g,h]),  -- bgh/dej;B b→f (M2 row)
   ([f,g,h], [a,b,j], [d,f,g]),  -- fgh/abj;B h→d (M2 floor)
   ([f,g,h], [a,d,j], [e,f,g]),  -- fgh/adj;B h→e (M2 floor)
   ([f,g,h], [b,d,j], [e,f,g]),  -- fgh/bdj;B h→e (M2 floor)
   ([f,g,h], [a,e,j], [d,f,g]),  -- fgh/aej;B h→d (M2 floor)
   ([f,g,h], [d,i,j], [e,f,g])   -- fgh/dij;B h→e (M2 floor)
  ]

def board (bl gr : List Cell10) (tu : Player) : Board := ⟨CellSet.ofList bl, CellSet.ofList gr, tu⟩

/-- Rows `rs` in frames `fs`: the Black turn and the board after the row's move. -/
def movesIn (fs : List Frame4) (rs : List (List Cell10 × List Cell10 × List Cell10)) :
    List (Board × Board) :=
  rs.flatMap fun (bl, gr, to) => fs.map fun f =>
    (transform f (board bl gr .first), transform f (board to gr .second))

/-- The chapter's table: its rows in the four frames. -/
def moves : List (Board × Board) := movesIn Frame4.all rows

/-- The board a table `ms` names for `u`, if it names one. -/
def replyIn (ms : List (Board × Board)) (u : Board) : Option Board :=
  (ms.find? fun m => m.1 == u).map Prod.snd

/-- 1.1, entry: a W1 arrival, or a base or gate board of height at most 3. -/
def closes (t : Board) : Bool :=
  RBaseGates.centerSafe t || decide (RBaseGates.level t < RBaseGates.outside)

theorem closes_nonloss {t : Pos} (hc : closes t.val = true) : Nonloss Rules.game .first t := by
  simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with w1 | lt
  · exact RBaseGates.w1_nonloss w1
  · by_cases z : RBaseGates.level t.val = 0
    · exact RBaseGates.base_nonloss z
    · exact RBaseGates.gate_nonloss t (Nat.one_le_iff_ne_zero.mpr z) lt

/-! ## 1.1–1.2. The check

The check takes the table as an argument and is sound for every table: a wrong or missing move
can only make it fail. The chapter's table is `moves`. -/

/-- Black to move at `u`, budget `n` (Lemmas 1 and 2 of the chapter), with the Black moves of `ms`. -/
def holdWith (ms : List (Board × Board)) : Nat → Pos → Bool
  | 0, _ => true
  | 1, _ => true
  | n + 2, u => RMemory.immediate u.val ||
      match replyIn ms u.val with
      | none => false
      | some target => (Rules.successors u).any fun t => t.val == target &&
          (closes t.val || (Rules.successors t).all fun z => Rules.winner z == none && holdWith ms n z)

/-- Gray to move at `t`: every Gray move leaves the game live and is `holdWith ms n`. -/
def holdGWith (ms : List (Board × Board)) (n : Nat) (t : Pos) : Bool :=
  (Rules.successors t).all fun z => Rules.winner z == none && holdWith ms n z

/-- The check with the chapter's table. -/
def holdB : Nat → Pos → Bool := holdWith moves
def holdG : Nat → Pos → Bool := holdGWith moves

theorem holdG_sound_of {ms : List (Board × Board)} {n : Nat} {t : Pos}
    (live : Rules.winner t = none) (turn : t.val.turn = .second)
    (ih : ∀ z : Pos, z.val.turn = .first → Rules.winner z = none → holdWith ms n z = true →
      GrayNoWin z n)
    (hg : holdGWith ms n t = true) : GrayNoWin t (n + 1) := by
  simp only [holdGWith, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  refine GrayNoWin.winner live turn fun z mem => ?_
  obtain ⟨zlive, hz⟩ := hg z mem
  have zturn : z.val.turn = .first := by
    rw [turn_after (⟨live, mem⟩ : Rules.game.Move t z), turn]; rfl
  exact ih z zturn zlive hz

/-- **Soundness, for every table.** A Black turn that passes the check gives Gray no win within
the budget. -/
theorem holdWith_sound (ms : List (Board × Board)) : ∀ (n : Nat) (u : Pos),
    u.val.turn = .first → Rules.winner u = none → holdWith ms n u = true → GrayNoWin u n
  | 0, _, _, live, _ => GrayNoWin.zero live
  | 1, _, turn, live, _ => black_one live turn
  | n + 2, u, turn, live, hu => by
    unfold holdWith at hu
    by_cases imm : RMemory.immediate u.val = true
    · exact GrayNoWin.of_nonloss
        (RBaseGates.w0_nonloss ⟨Rules.live_of_no_winner u live, turn, imm⟩) _
    · simp only [imm, Bool.false_or] at hu
      split at hu
      · cases hu
      · obtain ⟨t, mem, ht⟩ := List.any_eq_true.mp hu
        simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
        obtain ⟨_, good⟩ := ht
        have legal : Rules.game.Move u t := ⟨live, mem⟩
        refine GrayNoWin.loser live turn mem (after_black turn legal (n + 1) fun tlive => ?_)
        rcases good with cl | rest
        · exact GrayNoWin.of_nonloss (closes_nonloss cl) _
        · have tturn : t.val.turn = .second := by rw [turn_after legal, turn]; rfl
          exact holdG_sound_of tlive tturn (holdWith_sound ms n) rest

theorem holdGWith_sound (ms : List (Board × Board)) {n : Nat} {t : Pos}
    (live : Rules.winner t = none) (turn : t.val.turn = .second) (hg : holdGWith ms n t = true) :
    GrayNoWin t (n + 1) :=
  holdG_sound_of live turn (holdWith_sound ms n) hg

theorem hold_sound (n : Nat) (u : Pos) (turn : u.val.turn = .first) (live : Rules.winner u = none)
    (hu : holdB n u = true) : GrayNoWin u n :=
  holdWith_sound moves n u turn live hu

theorem holdG_sound {n : Nat} {t : Pos} (live : Rules.winner t = none) (turn : t.val.turn = .second)
    (hg : holdG n t = true) : GrayNoWin t (n + 1) :=
  holdGWith_sound moves live turn hg

/-! ## 2–6. The positions and the theorems -/

def mk (bl gr : List Cell10) (tu : Player) (h : Rules.validBoard (board bl gr tu) = true) : Pos :=
  ⟨board bl gr tu, h⟩

/-- V3 `aci/bef;G`, V5 `abj/efg;G`, M1 `afh/deg;G` (old H05), M2 `fhj/abd;G` (old H04). -/
def v3 : Pos := mk [a,c,i] [b,e,f] .second (by decide)
def v5 : Pos := mk [a,b,j] [e,f,g] .second (by decide)
def h05 : Pos := mk [a,f,h] [d,e,g] .second (by decide)
def h04 : Pos := mk [f,h,j] [a,b,d] .second (by decide)

/-- The three roots, Black to move. -/
def h01 : Pos := mk [a,b,h] [d,e,g] .first (by decide)
def h02 : Pos := mk [a,c,h] [d,e,g] .first (by decide)
def h03 : Pos := mk [c,h,j] [a,b,d] .first (by decide)


/-! ## Fast 10-bit bridge (`Abalone.XFoundation.Fast10`) -/

section Fast10Bridge
open Abalone.XFoundation.Fast10

private def pack10 (bm gm : Nat) (tu : Player) : Nat :=
  bm + 1024 * gm + (if tu == .first then 0 else 1048576)

private def packBoard (x : Board) : Nat := pack10 x.black.encode x.gray.encode x.turn

private theorem packBoard_inj {x y : Board} (h : packBoard x = packBoard y) : x = y := by
  rcases x with ⟨xb, xg, xt⟩
  rcases y with ⟨yb, yg, yt⟩
  unfold packBoard pack10 at h
  have hxb := xb.encode_lt
  have hxg := xg.encode_lt
  have hyb := yb.encode_lt
  have hyg := yg.encode_lt
  have ht : xt = yt := by cases xt <;> cases yt <;> simp at h <;> first | rfl | omega
  subst ht
  have hb : xb.encode = yb.encode := by cases xt <;> simp at h <;> omega
  have hg : xg.encode = yg.encode := by cases xt <;> simp at h <;> omega
  rw [CellSet.encode_injective hb, CellSet.encode_injective hg]

private def encMovesL (ms : List (Board × Board)) : List (Nat × (Nat × Nat × Player)) :=
  ms.map fun m => (packBoard m.1, (m.2.black.encode, m.2.gray.encode, m.2.turn))

private def replyIn10L (ms : List (Nat × (Nat × Nat × Player))) (bm gm : Nat) (tu : Player) :
    Option (Nat × Nat × Player) :=
  (ms.find? fun m => m.1 == pack10 bm gm tu).map Prod.snd

private theorem replyIn10L_eq (ms : List (Board × Board)) (u : Board) :
    (replyIn ms u).map (fun b => (b.black.encode, b.gray.encode, b.turn)) =
      replyIn10L (encMovesL ms) u.black.encode u.gray.encode u.turn := by
  unfold replyIn replyIn10L encMovesL
  induction ms with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    have hbeq : (hd.1 == u) = (packBoard hd.1 == pack10 u.black.encode u.gray.encode u.turn) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => by subst h; rfl, fun h => packBoard_inj h⟩
    rw [hbeq]
    cases (packBoard hd.1 == pack10 u.black.encode u.gray.encode u.turn)
    · exact ih
    · rfl

private def closes10L (bm gm : Nat) (tu : Player) : Bool :=
  RBaseGates.centerSafe10 bm gm tu || decide (RBaseGates.level10 bm gm tu < RBaseGates.outside)

private theorem closes10L_eq (t : Board) :
    closes t = closes10L t.black.encode t.gray.encode t.turn := by
  unfold closes closes10L
  rw [RBaseGates.centerSafe10_eq, RBaseGates.level10_eq]

private def holdWith10 (ms : List (Nat × (Nat × Nat × Player))) : Nat → Nat → Nat → Player → Bool
  | 0, _, _, _ => true
  | 1, _, _, _ => true
  | n + 2, bm, gm, tu =>
    (if tu == .first then imm10 bm gm else imm10 gm bm) ||
      match replyIn10L ms bm gm tu with
      | none => false
      | some tgt =>
        if live10 bm gm then
          (succs10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)).any fun p =>
            let nb := if tu == .first then p.1 else p.2.1
            let ng := if tu == .first then p.2.1 else p.1
            (nb == tgt.1 && ng == tgt.2.1 && tu.other == tgt.2.2) &&
              (closes10L nb ng tu.other ||
                if p.2.2 then
                  (succs10 (if tu.other == .first then nb else ng)
                           (if tu.other == .first then ng else nb)).all fun q =>
                    q.2.2 &&
                      holdWith10 ms n
                        (if tu.other == .first then q.1 else q.2.1)
                        (if tu.other == .first then q.2.1 else q.1) tu
                else true)
        else false

private def holdGWith10 (ms : List (Nat × (Nat × Nat × Player))) (n bm gm : Nat) (tu : Player) : Bool :=
  if live10 bm gm then
    (succs10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)).all fun q =>
      q.2.2 &&
        holdWith10 ms n
          (if tu == .first then q.1 else q.2.1)
          (if tu == .first then q.2.1 else q.1) tu.other
  else true

private theorem live10_own_oppL (x : Board) (hl : live10 x.black.encode x.gray.encode = true) :
    live10 (Rules.own x).encode (Rules.opponent x).encode = true := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu with
  | first => exact hl
  | second =>
    simp only [Rules.own, Rules.opponent, live10, Bool.and_eq_true, beq_iff_eq] at hl ⊢
    exact ⟨⟨by rw [Nat.and_comm]; exact hl.1.1, hl.2⟩, hl.1.2⟩

private theorem succs10_own_oppL (x : Board) :
    succs10 (Rules.own x).encode (Rules.opponent x).encode =
      succs10 (if x.turn == .first then x.black.encode else x.gray.encode)
        (if x.turn == .first then x.gray.encode else x.black.encode) := by
  rcases x with ⟨bl, gr, tu⟩
  cases tu <;> rfl

private theorem holdWith10_eq (ms : List (Board × Board)) :
    ∀ (n : Nat) (u : Pos),
      holdWith ms n u = holdWith10 (encMovesL ms) n u.val.black.encode u.val.gray.encode u.val.turn
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, u => by
    unfold holdWith holdWith10
    rw [immediate_eq]
    have hr := replyIn10L_eq ms u.val
    cases h1 : replyIn ms u.val with
    | none => rw [h1] at hr; simp only [Option.map_none] at hr; rw [← hr]
    | some target =>
      rw [h1] at hr; simp only [Option.map_some] at hr; rw [← hr]
      dsimp only
      cases hl : Rules.liveBoard u.val with
      | false =>
        have hl10 : live10 u.val.black.encode u.val.gray.encode = false := by rw [← liveBoard_eq]; exact hl
        have hwn : Rules.winner u ≠ none := fun hw => by
          have := Rules.live_of_no_winner u hw; rw [hl] at this; cases this
        have hsucc : Rules.successors u = [] := by unfold Rules.successors; simp [hwn]
        simp [hl10, hsucc]
      | true =>
        have hl10 : live10 u.val.black.encode u.val.gray.encode = true := by rw [← liveBoard_eq]; exact hl
        have hlown := live10_own_oppL u.val hl10
        simp only [hl10, ↓reduceIte]
        congr 1
        rw [← succs10_own_oppL u.val]
        apply any_successors_eq u hl
        intro t p hp heq
        have hb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hlown u.val.turn hp
        have htb : t.val.black.encode = (if u.val.turn == .first then p.1 else p.2.1) := by
          rw [← heq]; exact hb.2.2.2.2.1
        have htg : t.val.gray.encode = (if u.val.turn == .first then p.2.1 else p.1) := by
          rw [← heq]; exact hb.2.2.2.2.2
        have htt : t.val.turn = u.val.turn.other := by rw [← heq]; exact hb.2.2.2.1
        have htl : Rules.liveBoard t.val = p.2.2 := by rw [← heq]; exact hb.2.1
        have hbeq : (t.val == target) =
            (t.val.black.encode == target.black.encode &&
             t.val.gray.encode == target.gray.encode &&
             t.val.turn == target.turn) := by
          have h : ∀ (x y : Board), (x == y) =
              (x.black.encode == y.black.encode &&
               x.gray.encode == y.gray.encode &&
               x.turn == y.turn) := by
            intro ⟨xb, xg, xt⟩ ⟨yb, yg, yt⟩
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨fun h => by injection h with h1 h2 h3; exact ⟨⟨by rw [h1], by rw [h2]⟩, h3⟩,
                   fun ⟨⟨h1, h2⟩, h3⟩ => by rw [CellSet.encode_injective h1, CellSet.encode_injective h2, h3]⟩
          exact h t.val target
        rw [hbeq, htb, htg, htt, closes10L_eq, htb, htg, htt]
        congr 2
        cases hp22 : p.2.2 with
        | false =>
          have htw : Rules.winner t ≠ none := by
            change Rules.boardWinner t.val ≠ none
            rw [← heq, hb.2.2.1, hp22]; simp
          have hts : Rules.successors t = [] := by unfold Rules.successors; simp [htw]
          simp [hts]
        | true =>
          have htl' : Rules.liveBoard t.val = true := by rw [htl, hp22]
          have htl10 : live10 t.val.black.encode t.val.gray.encode = true := by rw [← liveBoard_eq]; exact htl'
          have htlown := live10_own_oppL t.val htl10
          have htsucc : succs10 (Rules.own t.val).encode (Rules.opponent t.val).encode =
              succs10 (if u.val.turn.other == .first then (if u.val.turn == .first then p.1 else p.2.1)
                       else (if u.val.turn == .first then p.2.1 else p.1))
                (if u.val.turn.other == .first then (if u.val.turn == .first then p.2.1 else p.1)
                 else (if u.val.turn == .first then p.1 else p.2.1)) := by
            rw [succs10_own_oppL, htb, htg, htt]
          simp only [↓reduceIte]
          rw [← htsucc]
          apply all_successors_eq t htl'
          intro z q hq hzeq
          have hzb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) htlown t.val.turn hq
          have hzw : (Rules.winner z == none) = q.2.2 := by
            change (Rules.boardWinner z.val == none) = q.2.2
            rw [← hzeq, hzb.2.2.1]
            cases q.2.2 <;> rfl
          rw [hzw, holdWith10_eq ms n z]
          have hzb1 : z.val.black.encode = (if u.val.turn.other == .first then q.1 else q.2.1) := by
            rw [← hzeq, hzb.2.2.2.2.1, htt]
          have hzg1 : z.val.gray.encode = (if u.val.turn.other == .first then q.2.1 else q.1) := by
            rw [← hzeq, hzb.2.2.2.2.2, htt]
          have hzt1 : z.val.turn = u.val.turn := by
            rw [← hzeq, hzb.2.2.2.1, htt, Player.other_other]
          rw [hzb1, hzg1, hzt1]

private theorem holdGWith10_eq (ms : List (Board × Board)) (n : Nat) (t : Pos) :
    holdGWith ms n t = holdGWith10 (encMovesL ms) n t.val.black.encode t.val.gray.encode t.val.turn := by
  unfold holdGWith holdGWith10
  cases hl : Rules.liveBoard t.val with
  | false =>
    have hl10 : live10 t.val.black.encode t.val.gray.encode = false := by rw [← liveBoard_eq]; exact hl
    have hwn : Rules.winner t ≠ none := fun hw => by
      have := Rules.live_of_no_winner t hw; rw [hl] at this; cases this
    have hsucc : Rules.successors t = [] := by unfold Rules.successors; simp [hwn]
    simp [hl10, hsucc]
  | true =>
    have hl10 : live10 t.val.black.encode t.val.gray.encode = true := by rw [← liveBoard_eq]; exact hl
    have hlown := live10_own_oppL t.val hl10
    simp only [hl10, ↓reduceIte]
    rw [← succs10_own_oppL t.val]
    apply all_successors_eq t hl
    intro z q hq hzeq
    have hzb := decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hlown t.val.turn hq
    have hzw : (Rules.winner z == none) = q.2.2 := by
      change (Rules.boardWinner z.val == none) = q.2.2
      rw [← hzeq, hzb.2.2.1]
      cases q.2.2 <;> rfl
    rw [hzw, holdWith10_eq ms n z, ← hzeq, hzb.2.2.2.1, hzb.2.2.2.2.1, hzb.2.2.2.2.2]

private def moves10 : List (Nat × (Nat × Nat × Player)) := [(26885, (37, 26, .second)), (100613, (21, 98, .second)), (287362, (672, 280, .second)), (361090, (656, 352, .second)), (43269, (21, 42, .second)), (84229, (37, 82, .second)), (303746, (656, 296, .second)), (344706, (672, 336, .second)), (166149, (21, 162, .second)), (542981, (37, 530, .second)), (296578, (656, 289, .second)), (283266, (672, 276, .second)), (180485, (517, 176, .second)), (573701, (133, 560, .second)), (50818, (644, 49, .second)), (53890, (641, 52, .second)), (57859, (259, 56, .second)), (114822, (262, 112, .second)), (57732, (386, 56, .second)), (115457, (770, 112, .second)), (90371, (261, 88, .second)), (106758, (261, 104, .second)), (90498, (642, 88, .second)), (107266, (642, 104, .second)), (106755, (261, 104, .second)), (90374, (261, 88, .second)), (106882, (642, 104, .second)), (90882, (642, 88, .second)), (114947, (261, 112, .second)), (57606, (261, 56, .second)), (115074, (642, 112, .second)), (58114, (642, 56, .second)), (172291, (261, 168, .second)), (606470, (261, 592, .second)), (42370, (642, 41, .second)), (86786, (642, 84, .second)), (180483, (261, 176, .second)), (573702, (261, 560, .second)), (50562, (642, 49, .second)), (54018, (642, 52, .second)), (549123, (261, 536, .second)), (229638, (261, 224, .second)), (29058, (642, 28, .second)), (100098, (642, 97, .second)), (90627, (35, 88, .second)), (106630, (22, 104, .second)), (90500, (416, 88, .second)), (107265, (784, 104, .second)), (107011, (529, 104, .second)), (90246, (164, 88, .second)), (106884, (148, 104, .second)), (90881, (545, 88, .second)), (229891, (259, 224, .second)), (548998, (262, 536, .second)), (99716, (386, 97, .second)), (29441, (770, 28, .second)), (213251, (261, 208, .second)), (565510, (261, 552, .second)), (83330, (642, 81, .second)), (45826, (642, 44, .second)), (688387, (261, 672, .second)), (672006, (261, 656, .second)), (38274, (642, 37, .second)), (22274, (642, 21, .second)), (721155, (261, 704, .second)), (663814, (261, 648, .second)), (71042, (642, 69, .second)), (14082, (642, 13, .second)), (344579, (522, 336, .second)), (303238, (194, 296, .second)), (84356, (268, 82, .second)), (43777, (321, 42, .second)), (83466, (642, 81, .second)), (45250, (642, 44, .second)), (213260, (261, 208, .second)), (565569, (261, 552, .second)), (115210, (515, 112, .second)), (57538, (134, 56, .second)), (114956, (388, 112, .second)), (57665, (769, 56, .second)), (213514, (552, 208, .second)), (565442, (208, 552, .second)), (83212, (44, 81, .second)), (45377, (81, 44, .second)), (283146, (642, 276, .second)), (296130, (642, 289, .second)), (542988, (261, 530, .second)), (166209, (261, 162, .second)), (311818, (642, 304, .second)), (311490, (642, 304, .second)), (51468, (261, 50, .second)), (51521, (261, 50, .second)), (329226, (642, 321, .second)), (274626, (642, 268, .second)), (198924, (261, 194, .second)), (534849, (261, 522, .second)), (360970, (642, 352, .second)), (286914, (642, 280, .second)), (100620, (261, 98, .second)), (26945, (261, 26, .second)), (459274, (42, 448, .second)), (794818, (82, 776, .second)), (68876, (296, 67, .second)), (14657, (336, 14, .second)), (360963, (536, 352, .second)), (286854, (224, 280, .second)), (100740, (28, 98, .second)), (27393, (97, 26, .second)), (459267, (35, 448, .second)), (794758, (22, 776, .second)), (68996, (416, 67, .second)), (15105, (784, 14, .second)), (90243, (161, 88, .second)), (107014, (532, 104, .second)), (90497, (161, 88, .second)), (107268, (532, 104, .second)), (28833, (131, 28, .second)), (99860, (518, 97, .second)), (549025, (385, 536, .second)), (229908, (772, 224, .second)), (57475, (134, 56, .second)), (115206, (515, 112, .second)), (57729, (769, 56, .second)), (115460, (388, 112, .second)), (75937, (49, 74, .second)), (76308, (52, 74, .second)), (336033, (176, 328, .second)), (336404, (560, 328, .second)), (90245, (161, 88, .second)), (107013, (532, 104, .second)), (90753, (161, 88, .second)), (107140, (532, 104, .second)), (11908, (672, 11, .second)), (72321, (656, 70, .second)), (401925, (37, 392, .second)), (852101, (21, 832, .second)), (13984, (560, 13, .second)), (71312, (176, 69, .second)), (663589, (52, 648, .second)), (720917, (49, 704, .second)), (26272, (224, 25, .second)), (103056, (536, 100, .second)), (155685, (97, 152, .second)), (622613, (28, 608, .second)), (11488, (112, 11, .second)), (72216, (56, 70, .second)), (401505, (112, 392, .second)), (851996, (56, 832, .second)), (26848, (352, 26, .second)), (100888, (280, 98, .second)), (286817, (98, 280, .second)), (360476, (26, 352, .second)), (271584, (112, 265, .second)), (332312, (56, 324, .second)), (141409, (112, 138, .second)), (591900, (56, 578, .second)), (286944, (194, 280, .second)), (360984, (522, 352, .second)), (26721, (321, 26, .second)), (100380, (268, 98, .second)), (25794, (134, 25, .second)), (102922, (515, 100, .second)), (155969, (769, 152, .second)), (622860, (388, 608, .second)), (271554, (82, 265, .second)), (332298, (42, 324, .second)), (141633, (336, 138, .second)), (592140, (296, 578, .second)), (279746, (134, 273, .second)), (299530, (515, 292, .second)), (149825, (769, 146, .second)), (559372, (388, 546, .second)), (303298, (82, 296, .second)), (344586, (42, 336, .second)), (43329, (336, 42, .second)), (84236, (296, 82, .second)), (549058, (224, 536, .second)), (229898, (536, 224, .second)), (28993, (97, 28, .second)), (99596, (28, 97, .second)), (527584, (104, 515, .second)), (137752, (88, 134, .second)), (397409, (104, 388, .second)), (787484, (88, 769, .second)), (533728, (112, 521, .second)), (201240, (56, 196, .second)), (143457, (112, 140, .second)), (590876, (56, 577, .second)), (534752, (112, 522, .second)), (199192, (56, 194, .second)), (274529, (112, 268, .second)), (328732, (56, 321, .second)), (541920, (104, 529, .second)), (168472, (88, 164, .second)), (151649, (104, 148, .second)), (558108, (88, 545, .second)), (794848, (112, 776, .second)), (459288, (56, 448, .second)), (14433, (112, 14, .second)), (68636, (56, 67, .second))]
private theorem moves10_eq : encMovesL moves = moves10 := by decide

private theorem holdB_eq10 (n : Nat) (u : Pos) :
    holdB n u = holdWith10 moves10 n u.val.black.encode u.val.gray.encode u.val.turn := by
  unfold holdB; rw [holdWith10_eq, moves10_eq]

private theorem holdG_eq10 (n : Nat) (t : Pos) :
    holdG n t = holdGWith10 moves10 n t.val.black.encode t.val.gray.encode t.val.turn := by
  unfold holdG; rw [holdGWith10_eq, moves10_eq]

private theorem h01_check : holdB 11 h01 = true := by rw [holdB_eq10]; decide +kernel
private theorem h02_check : holdB 11 h02 = true := by rw [holdB_eq10]; decide +kernel
private theorem h03_check : holdB 11 h03 = true := by rw [holdB_eq10]; decide +kernel

end Fast10Bridge

set_option maxRecDepth 100000 in
theorem v3_check : holdG 3 v3 = true := by rw [holdG_eq10]; decide +kernel
set_option maxRecDepth 100000 in
theorem v5_check : holdG 5 v5 = true := by rw [holdG_eq10]; decide +kernel
set_option maxRecDepth 100000 in
theorem h05_check : holdG 9 h05 = true := by rw [holdG_eq10]; decide +kernel
set_option maxRecDepth 100000 in
theorem h04_check : holdG 9 h04 = true := by rw [holdG_eq10]; decide +kernel
set_option maxRecDepth 100000 in
theorem roots_check : holdB 11 h01 = true ∧ holdB 11 h02 = true ∧ holdB 11 h03 = true :=
  ⟨h01_check, h02_check, h03_check⟩

/-- **Theorem V3.** At `aci/bef;G` Gray cannot win within 4 plies. -/
theorem v3_no_four : GrayNoWin v3 4 := holdG_sound (by decide) rfl v3_check

/-- **Theorem V5.** At `abj/efg;G` Gray cannot win within 6 plies. -/
theorem v5_no_six : GrayNoWin v5 6 := holdG_sound (by decide) rfl v5_check

/-- **Theorems M1, M2.** At `afh/deg;G` and `fhj/abd;G` Gray cannot win within 10 plies. -/
theorem h05_no_ten : GrayNoWin h05 10 := holdG_sound (by decide) rfl h05_check
theorem h04_no_ten : GrayNoWin h04 10 := holdG_sound (by decide) rfl h04_check

/-- **Theorem L.** At the three roots the winner has no win within 11 plies. -/
theorem h01_no_eleven : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h01 11 :=
  hold_sound 11 h01 rfl (by decide) roots_check.1
theorem h02_no_eleven : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h02 11 :=
  hold_sound 11 h02 rfl (by decide) roots_check.2.1
theorem h03_no_eleven : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ h03 11 :=
  hold_sound 11 h03 rfl (by decide) roots_check.2.2

/-- The table: 50 rows, 200 pairs. -/
theorem rows_length : rows.length = 50 := by decide +kernel
theorem moves_length : moves.length = 200 := by decide +kernel

/-- No two pairs of the table disagree, and no move of the table pushes (Gray's cells stay). -/
theorem moves_function : moves.all (fun m => replyIn moves m.1 == some m.2) = true := by decide +kernel
theorem moves_no_push : moves.all (fun m => m.1.gray == m.2.gray) = true := by decide +kernel

end Abalone.LowerHuman
