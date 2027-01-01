import Abalone.StructuralProse
import Abalone.SearchSolution

/-!
# The rest of the prose classifications: S-CURRENT's single exits and DN-S's reverse moves

`StructuralProse` stated the tables of E-DIRECT, DN-S and S-CURRENT sections 2-3. This module
states what was left:

* **S-CURRENT section 4.** The seven single exits SS1-SS7: each is a live S board without an
  immediate ejection whose only remaining move is the one printed, for the reason printed (R's
  predecessor, the deep loss H_L, the small concession SQ1/SQ2, or a base of height 0 with PK4's
  robust shape or AK's anchor). They are the seven `n = 1` cells of the thirty-cell table up to a
  frame (`ss_ok`, `ss_cells`).
* **S-CURRENT section 5, threats III/IV.** On every live S board without an immediate ejection
  where the side not to move threatens a quiet push onto both centers: no remaining move means a
  loss within 12 plies; one remaining move means one of the 56 images of SS1-SS7; two or more
  mean the board is in R, so the mover does not lose (`threat_cases`). The images of SS1/2/4/6 are
  draws, those of SS3 losses, those of SS5/7 wins of the mover (`ss_status`, read off the search).
* **DN-S, the reverse moves.** For each of the three deep losses, the reverse quiet moves of a
  group of Gray marbles are classified as off the board, onto Black, onto another Gray marble,
  leaving Gray without a center, or a predecessor; the predecessors are exactly the rows of DN-S
  (`reverse_rows`), and every S board with a move to a deep loss is one of them
  (`reverse_complete`).

The losses, wins and draws of the second item come from `SearchSolution`; the non-loss on R comes
from `RColorNonloss.protected_nonloss`. No level or chapter table is used.
-/

set_option linter.constructorNameAsVariable false

namespace Abalone.StructuralProseRest
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter
open Abalone.StructuralArgument (onLive sqRows)
open Abalone.StructuralProse (remaining pushes img dnsRows everyBoard rowAll partB everyBoard_of_parts inventory quiet quiet_all)

/-! ## Boards -/

theorem onLive_eq {p : Rules.Position → Bool} (s : Rules.Position) (live : Rules.winner s = none) :
    onLive p s.val = p s := by
  have board := Rules.live_of_no_winner s live
  simp only [onLive, board, ↓reduceDIte]
  rfl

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

/-! ## S-CURRENT section 4: the seven single exits -/

inductive Exit | rPred | deepLoss | sq (k : Nat) | robustBase | anchorBase

/-- A single exit: the board (Black to move), Black's marbles after the only remaining move, and
the reason the prose gives. -/
structure Single where
  board : Board
  move : CellSet
  why : Exit

/-- SS1-SS7. -/
def ssRows : List Single :=
  [⟨board [a,c,e] [b,f,g] .first, CellSet.ofList [c,d,e], .rPred⟩,
   ⟨board [a,c,e] [f,g,h] .first, CellSet.ofList [c,d,e], .rPred⟩,
   ⟨board [a,c,e] [f,g,j] .first, CellSet.ofList [c,d,e], .deepLoss⟩,
   ⟨board [a,e,i] [b,f,g] .first, CellSet.ofList [d,e,i], .robustBase⟩,
   ⟨board [a,e,i] [f,g,h] .first, CellSet.ofList [d,e,i], .sq 2⟩,
   ⟨board [a,f,i] [d,e,h] .first, CellSet.ofList [a,i,j], .anchorBase⟩,
   ⟨board [b,e,i] [c,f,g] .first, CellSet.ofList [a,b,e], .sq 1⟩]

/-- The board after the exit (Gray to move). -/
def after (r : Single) : Board := ⟨r.move, r.board.gray, .second⟩

def baseGate (x : Board) : Bool := (RMemory.gate x).map RMemory.GateRef.kind == some .BASE

/-- The row is a live S board without an immediate ejection, its only remaining move reaches
`after`, and the printed reason holds: the board is R's predecessor, or it is the deep loss, or
the move reaches the small concession, or a base of height 0 with PK4's robust Black shape or
AK's anchor. -/
def exitOk (r : Single) : Bool :=
  kindS r.board && !RMemory.immediate r.board &&
  onLive (fun s => remaining s == [r.move] && (Rules.successors s).any (·.val == after r)) r.board &&
  match r.why with
  | .rPred => RSource.protectedSource .first r.board
  | .deepLoss => deepLosses.contains r.board
  | .sq k => (sqRows.map Prod.fst)[k]? == some (after r)
  | .robustBase => RMemory.robust (after r).black && baseGate (after r)
  | .anchorBase => RMemory.anchor (after r) && baseGate (after r)

/-! ### 10-bit fast mirrors -/

private theorem live10_own_opp_local (s : Board) (hlive : Rules.liveBoard s = true) :
    XFoundation.Fast10.live10 (Rules.own s).encode (Rules.opponent s).encode = true := by
  rw [XFoundation.Fast10.liveBoard_eq] at hlive
  rcases s with ⟨bl, gr, tu⟩
  cases tu with
  | first => exact hlive
  | second =>
    simp only [Rules.own, Rules.opponent, XFoundation.Fast10.live10, Bool.and_eq_true,
      beq_iff_eq] at hlive ⊢
    exact ⟨⟨by rw [Nat.and_comm]; exact hlive.1.1, hlive.2⟩, hlive.1.2⟩

private theorem rmem_own_eq (s : Board) : RMemory.own s = Rules.own s := by
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

private theorem rmem_other_eq (s : Board) : RMemory.other s = Rules.opponent s := by
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

private theorem own_opp_of_dnb {t : Board} {tu : Player} {p : Nat × Nat × Bool}
    (h1 : t.turn = tu.other)
    (h2 : t.black.encode = if tu == .first then p.1 else p.2.1)
    (h3 : t.gray.encode = if tu == .first then p.2.1 else p.1) :
    (Rules.own t).encode = p.2.1 ∧ (Rules.opponent t).encode = p.1 := by
  unfold Rules.own Rules.opponent
  rw [h1]
  cases tu with
  | first => simp at h2 h3; exact ⟨h3, h2⟩
  | second => simp at h2 h3; exact ⟨h2, h3⟩

private def c0_10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.imm10 own opp || XFoundation.Fast10.bothCenters10 own

private theorem c0_eq10 (s : Board) :
    c0 s = c0_10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold c0 c0_10
  rw [XFoundation.Fast10.immediate_eq, rmem_own_eq, XFoundation.Fast10.bothCenters_eq]
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

private def safeArrival10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.bothCenters10 opp && !XFoundation.Fast10.imm10 own opp

private theorem safeArrival_eq10 (s : Board) :
    safeArrival s = safeArrival10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold safeArrival safeArrival10
  rw [XFoundation.Fast10.immediate_eq, rmem_other_eq, XFoundation.Fast10.bothCenters_eq]
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

private def c1_10 (own opp : Nat) : Bool :=
  (XFoundation.Fast10.succs10 own opp).any fun p => p.2.2 && safeArrival10 p.2.1 p.1

private theorem c1_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (Rules.successors s).any safeEntry = c1_10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold c1_10
  apply XFoundation.Fast10.any_successors_eq s hl
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn hp
  rw [heq] at hb
  obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  unfold safeEntry
  change (Rules.boardWinner t.val == none && safeArrival t.val) = _
  rw [hb.2.2.1, safeArrival_eq10, hto, htw]
  cases p.2.2 <;> simp

private def conceded10 (own opp : Nat) : Bool := c0_10 own opp || c1_10 own opp

private theorem conceded_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (c0 s.val || (Rules.successors s).any safeEntry) =
      conceded10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold conceded10; rw [c0_eq10, c1_eq10 s hl]

private def remaining10 (own opp : Nat) : List Nat :=
  ((XFoundation.Fast10.succs10 own opp).filter fun p => !p.2.2 || !conceded10 p.2.1 p.1).map (·.1)

private theorem remaining_map_encode (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (remaining s).map CellSet.encode =
      remaining10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold remaining remaining10
  have hconv : (Rules.successors s).filter StructuralProse.remains =
      (Rules.successors s).filter (fun t =>
        if Rules.liveBoard t.val then !conceded10 (Rules.own t.val).encode (Rules.opponent t.val).encode else true) := by
    apply List.filter_congr; intro t _
    unfold StructuralProse.remains
    cases hw : Rules.winner t with
    | some _ =>
      have hnl : Rules.liveBoard t.val = false := by
        cases hlb : Rules.liveBoard t.val with
        | false => rfl
        | true =>
          have hno := Rules.live_board_no_winner t.val hlb
          change Rules.boardWinner t.val = some _ at hw
          rw [hw] at hno; cases hno
      simp [hnl]
    | none =>
      have htl := Rules.live_of_no_winner t hw
      simp [htl, conceded_eq10 t htl]
  rw [hconv, List.map_map]
  have h1 : ((Rules.successors s).filter fun t =>
        if Rules.liveBoard t.val then !conceded10 (Rules.own t.val).encode (Rules.opponent t.val).encode else true).map
        (CellSet.encode ∘ fun t => RMemory.other t.val) =
      (((Rules.successors s).map Subtype.val).filter fun x =>
        if Rules.liveBoard x then !conceded10 (Rules.own x).encode (Rules.opponent x).encode else true).map
        (fun x => (Rules.opponent x).encode) := by
    rw [List.filter_map, List.map_map]
    congr 1; funext t; exact congrArg CellSet.encode (rmem_other_eq t.val)
  rw [h1, XFoundation.Fast10.successors_map_val s hl, List.filter_map, List.map_map]
  have hfilt : (XFoundation.Fast10.succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).filter
        ((fun x => if Rules.liveBoard x then !conceded10 (Rules.own x).encode (Rules.opponent x).encode else true) ∘
          XFoundation.Fast10.decodeNext s.val.turn) =
      (XFoundation.Fast10.succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).filter
        (fun p => !p.2.2 || !conceded10 p.2.1 p.1) := by
    apply List.filter_congr; intro p hp
    have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp_local s.val hl) s.val.turn hp
    dsimp only [Function.comp_apply]
    rw [hbd.2.1]
    cases hp22 : p.2.2 with
    | false => simp
    | true =>
      obtain ⟨hto, htw⟩ := own_opp_of_dnb hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
      simp [hto, htw]
  rw [hfilt]
  apply List.map_congr_left; intro p hp
  have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn (List.mem_filter.mp hp).1
  obtain ⟨_, htw⟩ := own_opp_of_dnb hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
  exact htw

private def pushes10 (own opp : Nat) : Bool :=
  (XFoundation.Fast10.succs10 own opp).any fun p =>
    p.2.2 && XFoundation.Fast10.bothCenters10 p.1 && p.2.1 != opp

private theorem pushes_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    pushes s = pushes10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold pushes pushes10
  apply XFoundation.Fast10.any_successors_eq s hl
  intro u p hp heq1
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn hp
  rw [heq1] at hb
  change (Rules.boardWinner u.val == none && RMemory.bothCenters (RMemory.other u.val) && RMemory.own u.val != RMemory.other s.val) = _
  rw [hb.2.2.1]
  cases hp22 : p.2.2 with
  | false => simp
  | true =>
    obtain ⟨huo, huw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    have hne : (RMemory.own u.val != Rules.opponent s.val) = (p.2.1 != (Rules.opponent s.val).encode) := by
      rw [rmem_own_eq, ← huo]
      apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
      exact ⟨fun h he => h (CellSet.encode_injective he), fun h he => h (by rw [he])⟩
    simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, rmem_other_eq,
      XFoundation.Fast10.bothCenters_eq, huw, hne]

private def kindS10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && XFoundation.Fast10.oneCenter10 opp

private theorem kindS_eq10 (x : Board) :
    kindS x = kindS10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindS kindS10
  rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, Rules.opponent, Bool.and_comm]

private def excSeeds10 : List (Nat × Nat) := [(265, 548), (145, 548), (161, 88)]
private def brSeeds10 : List (Nat × Nat) := [(21, 98), (21, 224), (515, 352)]

private theorem excSeeds10_eq :
    RSource.exceptionSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) = excSeeds10 := by
  decide
private theorem brSeeds10_eq :
    RSource.bridgeSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) = brSeeds10 := by
  decide

private theorem safeCenter_eq10 (s : Board) (hl : Rules.liveBoard s = true) :
    RSource.safeCenter s = XFoundation.Fast10.safeCenter10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold RSource.safeCenter RSource.targets RSource.moverCenters
  simp only [hl, ↓reduceDIte]
  exact XFoundation.Fast10.safeCenter10_eq ⟨s, by simp [Rules.validBoard, hl]⟩ hl

private def rSourceAdmitted10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm &&
    (XFoundation.Fast10.inOrbit10 brSeeds10 bm gm ||
      (!XFoundation.Fast10.imm10 bm gm && !XFoundation.Fast10.bothCenters10 bm &&
        !XFoundation.Fast10.bothCenters10 gm &&
        !(2 ≤ XFoundation.Fast10.victimsCount10 bm gm) &&
        if XFoundation.Fast10.safeCenter10 gm bm then
          decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
        else
          !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm &&
            XFoundation.Fast10.hasAnswer10 bm gm))

private theorem rSourceAdmitted_eq10 (s : Board) (ht : s.turn = .first) :
    RSource.admitted s = rSourceAdmitted10 s.black.encode s.gray.encode := by
  unfold RSource.admitted rSourceAdmitted10
  rw [XFoundation.Fast10.liveBoard_eq, ht, beq_self_eq_true, Bool.and_true]
  cases hl : XFoundation.Fast10.live10 s.black.encode s.gray.encode with
  | false => rfl
  | true =>
    have hlb : Rules.liveBoard s = true := by rw [XFoundation.Fast10.liveBoard_eq]; exact hl
    have hbr : RSource.bridge s = XFoundation.Fast10.inOrbit10 brSeeds10 s.black.encode s.gray.encode := by
      unfold RSource.bridge RSource.inOrbit
      rw [XFoundation.Fast10.inOrbit10_eq RSource.bridgeSeeds s (by
        intro sd hsd; simp only [RSource.bridgeSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsd
        rcases hsd with rfl | rfl | rfl <;> exact ht.symm), brSeeds10_eq]
    have hex : RSource.isException s = XFoundation.Fast10.inOrbit10 excSeeds10 s.black.encode s.gray.encode := by
      unfold RSource.isException RSource.inOrbit
      rw [XFoundation.Fast10.inOrbit10_eq RSource.exceptionSeeds s (by
        intro sd hsd; simp only [RSource.exceptionSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsd
        rcases hsd with rfl | rfl | rfl <;> exact ht.symm), excSeeds10_eq]
    have hlf : Rules.liveBoard (Rules.flipBoard s) = true := by
      rw [XFoundation.Fast10.liveBoard_eq]
      rcases s with ⟨bl, gr, tu⟩; simp only at ht; subst ht
      simp only [Rules.flipBoard, XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hl ⊢
      simp_all
    have hsc : RSource.safeCenter (Rules.flipBoard s) =
        XFoundation.Fast10.safeCenter10 s.gray.encode s.black.encode := by
      rw [safeCenter_eq10 (Rules.flipBoard s) hlf]
      rcases s with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
    have hac : RSource.answerCount s = XFoundation.Fast10.answerCount10 s.black.encode s.gray.encode := by
      unfold RSource.answerCount RSource.answers RSource.targets
      simp only [hlb, ↓reduceDIte]
      exact XFoundation.Fast10.answerCount10_eq ⟨s, by simp [Rules.validBoard, hlb]⟩ hlb ht
        RSource.safeCenter (fun t hlt => safeCenter_eq10 t hlt)
    have hv : (RSource.victims s).length = XFoundation.Fast10.victimsCount10 s.black.encode s.gray.encode :=
      XFoundation.Fast10.victimsCount10_eq s.black s.gray
    have hw0 : RSource.w0 s =
        (XFoundation.Fast10.imm10 s.black.encode s.gray.encode ||
         XFoundation.Fast10.bothCenters10 s.black.encode) := by
      unfold RSource.w0
      simp only [XFoundation.Fast10.immediate_eq, ht, beq_self_eq_true, ↓reduceIte,
          XFoundation.Fast10.bothCenters_eq]
    have hl0 : RSource.l0 s = XFoundation.Fast10.bothCenters10 s.gray.encode :=
      XFoundation.Fast10.bothCenters_eq s.gray
    simp only [Bool.true_and, hbr]
    unfold RSource.r0 RSource.category
    simp only [hlb, ht, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hw0, hl0, hv, hsc, hex, hac, XFoundation.Fast10.one_le_answerCount10_eq]
    cases XFoundation.Fast10.imm10 s.black.encode s.gray.encode <;>
      cases XFoundation.Fast10.bothCenters10 s.black.encode <;>
      cases XFoundation.Fast10.bothCenters10 s.gray.encode <;>
      cases XFoundation.Fast10.safeCenter10 s.gray.encode s.black.encode <;>
      by_cases h2 : 2 ≤ XFoundation.Fast10.victimsCount10 s.black.encode s.gray.encode <;>
      by_cases h0 : (RSource.victims s).isEmpty = true <;>
      simp [h2, h0, Bool.or_comm]

private theorem protectedSource_eq10 (s : Board) :
    RSource.protectedSource s.turn s =
      rSourceAdmitted10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold RSource.protectedSource
  have ht : (Board.normalize s.turn s).turn = .first := (Board.normalize_turn s.turn s).mpr rfl
  rw [rSourceAdmitted_eq10 _ ht]
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

theorem ss_ok : ssRows.all exitOk = true := by
  have heq : ∀ r : Single,
      onLive (fun s => remaining s == [r.move] && (Rules.successors s).any (·.val == after r)) r.board =
      (XFoundation.Fast10.live10 r.board.black.encode r.board.gray.encode &&
        remaining10 (Rules.own r.board).encode (Rules.opponent r.board).encode == [r.move.encode] &&
        (XFoundation.Fast10.succs10 (Rules.own r.board).encode (Rules.opponent r.board).encode).any fun p =>
          XFoundation.Fast10.decodeNext r.board.turn p == after r) := by
    intro r; unfold onLive
    by_cases h : Rules.liveBoard r.board = true
    · have h10 : XFoundation.Fast10.live10 r.board.black.encode r.board.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      have hlist : (remaining (StrongSolution.posOf r.board h) == [r.move]) =
          ((remaining (StrongSolution.posOf r.board h)).map CellSet.encode == [r.move.encode]) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        constructor
        · intro he; rw [he]; rfl
        · intro he; cases hr : remaining (StrongSolution.posOf r.board h) with
          | nil => rw [hr] at he; cases he
          | cons a tl => cases tl with
            | cons _ _ => rw [hr] at he; exact absurd (congrArg List.length he) (by simp)
            | nil =>
              rw [hr, List.map_cons, List.map_nil, List.cons.injEq] at he
              exact congrArg (fun z => [z]) (CellSet.encode_injective he.1)
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      rw [hlist, remaining_map_encode (StrongSolution.posOf r.board h) h,
          XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf r.board h) h
            (fun x => x == after r) (fun p => XFoundation.Fast10.decodeNext r.board.turn p == after r)
            (fun _ _ => rfl)]
      dsimp only [StrongSolution.posOf]
    · have h10 : XFoundation.Fast10.live10 r.board.black.encode r.board.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : exitOk = fun r : Single =>
      kindS r.board && !RMemory.immediate r.board &&
      (XFoundation.Fast10.live10 r.board.black.encode r.board.gray.encode &&
        remaining10 (Rules.own r.board).encode (Rules.opponent r.board).encode == [r.move.encode] &&
        (XFoundation.Fast10.succs10 (Rules.own r.board).encode (Rules.opponent r.board).encode).any fun p =>
          XFoundation.Fast10.decodeNext r.board.turn p == after r) &&
      match r.why with
      | .rPred => RSource.protectedSource .first r.board
      | .deepLoss => deepLosses.contains r.board
      | .sq k => (sqRows.map Prod.fst)[k]? == some (after r)
      | .robustBase => RMemory.robust (after r).black && baseGate (after r)
      | .anchorBase => RMemory.anchor (after r) && baseGate (after r) := by
    funext r; unfold exitOk; rw [heq r]
  rw [hfun]; decide +kernel

/-- The `n = 1` cells of the thirty-cell table. -/
def oneCells : List Board := inventory.filterMap fun (y, p, q, cl) =>
  match cl with
  | .one _ => some (board [e,p,q] [f,g,y] .first)
  | _ => none

/-- SS1-SS7 rewrite the seven `n = 1` cells by a frame, one row for each cell. -/
theorem ss_cells : oneCells.length = 7 ∧
    oneCells.all (fun x => (ssRows.filter fun r => Frame4.all.any fun fr => transform fr r.board == x).length == 1) ∧
    ssRows.all (fun r => oneCells.any fun x => Frame4.all.any fun fr => transform fr r.board == x) := by
  decide +kernel

/-- The images of SS1-SS7 under the four frames and the color swap. -/
def images (rs : List Single) : List Board :=
  rs.flatMap fun r => Frame4.all.flatMap fun fr => [false, true].map fun sw => img fr sw r.board

def ssImgs : List Board := images ssRows

theorem ss_imgs : ssImgs.length = 56 ∧ ssImgs.Nodup := by decide +kernel

/-- The images by status: draws (SS1/2/4/6), losses (SS3) and wins (SS5/7) of the mover. -/
def drawImgs : List Board := images (ssRows.filter fun r => match r.why with
  | .rPred | .robustBase | .anchorBase => true | _ => false)
def lossImgs : List Board := images (ssRows.filter fun r => match r.why with | .deepLoss => true | _ => false)
def winImgs : List Board := images (ssRows.filter fun r => match r.why with | .sq _ => true | _ => false)

open Abalone.UpperSearch (masks idx has) in
open Abalone.SearchSolution (boardsMask) in
set_option maxRecDepth 100000 in
theorem ss_masks :
    boardsMask drawImgs &&& ((masks 12).1 ||| (masks 12).2) = 0 ∧
    boardsMask lossImgs &&& (masks 12).2 = boardsMask lossImgs ∧
    boardsMask winImgs &&& (masks 12).1 = boardsMask winImgs := by decide +kernel

theorem live_imgs : ssImgs.all Rules.liveBoard = true := by decide +kernel

open Abalone.UpperSearch (masks idx has) in
theorem bit_of_mem {L : List Board} {x : Board} (h : x ∈ L) : (Abalone.SearchSolution.boardsMask L).testBit (idx x) = true := by
  unfold Abalone.SearchSolution.boardsMask
  rw [Abalone.SearchSolution.fold_bit]
  exact Or.inr ⟨x, h, rfl⟩

open Abalone.UpperSearch (masks idx has) in
/-- On the images, the search's status: SS1/2/4/6 are draws, SS3 a loss and SS5/7 a win of the
mover within 12 plies. -/
theorem ss_status (s : Rules.Position) (live : Rules.winner s = none) :
    (s.val ∈ drawImgs → Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) ∧
    (s.val ∈ lossImgs → UpperSearch.Won s.val.turn.other s 12) ∧
    (s.val ∈ winImgs → UpperSearch.Won s.val.turn s 12) := by
  obtain ⟨hd, hl, hw⟩ := ss_masks
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · have b := congrArg (fun n => n.testBit (idx s.val)) hd
    simp only [Nat.testBit_and, Nat.testBit_or, bit_of_mem m, Bool.true_and, Nat.zero_testBit] at b
    rcases Abalone.SearchSolution.classify s live with ⟨hs, _⟩ | ⟨ht, _⟩ | ⟨_, _, n1, n2⟩
    · unfold has at hs; rw [hs] at b; simp at b
    · unfold has at ht; rw [ht] at b; simp at b
    · exact ⟨n1, n2⟩
  · have b := congrArg (fun n => n.testBit (idx s.val)) hl
    simp only [Nat.testBit_and, bit_of_mem m, Bool.true_and] at b
    exact Abalone.UpperSearch.loss_of_mask s live b
  · have b := congrArg (fun n => n.testBit (idx s.val)) hw
    simp only [Nat.testBit_and, bit_of_mem m, Bool.true_and] at b
    have h12 : has (masks 12).1 s := b
    exact (Abalone.UpperSearch.sound Abalone.UpperSearch.agree 12 s live).1 h12

/-! ## S-CURRENT section 5: threats III/IV -/

def flipT (x : Board) : Board := ⟨x.black, x.gray, x.turn.other⟩

/-- A live S board without an immediate ejection, where the side not to move has a quiet push
onto both centers. -/
def threatened (x : Board) : Bool :=
  kindS x && Rules.liveBoard x && !RMemory.immediate x && onLive pushes (flipT x)

/-- No remaining move: lost within 12; one: an image of SS1-SS7; more: in R. -/
def threatCheck (x : Board) : Bool :=
  !threatened x || onLive (fun s => match remaining s with
    | [] => (UpperSearch.masks 12).2.testBit (UpperSearch.idx s.val)
    | [_] => ssImgs.contains s.val
    | _ :: _ :: _ => RSource.protectedSource s.val.turn s.val) x

private def threatCheck10 (ssB : List (Nat × Nat × Player)) (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(kindS10 own opp && XFoundation.Fast10.live10 bm gm && !XFoundation.Fast10.imm10 own opp &&
      pushes10 opp own) ||
    match remaining10 own opp with
    | [] => (UpperSearch.masks 12).2.testBit (UpperSearch.idx ⟨CellSet.decode bm, CellSet.decode gm, tu⟩)
    | [_] => ssB.contains (bm, gm, tu)
    | _ :: _ :: _ => rSourceAdmitted10 own opp

private def ssImgs10 : List (Nat × Nat × Player) :=
  ssImgs.map fun b => (b.black.encode, b.gray.encode, b.turn)

private theorem threat_part_eq (k : Nat) :
    partB k threatCheck =
      ((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).all fun bm =>
        XFoundation.Fast10.tripleMasks.all fun gm =>
          let ss := ssImgs10
          threatCheck10 ss bm gm .first && threatCheck10 ss bm gm .second := by
  unfold partB
  rw [XFoundation.Fast10.triples_eq_decode, ← List.map_drop, ← List.map_take, List.all_map]
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
  have hmem : ∀ bm ∈ (XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12,
      rowAll threatCheck (CellSet.decode bm) =
      XFoundation.Fast10.tripleMasks.all fun gm =>
        threatCheck10 ssImgs10 bm gm .first && threatCheck10 ssImgs10 bm gm .second := by
    intro bm hbm
    have hbl : bm < 1024 := XFoundation.Fast10.tripleMasks_lt (List.mem_of_mem_drop (List.mem_of_mem_take hbm))
    unfold rowAll
    rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
    have hpt : ∀ gm ∈ XFoundation.Fast10.tripleMasks, ∀ tu : Player,
        threatCheck ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = threatCheck10 ssImgs10 bm gm tu := by
      intro gm hgm tu
      have hgl : gm < 1024 := XFoundation.Fast10.tripleMasks_lt hgm
      let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
      let y : Board := flipT x
      have hbm' : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hbl
      have hgm' : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hgl
      have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
        cases tu <;> simp [Rules.own, x, hbm', hgm']
      have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
        cases tu <;> simp [Rules.opponent, x, hbm', hgm']
      have himm : RMemory.immediate x = XFoundation.Fast10.imm10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) := by
        rw [XFoundation.Fast10.immediate_eq, hbm', hgm']; cases tu <;> rfl
      have hss : ssImgs.contains x = ssImgs10.contains (bm, gm, tu) := by
        apply Bool.eq_iff_iff.mpr; simp only [ssImgs10, List.contains_iff_mem, List.mem_map]
        constructor
        · intro h; exact ⟨x, h, by simp [x, hbm', hgm']⟩
        · rintro ⟨b, hb', hmk⟩
          simp only [Prod.mk.injEq] at hmk
          obtain ⟨e1, e2, e3⟩ := hmk
          have eb := CellSet.encode_injective (e1.trans hbm'.symm)
          have eg := CellSet.encode_injective (e2.trans hgm'.symm)
          rcases b with ⟨_, _, _⟩; dsimp [x] at eb eg e3 ⊢; subst eb eg e3; exact hb'
      unfold threatCheck threatened threatCheck10
      rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, hbm', hgm', himm, hown, hopp]
      unfold onLive
      by_cases hl : Rules.liveBoard x = true
      · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
          rw [← hbm', ← hgm', ← XFoundation.Fast10.liveBoard_eq]; exact hl
        have hly : Rules.liveBoard y = true := by
          rw [XFoundation.Fast10.liveBoard_eq]
          change XFoundation.Fast10.live10 x.black.encode x.gray.encode = true
          rw [hbm', hgm']; exact hl10
        have hyo : (Rules.own y).encode = (Rules.opponent x).encode := by cases tu <;> rfl
        have hyw : (Rules.opponent y).encode = (Rules.own x).encode := by cases tu <;> rfl
        have hp : pushes (StrongSolution.posOf y hly) =
            pushes10 (if tu == .first then gm else bm) (if tu == .first then bm else gm) := by
          rw [pushes_eq10 _ hly]; change pushes10 (Rules.own y).encode (Rules.opponent y).encode = _
          rw [hyo, hyw, hown, hopp]
        have hrem : (remaining (StrongSolution.posOf x hl)).map CellSet.encode =
            remaining10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) := by
          rw [remaining_map_encode _ hl]; change remaining10 (Rules.own x).encode (Rules.opponent x).encode = _
          rw [hown, hopp]
        have hsrc : RSource.protectedSource x.turn x =
            rSourceAdmitted10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) := by
          rw [protectedSource_eq10, hown, hopp]
        have hl' : Rules.liveBoard { black := CellSet.decode bm, gray := CellSet.decode gm, turn := tu } = true := hl
        have hly' : Rules.liveBoard (flipT { black := CellSet.decode bm, gray := CellSet.decode gm, turn := tu }) = true := hly
        simp only [hl', hly', ↓reduceDIte, hl10, Bool.and_true]
        rw [show pushes (StrongSolution.posOf (flipT { black := CellSet.decode bm, gray := CellSet.decode gm, turn := tu }) hly') =
              pushes10 (if tu == .first then gm else bm) (if tu == .first then bm else gm) from hp]
        rw [← hrem]
        cases hr : remaining (StrongSolution.posOf x hl) with
        | nil => rfl
        | cons a tl =>
          cases tl with
          | nil => congr 1
          | cons b tl' => congr 1
      · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
          rw [← hbm', ← hgm', ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
        simp [hl10]
    exact ⟨fun hf gm hgm => by
             have h := hf gm hgm
             simp only [Function.comp_apply, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
             exact ⟨hpt gm hgm .first ▸ h.1, hpt gm hgm .second ▸ h.2⟩,
           fun hg gm hgm => by
             have h := hg gm hgm
             simp only [Function.comp_apply, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
             exact ⟨(hpt gm hgm .first).symm ▸ h.1, (hpt gm hgm .second).symm ▸ h.2⟩⟩
  have hmem' : ∀ bm ∈ (XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12,
      (rowAll threatCheck (CellSet.decode bm) = true) ↔
      (∀ gm ∈ XFoundation.Fast10.tripleMasks,
        (threatCheck10 ssImgs10 bm gm .first && threatCheck10 ssImgs10 bm gm .second) = true) := by
    intro bm hbm
    rw [hmem bm hbm, List.all_eq_true]
  exact ⟨fun hf bm hbm => (hmem' bm hbm).mp (hf bm hbm),
         fun hg bm hbm => (hmem' bm hbm).mpr (hg bm hbm)⟩

theorem threat_0 : partB 0 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_1 : partB 1 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_2 : partB 2 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_3 : partB 3 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_4 : partB 4 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_5 : partB 5 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_6 : partB 6 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_7 : partB 7 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_8 : partB 8 threatCheck = true := by rw [threat_part_eq]; decide +kernel
theorem threat_9 : partB 9 threatCheck = true := by rw [threat_part_eq]; decide +kernel

theorem threat_all : everyBoard threatCheck = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact threat_0
  | 1, _ => exact threat_1
  | 2, _ => exact threat_2
  | 3, _ => exact threat_3
  | 4, _ => exact threat_4
  | 5, _ => exact threat_5
  | 6, _ => exact threat_6
  | 7, _ => exact threat_7
  | 8, _ => exact threat_8
  | 9, _ => exact threat_9

/-- S-CURRENT section 5 for the threats III/IV. -/
theorem threat_cases (s : Rules.Position) (live : Rules.winner s = none) (h : threatened s.val = true) :
    (remaining s = [] → UpperSearch.Won s.val.turn.other s 12) ∧
    ((remaining s).length = 1 → s.val ∈ ssImgs) ∧
    (2 ≤ (remaining s).length → Nonloss Rules.game s.val.turn s) := by
  have c := everyBoard_at threat_all s.val (Rules.live_of_no_winner s live)
  simp only [threatCheck, h, Bool.not_true, Bool.false_or] at c
  rw [onLive_eq s live] at c
  rcases hr : remaining s with _ | ⟨m, _ | ⟨m2, rest⟩⟩
  · rw [hr] at c
    exact ⟨fun _ => UpperSearch.loss_of_mask s live c, fun l => by simp at l, fun l => by simp at l⟩
  · rw [hr] at c
    exact ⟨fun e => by simp at e, fun _ => by simpa using c, fun l => by simp at l⟩
  · rw [hr] at c
    exact ⟨fun e => by simp at e, fun l => by simp at l, fun _ => RColorNonloss.protected_nonloss _ s c⟩

/-! ## DN-S: the reverse moves into the three deep losses -/

inductive Why | off | black | own | noCenter | notMove | ok
  deriving DecidableEq

/-- Every quiet reverse move at `x` (Black to move, Gray moved last): a segment of Gray marbles and
a direction, the reason it is excluded, and the board before. The origin is the segment moved
back; it must be on the board, off Black, off the other Gray marbles, the board before must be S,
and the forward move must be a move of the rules. -/
def revs (x : Board) : List (List Cell10 × (Int × Int) × Why × Board) :=
  (Rules.segments.filter fun sg => sg.cells.all x.gray.has).flatMap fun sg => Rules.directions.map fun dd =>
    match sg.cells.mapM (fun cl => Rules.neighbor cl (-dd.1, -dd.2)) with
    | none => (sg.cells, dd, .off, x)
    | some o =>
      let p : Board := ⟨x.black, Rules.replace x.gray sg.cells o, .second⟩
      if o.any x.black.has then (sg.cells, dd, .black, p)
      else if (o.filter fun cl => !sg.cells.contains cl).any x.gray.has then (sg.cells, dd, .own, p)
      else if !kindS p then (sg.cells, dd, .noCenter, p)
      else if !onLive (fun s => (Rules.successors s).any (·.val == x)) p then (sg.cells, dd, .notMove, p)
      else (sg.cells, dd, .ok, p)

def okPreds (x : Board) : List Board := (revs x).filterMap fun r => if r.2.2.1 = .ok then some r.2.2.2 else none

def rowPreds (x : Board) : List Board := (dnsRows.filter (·.arr == x)).map (·.pred)

private def reaches10 (p x : Board) : Bool :=
  XFoundation.Fast10.live10 p.black.encode p.gray.encode &&
    (XFoundation.Fast10.succs10 (Rules.own p).encode (Rules.opponent p).encode).any fun q =>
      XFoundation.Fast10.decodeNext p.turn q == x

private theorem reaches_eq10 (p x : Board) :
    onLive (fun s => (Rules.successors s).any (·.val == x)) p = reaches10 p x := by
  unfold onLive reaches10
  by_cases h : Rules.liveBoard p = true
  · have h10 : XFoundation.Fast10.live10 p.black.encode p.gray.encode = true := by
      rw [← XFoundation.Fast10.liveBoard_eq]; exact h
    simp only [h, ↓reduceDIte, h10, Bool.true_and]
    exact XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf p h) h
      (fun u => u == x) (fun q => XFoundation.Fast10.decodeNext p.turn q == x) (fun _ _ => rfl)
  · have h10 : XFoundation.Fast10.live10 p.black.encode p.gray.encode = false := by
      rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
    simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]

/-- No reverse move that passes the four exclusions fails to be a move, and the predecessors are
exactly the rows of DN-S. -/
theorem reverse_rows : deepLosses.all (fun x => !(revs x).any (·.2.2.1 == .notMove) &&
    (okPreds x).length == (rowPreds x).length &&
    (okPreds x).all (rowPreds x).contains && (rowPreds x).all (okPreds x).contains) = true := by
  have hrevs : ∀ x, revs x = (Rules.segments.filter fun sg => sg.cells.all x.gray.has).flatMap fun sg =>
      Rules.directions.map fun dd =>
        match sg.cells.mapM (fun cl => Rules.neighbor cl (-dd.1, -dd.2)) with
        | none => (sg.cells, dd, .off, x)
        | some o =>
          let p : Board := ⟨x.black, Rules.replace x.gray sg.cells o, .second⟩
          if o.any x.black.has then (sg.cells, dd, .black, p)
          else if (o.filter fun cl => !sg.cells.contains cl).any x.gray.has then (sg.cells, dd, .own, p)
          else if !kindS p then (sg.cells, dd, .noCenter, p)
          else if !reaches10 p x then (sg.cells, dd, .notMove, p)
          else (sg.cells, dd, .ok, p) := by
    intro x; unfold revs; simp only [reaches_eq10]
  unfold okPreds; simp only [hrevs]; decide +kernel

def predScan (x : Board) : Bool := (UpperSearch.boardsOf x.black).all fun p =>
  !(p.turn == .second && kindS p && onLive (fun s => (Rules.successors s).any (·.val == x)) p) ||
    (okPreds x).contains p

theorem pred_scan : deepLosses.all predScan = true := by
  have hrevs : ∀ x, revs x = (Rules.segments.filter fun sg => sg.cells.all x.gray.has).flatMap fun sg =>
      Rules.directions.map fun dd =>
        match sg.cells.mapM (fun cl => Rules.neighbor cl (-dd.1, -dd.2)) with
        | none => (sg.cells, dd, .off, x)
        | some o =>
          let p : Board := ⟨x.black, Rules.replace x.gray sg.cells o, .second⟩
          if o.any x.black.has then (sg.cells, dd, .black, p)
          else if (o.filter fun cl => !sg.cells.contains cl).any x.gray.has then (sg.cells, dd, .own, p)
          else if !kindS p then (sg.cells, dd, .noCenter, p)
          else if !reaches10 p x then (sg.cells, dd, .notMove, p)
          else (sg.cells, dd, .ok, p) := by
    intro x; unfold revs; simp only [reaches_eq10]
  unfold predScan okPreds; simp only [reaches_eq10, hrevs]; decide +kernel

theorem deep_facts : deepLosses.all (fun x => Rules.liveBoard x && !kindA x && x.turn == .first) = true := by
  decide +kernel

/-- Every S board with a move into a deep loss is the predecessor of a DN-S row. -/
theorem reverse_complete (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (move : t ∈ Rules.successors s) (deep : t.val ∈ deepLosses) : s.val ∈ rowPreds t.val := by
  have board := Rules.live_of_no_winner s live
  have fx := List.all_eq_true.mp deep_facts _ deep
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at fx
  obtain ⟨⟨tl, nA⟩, tf⟩ := fx
  have q := everyBoard_at quiet_all s.val board
  simp only [quiet, kind, board, Bool.and_self, Bool.not_true, Bool.false_or] at q
  rw [onLive_eq s live] at q
  have qt := List.all_eq_true.mp q t move
  have tw : Rules.winner t = none := Rules.live_board_no_winner t.val tl
  simp only [tw, nA, bne_self_eq_false, Bool.false_or, Bool.or_false, beq_iff_eq] at qt
  have turn : t.val.turn = s.val.turn.other := Rules.move_turn ⟨live, move⟩
  have st : s.val.turn = .second := by
    rw [tf] at turn
    cases h : s.val.turn
    · rw [h] at turn; exact absurd turn (by decide)
    · rfl
  have eb : s.val.black = t.val.black := by
    simp only [RMemory.own, RMemory.other, tf, st] at qt
    exact qt.symm
  have counts := board
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at counts
  have mem : s.val ∈ UpperSearch.boardsOf t.val.black := by
    refine List.mem_flatMap.mpr ⟨s.val.gray, XFoundation.triple_cover _ counts.2, ?_⟩
    rcases s with ⟨⟨bl, gr, tu⟩, _⟩
    simp only at eb st
    subst eb st
    simp
  have scan := List.all_eq_true.mp (List.all_eq_true.mp pred_scan _ deep) _ mem
  have reach : onLive (fun s => (Rules.successors s).any (·.val == t.val)) s.val = true := by
    rw [onLive_eq s live]
    exact List.any_eq_true.mpr ⟨t, move, beq_self_eq_true _⟩
  simp only [st, kind, reach, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at scan
  have rows := List.all_eq_true.mp reverse_rows _ deep
  simp only [Bool.and_eq_true] at rows
  have inOk : s.val ∈ okPreds t.val := by simpa using scan
  have := List.all_eq_true.mp rows.1.2 _ inOk
  simpa using this

end Abalone.StructuralProseRest
