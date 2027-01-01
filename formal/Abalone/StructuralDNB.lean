import Abalone.StructuralClasses
import Abalone.RColorNonloss

/-!
# DN-B: every B win of `W` is a structural B win

`proofs/DN_B_PREDECESSORS.md` closes the B start in three steps. Theorem 11 leaves sixteen
candidates once C0 and a safe entry are gone (`b_candidates`). TB1 decides seven of them:
BX1-BX6 win and BX7 loses. On the other nine (`drawsB`) every move of the side to move leaves
the opponent an immediate exit, a safe entry, or a source of R (`escapes`), so the opponent does
not lose and the side to move is not in `W` (`draw_not_W`). Then `b_of_W`: a B position of `W`
is in `winB`, and `dn_b`, the prose's theorem: a B position with a move into `L` is in `W`.

The nine are also sources of R for the side to move (`draws_held`), so they are not in `L`
either (`draw_not_L`), and `b_of_L`: a B position of `L` is a copy of BX7. DN-B does not state
this side; it is R's theorem applied to the nine.

The non-loss is R's theorem `RColorNonloss.protected_nonloss`, the prose's R-HANDOFF.
Neither the chapter table nor the level table enters; R's own certificates do. The candidates
and the escapes are computed from the rules on every copy.
-/

namespace Abalone.StructuralDNB
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralClasses (c1 winB bx7 shallowStarts lossB sLoss lossLow sLoss_L sWin winLow sWin_W wle_up lle_up
  c0_level c1_level owns_turn owns_other)
open Abalone.StructuralArgument (onLive onLive_at)

/-! ## The nine candidates TB1 leaves undecided -/

/-- The nine of DN-B section 2, black to move: `aex/bcy` and their I, L, H copies. -/
def drawsB : List Board :=
  [board [a,d,e] [b,c,g] .first, board [a,d,e] [b,c,h] .first, board [c,d,f] [a,b,g] .first,
   board [c,d,f] [a,b,h] .first, board [c,d,f] [a,b,j] .first, board [b,e,h] [a,i,j] .first,
   board [b,e,h] [g,i,j] .first, board [c,e,h] [d,i,j] .first, board [c,e,h] [g,i,j] .first]

/-- The sixteen candidates of Theorem 11: BX2-4 and BX6, BX1 and BX5, BX7, and the nine. -/
def candidatesB : List Board := shallowStarts ++ deepWinsB ++ [bx7] ++ drawsB

/-! ## Theorem 11 -/

/-- A B board outside C0 and a safe entry is a copy of a candidate. -/
def candidateCheck (x : Board) : Bool :=
  !(Rules.liveBoard x && kindB x) || c0 x || (orbits candidatesB).contains x || onLive c1 x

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
    c1 s = c1_10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold c1 c1_10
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

private def noCenter10 (m : Nat) : Bool := (m &&& 48) == 0
private def kindB10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && noCenter10 opp

private theorem noCenter_eq10 (s : CellSet) : noCenter s = noCenter10 s.encode := by
  have h := XFoundation.Fast10.and_mask_eq_zero s [e, f]
  have hm : XFoundation.Fast10.cellsMask [e, f] = 48 := by decide
  rw [hm] at h
  unfold noCenter noCenter10
  rw [h]; simp only [List.any_cons, List.any_nil, Bool.or_false]; cases s.has e <;> cases s.has f <;> rfl

private theorem kindB_eq10 (x : Board) :
    kindB x = kindB10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindB kindB10
  rw [rmem_own_eq, rmem_other_eq, XFoundation.Fast10.oneCenter_eq, noCenter_eq10]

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
    have hflip_hl : Rules.liveBoard (Rules.flipBoard s) = true := hlb
    have hsc : RSource.safeCenter (Rules.flipBoard s) =
        XFoundation.Fast10.safeCenter10 s.gray.encode s.black.encode := by
      rw [safeCenter_eq10 _ hflip_hl]
      rcases s with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
    have hac : RSource.answerCount s = XFoundation.Fast10.answerCount10 s.black.encode s.gray.encode := by
      unfold RSource.answerCount RSource.answers RSource.targets
      simp only [hlb, ↓reduceDIte]
      have := XFoundation.Fast10.answerCount10_eq ⟨s, by simp [Rules.validBoard, hlb]⟩ hlb ht
        RSource.safeCenter (fun t hlt => safeCenter_eq10 t hlt)
      exact this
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

private def candMasks10 : List (Nat × Nat × Player) :=
  (orbits candidatesB).map fun b => (b.black.encode, b.gray.encode, b.turn)

private def candCheck10 (cands : List (Nat × Nat × Player)) (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(XFoundation.Fast10.live10 bm gm && kindB10 own opp) ||
    c0_10 own opp || cands.contains (bm, gm, tu) || c1_10 own opp

private theorem candCheck_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    candidateCheck ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = candCheck10 candMasks10 bm gm tu := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
  have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
    cases tu <;> simp [Rules.own, x, henc_b, henc_g]
  have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
    cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
  have hmem : (orbits candidatesB).contains x = candMasks10.contains (bm, gm, tu) := by
    apply Bool.eq_iff_iff.mpr
    simp only [candMasks10, List.contains_iff_mem, List.mem_map]
    constructor
    · intro h; exact ⟨x, h, by simp [x, henc_b, henc_g]⟩
    · rintro ⟨b, hb', hmk⟩
      simp only [Prod.mk.injEq] at hmk
      obtain ⟨h1, h2, h3⟩ := hmk
      have e1 : b.black = x.black := CellSet.encode_injective (h1.trans henc_b.symm)
      have e2 : b.gray = x.gray := CellSet.encode_injective (h2.trans henc_g.symm)
      have e3 : b.turn = x.turn := h3
      rcases b with ⟨_, _, _⟩; dsimp [x] at e1 e2 e3 ⊢; subst e1 e2 e3; exact hb'
  unfold candidateCheck candCheck10
  rw [XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, kindB_eq10, c0_eq10, hmem, hown, hopp]
  unfold onLive
  by_cases hl : Rules.liveBoard x = true
  · rw [dite_eq_left hl]
    congr 1
    rw [c1_eq10 (StrongSolution.posOf x hl) hl]
    change c1_10 (Rules.own x).encode (Rules.opponent x).encode = _
    rw [hown, hopp]
  · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
      rw [XFoundation.Fast10.liveBoard_eq, henc_b, henc_g] at hl; simpa using hl
    rw [dite_eq_right hl]; simp [hl10]

private def candMaskBlk (k : Nat) : List Nat := (XFoundation.Fast10.tripleMasks.drop (5 * k)).take 5

private theorem candMask_blocks_eq :
    XFoundation.Fast10.tripleMasks =
      candMaskBlk 0 ++ candMaskBlk 1 ++ candMaskBlk 2 ++ candMaskBlk 3 ++ candMaskBlk 4 ++ candMaskBlk 5 ++
      candMaskBlk 6 ++ candMaskBlk 7 ++ candMaskBlk 8 ++ candMaskBlk 9 ++ candMaskBlk 10 ++ candMaskBlk 11 ++
      candMaskBlk 12 ++ candMaskBlk 13 ++ candMaskBlk 14 ++ candMaskBlk 15 ++ candMaskBlk 16 ++ candMaskBlk 17 ++
      candMaskBlk 18 ++ candMaskBlk 19 ++ candMaskBlk 20 ++ candMaskBlk 21 ++ candMaskBlk 22 ++ candMaskBlk 23 := by
  decide +kernel

private def candRow10 (bm : Nat) : Bool :=
  let cands := candMasks10
  XFoundation.Fast10.tripleMasks.all fun gm =>
    candCheck10 cands bm gm .first && candCheck10 cands bm gm .second

private def candBlkCheck10 (k : Nat) : Bool :=
  (candMaskBlk k).all candRow10

private theorem cand10_part_0 : candBlkCheck10 0 = true := by decide +kernel
private theorem cand10_part_1 : candBlkCheck10 1 = true := by decide +kernel
private theorem cand10_part_2 : candBlkCheck10 2 = true := by decide +kernel
private theorem cand10_part_3 : candBlkCheck10 3 = true := by decide +kernel
private theorem cand10_part_4 : candBlkCheck10 4 = true := by decide +kernel
private theorem cand10_part_5 : candBlkCheck10 5 = true := by decide +kernel
private theorem cand10_part_6 : candBlkCheck10 6 = true := by decide +kernel
private theorem cand10_part_7 : candBlkCheck10 7 = true := by decide +kernel
private theorem cand10_part_8 : candBlkCheck10 8 = true := by decide +kernel
private theorem cand10_part_9 : candBlkCheck10 9 = true := by decide +kernel
private theorem cand10_part_10 : candBlkCheck10 10 = true := by decide +kernel
private theorem cand10_part_11 : candBlkCheck10 11 = true := by decide +kernel
private theorem cand10_part_12 : candBlkCheck10 12 = true := by decide +kernel
private theorem cand10_part_13 : candBlkCheck10 13 = true := by decide +kernel
private theorem cand10_part_14 : candBlkCheck10 14 = true := by decide +kernel
private theorem cand10_part_15 : candBlkCheck10 15 = true := by decide +kernel
private theorem cand10_part_16 : candBlkCheck10 16 = true := by decide +kernel
private theorem cand10_part_17 : candBlkCheck10 17 = true := by decide +kernel
private theorem cand10_part_18 : candBlkCheck10 18 = true := by decide +kernel
private theorem cand10_part_19 : candBlkCheck10 19 = true := by decide +kernel
private theorem cand10_part_20 : candBlkCheck10 20 = true := by decide +kernel
private theorem cand10_part_21 : candBlkCheck10 21 = true := by decide +kernel
private theorem cand10_part_22 : candBlkCheck10 22 = true := by decide +kernel
private theorem cand10_part_23 : candBlkCheck10 23 = true := by decide +kernel

theorem candidate_scan : XFoundation.triples.all (fun bl => XFoundation.triples.all fun gr =>
    candidateCheck ⟨bl, gr, .first⟩ && candidateCheck ⟨bl, gr, .second⟩) = true := by
  have hall : XFoundation.Fast10.tripleMasks.all candRow10 = true := by
    rw [candMask_blocks_eq]
    have h : ∀ k, (candMaskBlk k).all candRow10 = candBlkCheck10 k := fun _ => rfl
    simp only [List.all_append, h,
      cand10_part_0, cand10_part_1, cand10_part_2, cand10_part_3, cand10_part_4, cand10_part_5,
      cand10_part_6, cand10_part_7, cand10_part_8, cand10_part_9, cand10_part_10, cand10_part_11,
      cand10_part_12, cand10_part_13, cand10_part_14, cand10_part_15, cand10_part_16, cand10_part_17,
      cand10_part_18, cand10_part_19, cand10_part_20, cand10_part_21, cand10_part_22, cand10_part_23,
      Bool.and_self]
  refine List.all_eq_true.mpr fun bl hbl => List.all_eq_true.mpr fun gr hgr => ?_
  rw [XFoundation.Fast10.triples_eq_decode] at hbl hgr
  obtain ⟨bm, hbm, rfl⟩ := List.mem_map.mp hbl
  obtain ⟨gm, hgm, rfl⟩ := List.mem_map.mp hgr
  rw [candCheck_eq10 bm gm .first (XFoundation.Fast10.tripleMasks_lt hbm) (XFoundation.Fast10.tripleMasks_lt hgm),
      candCheck_eq10 bm gm .second (XFoundation.Fast10.tripleMasks_lt hbm) (XFoundation.Fast10.tripleMasks_lt hgm)]
  exact List.all_eq_true.mp (List.all_eq_true.mp hall bm hbm) gm hgm

/-- Theorem 11: outside C0 and C1, a B position is one of the sixteen. -/
theorem b_candidates (s : Rules.Position) (live : Rules.winner s = none) (kind : kindB s.val = true)
    (zero : c0 s.val = false) (one : c1 s = false) : s.val ∈ orbits candidatesB := by
  have board := Rules.live_of_no_winner s live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have black := XFoundation.triple_cover s.val.black board.1.2
  have gray := XFoundation.triple_cover s.val.gray board.2
  have row := List.all_eq_true.mp (List.all_eq_true.mp candidate_scan _ black) _ gray
  have check : candidateCheck s.val = true := by
    rcases s with ⟨⟨bl, gr, tn⟩, _⟩
    cases tn <;> simp_all
  simp only [candidateCheck, Rules.live_of_no_winner s live, kind, zero, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true] at check
  rcases check with copy | entry
  · exact List.contains_iff_mem.mp copy
  · rw [onLive_at s live entry] at one
    cases one

/-! ## The opponent does not lose on the nine -/

/-- After the move: the opponent has C0, a safe entry, or a source of R. -/
def guards (t : Rules.Position) : Bool :=
  c0 t.val || c1 t || RSource.protectedSource t.val.turn t.val

private def guards10 (own opp : Nat) : Bool :=
  c0_10 own opp || c1_10 own opp || rSourceAdmitted10 own opp

private theorem guards_eq10 (t : Rules.Position) (hl : Rules.liveBoard t.val = true) :
    guards t = guards10 (Rules.own t.val).encode (Rules.opponent t.val).encode := by
  unfold guards guards10
  rw [c0_eq10, c1_eq10 t hl, protectedSource_eq10]

/-- DN-B sections 2 and 3: a copy of the nine has no C0, and every move leaves a guard. -/
theorem escapes : (orbits drawsB).all (onLive fun s => !c0 s.val && (Rules.successors s).all guards) = true := by
  have heq : ∀ (x : Board),
      onLive (fun s => !c0 s.val && (Rules.successors s).all guards) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !c0_10 (Rules.own x).encode (Rules.opponent x).encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).all fun p =>
          p.2.2 && guards10 p.2.1 p.1) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, c0_eq10]
      dsimp only [StrongSolution.posOf]
      cases hc0 : c0_10 (Rules.own x).encode (Rules.opponent x).encode with
      | true => simp
      | false =>
        have hno_imm : XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode = false := by
          unfold c0_10 at hc0; simp only [Bool.or_eq_false_iff] at hc0; exact hc0.1
        simp only [Bool.not_false, Bool.true_and]
        apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x h) h
        intro t p hp heq1
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
          (live10_own_opp_local x h) x.turn hp
        dsimp only [StrongSolution.posOf] at heq1
        rw [heq1] at hb
        cases hp22 : p.2.2 with
        | false =>
          exfalso
          have hmem : t ∈ Rules.successors (StrongSolution.posOf x h) :=
            (XFoundation.Fast10.fastSucc_iff (StrongSolution.posOf x h) h t).mpr ⟨p, hp, heq1⟩
          have hwin : Rules.winner t = some x.turn := by
            change Rules.boardWinner t.val = _; rw [hb.2.2.1, hp22]; rfl
          have hany : (Rules.successors (StrongSolution.posOf x h)).any (fun u => Rules.winner u == some x.turn) = true :=
            List.any_eq_true.mpr ⟨t, hmem, by simp [hwin]⟩
          have himm := (XFoundation.Fast10.fastWinsInOne_iff (StrongSolution.posOf x h) h).mp hany
          dsimp only [StrongSolution.posOf] at himm
          rw [hno_imm] at himm; cases himm
        | true =>
          have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
          obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
          simp only [Bool.true_and, guards_eq10 t htl, hto, htw]
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (fun s => !c0 s.val && (Rules.successors s).all guards) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !c0_10 (Rules.own x).encode (Rules.opponent x).encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).all fun p =>
          p.2.2 && guards10 p.2.1 p.1 := funext heq
  rw [hfun]; decide +kernel

/-! ## Unfolding the levels -/

theorem wle_live : ∀ {k : Nat} {s : Rules.Position}, wle k s = true → Rules.winner s = none
  | 0, _, hit => by
    simp only [wle, Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.1
  | k + 1, _, hit => by
    simp only [wle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hit
    rcases hit with low | ⟨live, _⟩
    · exact wle_live low
    · exact live

theorem lle_live : ∀ {k : Nat} {s : Rules.Position}, lle k s = true → Rules.winner s = none
  | 0, _, hit => by
    simp only [lle, Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.1.1
  | k + 1, _, hit => by
    simp only [lle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hit
    rcases hit with low | ⟨live, _⟩
    · exact lle_live low
    · exact live

theorem wle_cases {s : Rules.Position} : ∀ k, k ≤ 7 → wle k s = true →
    wle 0 s = true ∨ ∃ t ∈ Rules.successors s, L t = true
  | 0, _, hit => Or.inl hit
  | k + 1, le, hit => by
    simp only [wle, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hit
    rcases hit with low | ⟨_, t, mem, lost⟩
    · exact wle_cases k (by omega) low
    · exact Or.inr ⟨t, mem, lle_up lost (by omega)⟩

theorem lle_cases {s : Rules.Position} : ∀ k, k ≤ 6 → lle k s = true →
    lle 0 s = true ∨ ∀ t ∈ Rules.successors s, W t = true
  | 0, _, hit => Or.inl hit
  | k + 1, le, hit => by
    simp only [lle, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hit
    rcases hit with low | ⟨_, every⟩
    · exact lle_cases k (by omega) low
    · exact Or.inr fun t mem => wle_up (every t mem) (by omega)

/-! ## Not in `W` -/

/-- A guard keeps the opponent out of `L`: C0 and C1 are wins, and R does not lose. -/
theorem guard_not_L {t : Rules.Position} (g : guards t = true) : L t = false := by
  cases l : L t with
  | false => rfl
  | true =>
    exfalso
    have live : Rules.winner t = none := lle_live l
    simp only [guards, Bool.or_eq_true] at g
    rcases g with (zero | one) | source
    · have := W_L_disjoint t (wle_up (c0_level live zero) (by omega))
      rw [l] at this; cases this
    · have := W_L_disjoint t (wle_up (c1_level live one) (by omega))
      rw [l] at this; cases this
    · exact L_not_nonloss t l (RColorNonloss.protected_nonloss t.val.turn t source)

/-- Without C0, a side whose every move leaves a guard is not in `W`. -/
theorem not_W {s : Rules.Position} (zero : c0 s.val = false)
    (every : ∀ t ∈ Rules.successors s, guards t = true) : W s = false := by
  cases w : W s with
  | false => rfl
  | true =>
    exfalso
    rcases wle_cases 5 (by omega) w with low | ⟨t, mem, lost⟩
    · simp only [wle, owns_turn, Bool.and_eq_true] at low
      exact absurd (show c0 s.val = true from low.2) (by simp [zero])
    · rw [guard_not_L (every t mem)] at lost
      cases lost

/-- DN-B section 4 for the nine: the side to move is not in `W`. -/
theorem draw_not_W (s : Rules.Position) (live : Rules.winner s = none) (draw : s.val ∈ orbits drawsB) :
    W s = false := by
  have row := onLive_at s live (List.all_eq_true.mp escapes s.val draw)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at row
  exact not_W row.1 (List.all_eq_true.mp row.2)

/-- The nine are sources of R for the side to move. -/
theorem draws_held : (orbits drawsB).all (onLive fun s => RSource.protectedSource s.val.turn s.val) = true := by
  have heq : ∀ (x : Board),
      onLive (fun s => RSource.protectedSource s.val.turn s.val) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        rSourceAdmitted10 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, protectedSource_eq10]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (fun s => RSource.protectedSource s.val.turn s.val) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        rSourceAdmitted10 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

theorem draw_not_L (s : Rules.Position) (live : Rules.winner s = none) (draw : s.val ∈ orbits drawsB) :
    L s = false := by
  cases l : L s with
  | false => rfl
  | true =>
    exfalso
    exact L_not_nonloss s l (RColorNonloss.protected_nonloss s.val.turn s
      (onLive_at s live (List.all_eq_true.mp draws_held s.val draw)))

/-! ## DN-B -/

/-- Every B position of `W` is a structural B win. -/
theorem b_of_W (s : Rules.Position) (w : W s = true) (kind : kindB s.val = true) : winB s = true := by
  have live := wle_live w
  simp only [winB, kind, Bool.true_and, Bool.or_eq_true]
  by_cases zero : c0 s.val = true
  · exact Or.inl (Or.inl (Or.inl zero))
  by_cases one : c1 s = true
  · exact Or.inl (Or.inl (Or.inr one))
  have cand := b_candidates s live kind (by simpa using zero) (by simpa using one)
  simp only [orbits, candidatesB, List.flatMap_append, List.mem_append] at cand
  rcases cand with ((shallow | deep) | lost) | draw
  · exact Or.inl (Or.inr (List.contains_iff_mem.mpr shallow))
  · exact Or.inr (List.contains_iff_mem.mpr deep)
  · exfalso
    have copy : s.val ∈ orbit bx7 := by simpa using lost
    have loss : sLoss s = true := by simp [sLoss, lossLow, live, lossB, kind, copy]
    have := sLoss_L loss
    rw [W_L_disjoint s w] at this
    cases this
  · rw [draw_not_W s live draw] at w
    cases w

/-- Every B position of `L` is a copy of BX7. -/
theorem b_of_L (s : Rules.Position) (l : L s = true) (kind : kindB s.val = true) : lossB s = true := by
  have live := lle_live l
  have won : W s = true → False := fun w => by
    rw [W_L_disjoint s w] at l
    cases l
  have fromB : winB s = true → False := fun wb => won (sWin_W (by simp [sWin, winLow, live, wb]))
  simp only [lossB, kind, Bool.true_and]
  by_cases zero : c0 s.val = true
  · exact (won (wle_up (c0_level live zero) (by omega))).elim
  by_cases one : c1 s = true
  · exact (won (wle_up (c1_level live one) (by omega))).elim
  have cand := b_candidates s live kind (by simpa using zero) (by simpa using one)
  simp only [orbits, candidatesB, List.flatMap_append, List.mem_append] at cand
  rcases cand with ((shallow | deep) | lost) | draw
  · have wb : winB s = true := by
      simp only [winB, kind, Bool.true_and, Bool.or_eq_true]
      exact Or.inl (Or.inr (List.contains_iff_mem.mpr shallow))
    exact (fromB wb).elim
  · have wb : winB s = true := by
      simp only [winB, kind, Bool.true_and, Bool.or_eq_true]
      exact Or.inr (List.contains_iff_mem.mpr deep)
    exact (fromB wb).elim
  · exact List.contains_iff_mem.mpr (by simpa using lost)
  · rw [draw_not_L s live draw] at l
    cases l

/-- Theorem DN-B: a B position with a move into `L` is in `W`. -/
theorem dn_b (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindB s.val = true)
    (mem : t ∈ Rules.successors s) (lost : L t = true) : W s = true := by
  have fromB : winB s = true → W s = true := fun wb => sWin_W (by simp [sWin, winLow, live, wb])
  by_cases zero : c0 s.val = true
  · exact wle_up (c0_level live zero) (by omega)
  by_cases one : c1 s = true
  · exact wle_up (c1_level live one) (by omega)
  have cand := b_candidates s live kind (by simpa using zero) (by simpa using one)
  simp only [orbits, candidatesB, List.flatMap_append, List.mem_append] at cand
  rcases cand with ((shallow | deep) | bx) | draw
  · apply fromB
    simp only [winB, kind, Bool.true_and, Bool.or_eq_true]
    exact Or.inl (Or.inr (List.contains_iff_mem.mpr shallow))
  · apply fromB
    simp only [winB, kind, Bool.true_and, Bool.or_eq_true]
    exact Or.inr (List.contains_iff_mem.mpr deep)
  · exfalso
    have copy : s.val ∈ orbit bx7 := by simpa using bx
    have loss : L s = true := sLoss_L (by simp [sLoss, lossLow, live, lossB, kind, copy])
    rcases lle_cases 6 (by omega) loss with low | every
    · have other : RMemory.bothCenters (RMemory.other s.val) = false := by
        simp only [kindB, noCenter, Bool.and_eq_true, Bool.not_eq_true'] at kind
        simp [RMemory.bothCenters, kind.2.1]
      simp [lle, owns_other, other] at low
    · rw [W_L_disjoint t (every t mem)] at lost
      cases lost
  · have row := onLive_at s live (List.all_eq_true.mp escapes s.val draw)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at row
    rw [guard_not_L (List.all_eq_true.mp row.2 t mem)] at lost
    cases lost

end Abalone.StructuralDNB
