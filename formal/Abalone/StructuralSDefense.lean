import Abalone.StructuralProseRest

/-!
# S-CURRENT sections 4, 5 and 6: the side to move does not lose on S (2026-11-19)

`StructuralSCurrent.s_not_L` says that an S position which is neither a concession nor a copy of a
deep loss is not in `L`. The chapter says more: the side to move has a non-losing strategy there
(section 5), and that is what keeps the residual set (sections 1 and 6). This module proves the
statements of sections 4 and 5 and the chapter's route of section 6.

* Section 5 on every S board with Black to move (`cases_all`, `prose_cases`): R's threat category
  I is a concession; outside W0, no remaining answer (n = 0) is a concession; in categories II and
  V with n ≥ 1 the board is R's source unless it is an exception X, and the exceptions on S are
  deep losses (`two_five_R`, `x_on_s`); in categories III and IV with n ≥ 2 it is R's source
  (`three_four_R`), with n = 1 one of the images of the seven single exits. This case split is a
  separate check: the non-loss below finds one of its reasons on each board instead.
* Section 4's two refuges: after SS4's a→d and SS6's f→j Gray stands on a base of R's foundation
  (PK4's robust shape, AK's anchor; `refuge_rows` for the two rows). Every image of the two rows has
  a move to such a base (`refuge_images`); by `RFoundation.nonloss` this is one of the reasons in
  `black_nonloss`.
* The conclusion of section 5: on an S position that is neither a concession nor a copy of a deep
  loss, the side to move does not lose (`black_nonloss`, `current_nonloss`). The non-loss is R's
  (`RColorNonloss.protected_nonloss`) or its foundation's (`RFoundation.nonloss`); an immediate
  ejection and a move into a concession are wins of the side to move (`StructuralWin.sound`).
* Section 6 with the search's W and L (`zero_bits`, `keep_prose`, `draw_prose`): a residual
  position is not of kind A; on B and S the side to move does not lose (R, section 5), so S0
  (`DrawClosure.s0_has_z_successor`, already in the library) gives a move that stays; on N and E
  the move comes from the definitions and DN (`UpperSearch.keep`). With the search's W and L,
  `UpperSearch.keep` alone would give every residual position such a move; the B and S branches
  show the chapter's route, not a new conclusion. The chapter's own residual set (structural W/L)
  is not reached here.

Neither the chapter table, the level table nor `strong_solution` enters. The search enters only as
the W and L of section 6.
-/

set_option linter.constructorNameAsVariable false

namespace Abalone.StructuralSDefense
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter
open Abalone.StructuralArgument (onLive onLive_at)
open Abalone.StructuralProse (everyBoard partB everyBoard_of_parts)
open Abalone.StructuralProseRest (ssImgs ssRows after onLive_eq everyBoard_at Exit)

/-! ## One move into a position where the mover does not lose -/

theorem nonloss_of_move {State : Type} {G : Game State} {p : Player} {s t : State}
    (live : G.winner s = none) (turn : G.turn s = p) (legal : G.Move s t) (safe : Nonloss G p t) :
    Nonloss G p s :=
  nl_nonloss (H := fun x => x = s) (B := fun x => x = t)
    { live := fun x hx => by subst hx; exact live
      own := fun x hx _ => by subst hx; exact ⟨t, legal, Or.inr rfl⟩
      opponent := fun x _ hx hturn _ => by subst hx; exact absurd turn hturn }
    (fun b => by obtain ⟨_, rfl⟩ := b; exact safe) rfl

/-! ## Section 5 on every S board -/

/-- A copy of one of the three deep losses (H_L). -/
def deep (x : Board) : Bool := (orbits deepLosses).contains x

/-- The images of the seven single exits with Black to move. -/
def ssB : List Board := ssImgs.filter (·.turn == .first)

/-- A move to a board, Gray to move, of R's foundation (SS4's and SS6's refuges). -/
def refuge (x : Board) : Bool :=
  (RSource.targets x).any fun t => t.turn == .second && RFoundation.admitted t

/-- Section 5's case split for Black to move, read with R's threat categories and the remaining
answers `A(s)` of `RSource`. -/
def proseCases (x : Board) : Bool :=
  let c := RSource.category x
  let n := RSource.answerCount x
  c != .L0 && c != .invalid &&
  (c != .W0 || RMemory.immediate x) &&
  (c != .I || onLive concession x) &&
  (c == .W0 || n != 0 || onLive concession x) &&
  (!((c == .II || c == .V) && RSource.isException x) || deep x) &&
  (!((c == .III || c == .IV) && n == 1) || ssB.contains x)

/-- Why Black, to move, does not lose (or the board is a concession or a deep loss). -/
def cover (x : Board) : Bool :=
  RMemory.immediate x || onLive concession x || deep x || RSource.protectedSource .first x ||
    refuge x || onLive StructuralClasses.qEntry x

/-- On an S board with Black to move, section 5; with Gray to move, the colour swap is an S board
with Black to move and keeps the concessions and the deep losses. -/
def sCheck (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) ||
  (if x.turn == .first then proseCases x && cover x
   else kindS x.swapColors && x.swapColors.turn == .first &&
     onLive concession x == onLive concession x.swapColors && deep x == deep x.swapColors)

private def subBlk (k j : Nat) : List CellSet := ((Abalone.StructuralProse.blk k).drop (3 * j)).take 3

private theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ v ∈ l, f v = g v) : l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
  exact ⟨fun hf v hv => (h v hv) ▸ hf v hv, fun hg v hv => (h v hv).symm ▸ hg v hv⟩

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

private theorem eq_ofList_eq10 (s : CellSet) (cs : List Cell10) :
    (s == CellSet.ofList cs) = (s.encode == XFoundation.Fast10.cellsMask cs) := by
  have hm := XFoundation.Fast10.encode_ofList cs
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h, hm], fun h => CellSet.encode_injective (h.trans hm.symm)⟩

private theorem hasAll_eq10 (s : CellSet) (cs : List Cell10) :
    RMemory.hasAll s cs = (s.encode &&& XFoundation.Fast10.cellsMask cs == XFoundation.Fast10.cellsMask cs) :=
  (XFoundation.Fast10.and_mask_eq_mask s cs).symm

private theorem hasAny_eq10 (s : CellSet) (cs : List Cell10) :
    RMemory.hasAny s cs = (s.encode &&& XFoundation.Fast10.cellsMask cs != 0) :=
  (XFoundation.Fast10.and_mask_ne_zero s cs).symm

private def kindS10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && XFoundation.Fast10.oneCenter10 opp

private theorem kindS_eq10 (x : Board) :
    kindS x = kindS10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindS kindS10
  rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, Rules.opponent, Bool.and_comm]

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

private def concession10 (own opp : Nat) : Bool :=
  !c0_10 own opp && (XFoundation.Fast10.succs10 own opp).all fun p =>
    p.2.2 && conceded10 p.2.1 p.1

private theorem concession_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    concession s = concession10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold concession concession10
  rw [c0_eq10]
  congr 1
  apply XFoundation.Fast10.all_successors_eq s hl
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn hp
  rw [heq] at hb
  obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  change (Rules.boardWinner t.val == none && _) = _
  rw [hb.2.2.1]
  cases hp22 : p.2.2 with
  | false => simp
  | true =>
    have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, conceded_eq10 t htl, hto, htw]

private def qEntry10 (own opp : Nat) : Bool :=
  (XFoundation.Fast10.succs10 own opp).any fun p => p.2.2 && concession10 p.2.1 p.1

private theorem qEntry_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    StructuralClasses.qEntry s = qEntry10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold StructuralClasses.qEntry qEntry10
  apply XFoundation.Fast10.any_successors_eq s hl
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn hp
  rw [heq] at hb
  change (Rules.boardWinner t.val == none && _) = _
  rw [hb.2.2.1]
  cases hp22 : p.2.2 with
  | false => simp
  | true =>
    have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, concession_eq10 t htl, hto, htw]

private def outerThreats10 (att def_ : Nat) : List Cell10 :=
  (RMemory.outerAttacks.filter fun (pair, victim) =>
    (att &&& XFoundation.Fast10.cellsMask pair == XFoundation.Fast10.cellsMask pair) &&
      (def_ &&& (1 <<< victim.index) != 0)).map Prod.snd

private theorem outerThreats_eq10 (att def_ : CellSet) :
    RMemory.outerThreats att def_ = outerThreats10 att.encode def_.encode := by
  unfold RMemory.outerThreats outerThreats10
  congr 1; apply List.filter_congr; rintro ⟨pair, v⟩ _; dsimp only
  rw [hasAll_eq10, XFoundation.Fast10.hasCell10_eq]; rfl

private def hasCompletion10 (own opp : Nat) : Bool :=
  if XFoundation.Fast10.bothCenters10 own then false else
  let p := if own &&& 32 != 0 then XFoundation.Fast10.transform10 .L own else own
  let w := if own &&& 32 != 0 then XFoundation.Fast10.transform10 .L opp else opp
  let thr := outerThreats10 w p
  if p &&& 48 == 0 then
    (w &&& 48 == 0) && RMemory.outerAttacks.any fun (pair, _) =>
      (p &&& XFoundation.Fast10.cellsMask pair == XFoundation.Fast10.cellsMask pair) &&
        thr.all fun v => pair.contains v
  else if w &&& 32 == 0 then
    [b,c,d,g,i,j].any fun rf => (p &&& (1 <<< rf.index) != 0) && thr.all fun v => v == rf
  else if (p &&& 8 != 0) && ((p ||| w) &&& 64 == 0) then
    let b' := (p &&& (1023 ^^^ 8)) ||| 32
    let w' := (w &&& (1023 ^^^ 32)) ||| 64
    (outerThreats10 w' b').isEmpty
  else false

private theorem cell_of_lt {k : Nat} (hk : k < 10) : ∃ x : Cell10, x.index = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a, rfl⟩
  · exact ⟨b, rfl⟩
  · exact ⟨c, rfl⟩
  · exact ⟨d, rfl⟩
  · exact ⟨e, rfl⟩
  · exact ⟨f, rfl⟩
  · exact ⟨g, rfl⟩
  · exact ⟨h, rfl⟩
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

private theorem testBit_ge10 {n k : Nat} (hn : n < 1024) (hk : 10 ≤ k) : n.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

private theorem filter_ofList_encode (s : CellSet) (rm add : Cell10) :
    (CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => s.has v && v != rm) ++ [add])).encode =
      (s.encode &&& (1023 ^^^ (1 <<< rm.index))) ||| (1 <<< add.index) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · obtain ⟨cl, rfl⟩ := cell_of_lt hk
    rw [XFoundation.Fast10.testBit_encode]
    unfold CellSet.ofList
    rw [CellSet.has_ofFunction]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, XFoundation.Fast10.testBit_encode]
    have h1023 : (1023 : Nat).testBit cl.index = true := by cases cl <;> decide
    have hall : cl ∈ [a,b,c,d,e,f,g,h,i,j] := by cases cl <;> decide
    have hbit : ∀ x : Cell10, (1 <<< x.index).testBit cl.index = decide (cl = x) := by
      intro x; cases cl <;> cases x <;> decide
    rw [h1023, hbit rm, hbit add]
    rw [show (([a,b,c,d,e,f,g,h,i,j].filter fun v => s.has v && v != rm) ++ [add]).contains cl =
        decide (cl ∈ ([a,b,c,d,e,f,g,h,i,j].filter fun v => s.has v && v != rm) ++ [add]) from by
      apply Bool.eq_iff_iff.mpr; simp]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton]
    by_cases hcr : cl = rm <;> by_cases hca : cl = add <;> cases hs : s.has cl <;> simp [hall, hcr, hca]
  · have hge : 10 ≤ k := by omega
    have h1 := testBit_ge10 (CellSet.encode_lt (CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => s.has v && v != rm) ++ [add]))) hge
    have h2 := testBit_ge10 (CellSet.encode_lt s) hge
    have h3 : (1 <<< add.index).testBit k = false :=
      testBit_ge10 (by cases add <;> decide) hge
    simp [h1, h2, h3]

private theorem hasCompletion_eq10 (s : Board) :
    RMemory.hasCompletion s = hasCompletion10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold RMemory.hasCompletion hasCompletion10
  rw [rmem_own_eq, XFoundation.Fast10.bothCenters_eq]
  cases XFoundation.Fast10.bothCenters10 (Rules.own s).encode with
  | true => rfl
  | false =>
    have hf : (Rules.own s).has f = ((Rules.own s).encode &&& 32 != 0) :=
      XFoundation.Fast10.hasCell10_eq _ f
    have hp_enc : (RMemory.own (if (Rules.own s).has f then transform .L s else s)).encode =
        (if (Rules.own s).encode &&& 32 != 0 then XFoundation.Fast10.transform10 .L (Rules.own s).encode else (Rules.own s).encode) := by
      rw [rmem_own_eq, hf]; split
      · rcases s with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, transform, XFoundation.Fast10.transform_encode]
      · rfl
    have hw_enc : (RMemory.other (if (Rules.own s).has f then transform .L s else s)).encode =
        (if (Rules.own s).encode &&& 32 != 0 then XFoundation.Fast10.transform10 .L (Rules.opponent s).encode else (Rules.opponent s).encode) := by
      rw [rmem_other_eq, hf]; split
      · rcases s with ⟨_, _, tu⟩; cases tu <;> simp [Rules.opponent, transform, XFoundation.Fast10.transform_encode]
      · rfl
    dsimp only
    have h48 : XFoundation.Fast10.cellsMask [e, f] = 48 := by decide
    have hne : ∀ (cs : CellSet), (!RMemory.hasAny cs [e, f]) = (cs.encode &&& 48 == 0) := by
      intro cs; rw [hasAny_eq10, h48]; cases (cs.encode &&& 48) <;> rfl
    have hnf : ∀ (cs : CellSet), (!cs.has f) = (cs.encode &&& 32 == 0) := by
      intro cs; rw [XFoundation.Fast10.hasCell10_eq]
      change (!(cs.encode &&& 32 != 0)) = (cs.encode &&& 32 == 0)
      cases (cs.encode &&& 32) <;> rfl
    have hng : ∀ (cs1 cs2 : CellSet), (!(cs1.has g || cs2.has g)) = ((cs1.encode ||| cs2.encode) &&& 64 == 0) := by
      intro cs1 cs2; rw [XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10_eq]
      have hbit : ∀ n : Nat, (n &&& 64 != 0) = n.testBit 6 := fun n => by
        have heq : n &&& 64 = if n.testBit 6 then 64 else 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k = 6
          · subst hk; cases n.testBit 6 <;> simp
          · have h64 : (64 : Nat).testBit k = false := match k with
              | 0 => by decide | 1 => by decide | 2 => by decide | 3 => by decide
              | 4 => by decide | 5 => by decide
              | 6 => absurd rfl hk
              | k' + 7 => Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le (by decide : 64 < 128) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 7 k')))
            cases n.testBit 6 <;> simp [h64]
        rw [heq]; cases n.testBit 6 <;> rfl
      have h1 : (cs1.encode &&& (1 <<< g.index) != 0) = cs1.encode.testBit 6 := hbit cs1.encode
      have h2 : (cs2.encode &&& (1 <<< g.index) != 0) = cs2.encode.testBit 6 := hbit cs2.encode
      have h3 : ((cs1.encode ||| cs2.encode) &&& 64 == 0) = !((cs1.encode ||| cs2.encode).testBit 6) := by
        rw [← hbit (cs1.encode ||| cs2.encode)]
        cases (cs1.encode ||| cs2.encode) &&& 64 <;> rfl
      rw [show (XFoundation.Fast10.hasCell10 cs1.encode g) = (cs1.encode &&& (1 <<< g.index) != 0) from rfl,
          show (XFoundation.Fast10.hasCell10 cs2.encode g) = (cs2.encode &&& (1 <<< g.index) != 0) from rfl,
          h1, h2, h3, Nat.testBit_or]
    rw [outerThreats_eq10, hne, hne, hnf, hng, outerThreats_eq10, filter_ofList_encode, filter_ofList_encode]
    simp only [hasAll_eq10, XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10,
      show (1 <<< d.index) = 8 from rfl, show (1 <<< f.index) = 32 from rfl, show (1 <<< g.index) = 64 from rfl]
    rw [hf] at hp_enc hw_enc
    rw [hp_enc, hw_enc]

private def cornerTarget10 (bm gm : Nat) : Bool :=
  Frame4.all.any fun fr =>
    let b := XFoundation.Fast10.transform10 fr bm
    let g := XFoundation.Fast10.transform10 fr gm
    (b == 41) && ((g &&& 576 == 576) || ((g &&& 4 != 0) && (g &&& 16 == 0) && (g &&& 384 != 384)))

private def braceFrame10 (bm gm : Nat) : Option (Nat × Nat) :=
  Frame4.all.findSome? fun fr =>
    let b := XFoundation.Fast10.transform10 fr bm
    let g := XFoundation.Fast10.transform10 fr gm
    if b == 25 || b == 28 || b == 41 then some (b, g) else none

private def supportedTarget10 (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.robust10 bm then true else
  match braceFrame10 bm gm with
  | none => false
  | some (bm', gm') =>
    if bm' == 25 then !(gm' == 98 || gm' == 290 || gm' == 578 || gm' == 548)
    else if bm' == 28 then !(gm' == 97 || gm' == 546 || gm' == 322 || gm' == 578 || gm' == 770 || gm' == 608)
    else cornerTarget10 bm' gm'

private theorem supportedTarget_eq10 (s : Board) :
    RMemory.supportedTarget s = supportedTarget10 s.black.encode s.gray.encode := by
  have hm : (XFoundation.Fast10.cellsMask [a,d,e] = 25 ∧ XFoundation.Fast10.cellsMask [c,d,e] = 28 ∧
      XFoundation.Fast10.cellsMask [a,d,f] = 41 ∧ XFoundation.Fast10.cellsMask [g,j] = 576 ∧
      XFoundation.Fast10.cellsMask [h,i] = 384 ∧ XFoundation.Fast10.cellsMask [b,f,g] = 98 ∧
      XFoundation.Fast10.cellsMask [b,f,i] = 290 ∧ XFoundation.Fast10.cellsMask [b,g,j] = 578 ∧
      XFoundation.Fast10.cellsMask [c,f,j] = 548 ∧ XFoundation.Fast10.cellsMask [a,f,g] = 97 ∧
      XFoundation.Fast10.cellsMask [b,f,j] = 546 ∧ XFoundation.Fast10.cellsMask [b,g,i] = 322 ∧
      XFoundation.Fast10.cellsMask [b,i,j] = 770 ∧ XFoundation.Fast10.cellsMask [f,g,j] = 608) := by decide
  obtain ⟨m25,m28,m41,m576,m384,m98,m290,m578,m548,m97,m546,m322,m770,m608⟩ := hm
  have hct : ∀ u : Board, RMemory.cornerTarget u = cornerTarget10 u.black.encode u.gray.encode := by
    intro u; unfold RMemory.cornerTarget cornerTarget10
    apply List.any_congr rfl; intro fr
    simp only [RMemory.exactCells, eq_ofList_eq10, m41, hasAll_eq10, m576, m384,
      XFoundation.Fast10.hasCell10_eq, transform, XFoundation.Fast10.transform_encode]
    have h1 : ∀ n : Nat, (!(n &&& 16 != 0)) = (n &&& 16 == 0) := fun n => by cases (n &&& 16) <;> rfl
    have h2 : ∀ n : Nat, (!(n &&& 384 == 384)) = (n &&& 384 != 384) := fun n => by
      change (!(n &&& 384 == 384)) = !(n &&& 384 == 384); rfl
    simp only [XFoundation.Fast10.hasCell10, show (1 <<< c.index) = 4 from rfl, show (1 <<< e.index) = 16 from rfl, h1, h2]
  have hbf : (RMemory.braceFrame s).map (fun u => (u.black.encode, u.gray.encode)) =
      braceFrame10 s.black.encode s.gray.encode := by
    unfold RMemory.braceFrame braceFrame10
    -- match element-by-element via induction
    have aux : ∀ l : List Frame4,
        (l.findSome? fun fr =>
          let u := transform fr s
          if RMemory.exactCells u.black [a,d,e] || RMemory.exactCells u.black [c,d,e] || RMemory.exactCells u.black [a,d,f]
          then some u else none).map (fun u => (u.black.encode, u.gray.encode)) =
        l.findSome? fun fr =>
          let b := XFoundation.Fast10.transform10 fr s.black.encode
          let g := XFoundation.Fast10.transform10 fr s.gray.encode
          if b == 25 || b == 28 || b == 41 then some (b, g) else none := by
      intro l; induction l with
      | nil => rfl
      | cons fr tl ih =>
        simp only [List.findSome?_cons, RMemory.exactCells, eq_ofList_eq10, m25, m28, m41,
          transform, XFoundation.Fast10.transform_encode]
        by_cases hcond : (XFoundation.Fast10.transform10 fr s.black.encode == 25 ||
            XFoundation.Fast10.transform10 fr s.black.encode == 28 ||
            XFoundation.Fast10.transform10 fr s.black.encode == 41) = true
        · simp only [hcond, ↓reduceIte, Option.map_some, XFoundation.Fast10.transform_encode]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          simp only [RMemory.exactCells, eq_ofList_eq10, m25, m28, m41,
            transform, XFoundation.Fast10.transform_encode] at ih
          exact ih
    exact aux Frame4.all
  unfold RMemory.supportedTarget supportedTarget10
  rw [XFoundation.Fast10.robust_eq]
  cases XFoundation.Fast10.robust10 s.black.encode with
  | true => rfl
  | false =>
    cases hb : RMemory.braceFrame s with
    | none => rw [hb, Option.map_none] at hbf; rw [← hbf]
    | some u =>
      rw [hb, Option.map_some] at hbf; rw [← hbf]
      simp only [RMemory.exactCells, eq_ofList_eq10, m25, m28, m98, m290, m578, m548,
        m97, m546, m322, m770, m608, hct]

private def anchor10 (bm gm : Nat) : Bool :=
  (bm == 769 && gm == 152) || (bm == 97 && gm == 26) || (bm == 769 && gm == 146) ||
  (bm == 21 && gm == 552) || (bm == 19 && gm == 104)

private theorem anchor_eq10 (s : Board) : RMemory.anchor s = anchor10 s.black.encode s.gray.encode := by
  have hm : (XFoundation.Fast10.cellsMask [a,i,j] = 769 ∧ XFoundation.Fast10.cellsMask [d,e,h] = 152 ∧
      XFoundation.Fast10.cellsMask [a,f,g] = 97 ∧ XFoundation.Fast10.cellsMask [b,d,e] = 26 ∧
      XFoundation.Fast10.cellsMask [b,e,h] = 146 ∧ XFoundation.Fast10.cellsMask [a,c,e] = 21 ∧
      XFoundation.Fast10.cellsMask [d,f,j] = 552 ∧ XFoundation.Fast10.cellsMask [a,b,e] = 19 ∧
      XFoundation.Fast10.cellsMask [d,f,g] = 104) := by decide
  obtain ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ := hm
  unfold RMemory.anchor anchor10
  simp only [RMemory.exactCells, eq_ofList_eq10, m1, m2, m3, m4, m5, m6, m7, m8, m9]

private def rFoundationAdmittedSecond10 (bm gm : Nat) : Bool :=
  XFoundation.Fast10.live10 bm gm &&
    ((XFoundation.Fast10.robust10 bm && !XFoundation.Fast10.imm10 gm bm) ||
      (!XFoundation.Fast10.imm10 gm bm && !XFoundation.Fast10.bothCenters10 gm &&
        !hasCompletion10 gm bm && XFoundation.Fast10.oneCenter10 bm &&
        (bm &&& 72 != 0) && supportedTarget10 bm gm) ||
      Frame4.all.any fun fr =>
        anchor10 (XFoundation.Fast10.transform10 fr bm) (XFoundation.Fast10.transform10 fr gm))

private theorem rFoundationAdmitted_second_eq10 (t : Board) (ht : t.turn = .second) :
    RFoundation.admitted t = rFoundationAdmittedSecond10 t.black.encode t.gray.encode := by
  have hown : Rules.own t = t.gray := by rcases t with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
  have hopp : Rules.opponent t = t.black := by rcases t with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
  have himm : RMemory.immediate t = XFoundation.Fast10.imm10 t.gray.encode t.black.encode := by
    rw [XFoundation.Fast10.immediate_eq, ht]; rfl
  have hsup : RMemory.supported t.black = (t.black.encode &&& 72 != 0) := by
    have h := XFoundation.Fast10.and_mask_ne_zero t.black [d, g]
    have hm : XFoundation.Fast10.cellsMask [d, g] = 72 := by decide
    rw [hm] at h; simpa [RMemory.supported] using h.symm
  have hlf : Frame4.all.any (fun fr => RFoundation.localFrame (transform fr t)) =
      Frame4.all.any (fun fr => anchor10 (XFoundation.Fast10.transform10 fr t.black.encode)
        (XFoundation.Fast10.transform10 fr t.gray.encode)) := by
    apply List.any_congr rfl; intro fr
    simp only [RFoundation.localFrame, transform, ht, anchor_eq10, XFoundation.Fast10.transform_encode]
    rfl
  unfold RFoundation.admitted rFoundationAdmittedSecond10
  rw [XFoundation.Fast10.liveBoard_eq, ht, himm, XFoundation.Fast10.robust_eq,
      XFoundation.Fast10.bothCenters_eq, hasCompletion_eq10, hown, hopp,
      XFoundation.Fast10.oneCenter_eq, hsup, supportedTarget_eq10, hlf]
  have hneq : (Player.second == Player.first) = false := rfl
  simp [hneq]

private def refuge10 (own opp : Nat) : Bool :=
  (XFoundation.Fast10.succs10 own opp).any fun p =>
    p.2.2 && rFoundationAdmittedSecond10 p.1 p.2.1

private theorem refuge_eq10 (s : Board) (ht : s.turn = .first) (hl : Rules.liveBoard s = true) :
    refuge s = refuge10 s.black.encode s.gray.encode := by
  unfold refuge refuge10 RSource.targets
  simp only [hl, ↓reduceDIte]
  have heq := XFoundation.Fast10.any_eraseDups_successors_eq (StrongSolution.posOf s hl) hl
    (fun t => t.turn == .second && RFoundation.admitted t)
    (fun p => p.2.2 && rFoundationAdmittedSecond10 p.1 p.2.1)
    (by
      intro p hp
      let t := XFoundation.Fast10.decodeNext (StrongSolution.posOf s hl).val.turn p
      have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local s hl) s.turn hp
      have htu : t.turn = .second := by dsimp [t, StrongSolution.posOf]; rw [hbd.2.2.2.1, ht]; rfl
      have htb : t.black.encode = p.1 := by dsimp [t, StrongSolution.posOf]; rw [hbd.2.2.2.2.1, ht]; rfl
      have htg : t.gray.encode = p.2.1 := by dsimp [t, StrongSolution.posOf]; rw [hbd.2.2.2.2.2, ht]; rfl
      change (t.turn == .second && RFoundation.admitted t) = _
      rw [htu, beq_self_eq_true, Bool.true_and, rFoundationAdmitted_second_eq10 t htu, htb, htg]
      cases hp22 : p.2.2 with
      | true => simp
      | false =>
        have hnl : XFoundation.Fast10.live10 p.1 p.2.1 = false := by
          rw [← htb, ← htg, ← XFoundation.Fast10.liveBoard_eq]
          dsimp only [t, StrongSolution.posOf]; rw [hbd.2.1, hp22]
        simp [rFoundationAdmittedSecond10, hnl])
  have hown : (Rules.own s).encode = s.black.encode := by rcases s with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
  have hopp : (Rules.opponent s).encode = s.gray.encode := by rcases s with ⟨_, _, tu⟩; simp only at ht; subst ht; rfl
  dsimp only [StrongSolution.posOf] at heq
  rw [hown, hopp] at heq
  exact heq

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

private def deep10 : List (Nat × Nat × Player) :=
  (orbits deepLosses).map fun b => (b.black.encode, b.gray.encode, b.turn)
private def ssB10 : List (Nat × Nat × Player) :=
  ssB.map fun b => (b.black.encode, b.gray.encode, b.turn)

private theorem contains_enc (l : List Board) (bm gm : Nat) (tu : Player)
    (hb : bm < 1024) (hg : gm < 1024) :
    l.contains ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ =
      (l.map fun b => (b.black.encode, b.gray.encode, b.turn)).contains (bm, gm, tu) := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have h1 := XFoundation.Fast10.encode_decode bm hb
  have h2 := XFoundation.Fast10.encode_decode gm hg
  apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨x, h, by simp [x, h1, h2]⟩
  · rintro ⟨b, hb', hmk⟩
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨e1, e2, e3⟩ := hmk
    have eb := CellSet.encode_injective (e1.trans h1.symm)
    have eg := CellSet.encode_injective (e2.trans h2.symm)
    rcases b with ⟨_, _, _⟩; dsimp [x] at eb eg e3 ⊢; subst eb eg e3; exact hb'

private def proseCases10 (dp ss : List (Nat × Nat × Player)) (bm gm : Nat) : Bool :=
  let imm := XFoundation.Fast10.imm10 bm gm
  let w0 := imm || XFoundation.Fast10.bothCenters10 bm
  let l0 := XFoundation.Fast10.bothCenters10 gm
  let vc := XFoundation.Fast10.victimsCount10 bm gm
  let cI := !w0 && !l0 && decide (2 ≤ vc)
  let cII := !w0 && !l0 && vc == 1 && !XFoundation.Fast10.safeCenter10 gm bm
  let cIII := !w0 && !l0 && vc == 1 && XFoundation.Fast10.safeCenter10 gm bm
  let cIV := !w0 && !l0 && vc == 0 && XFoundation.Fast10.safeCenter10 gm bm
  let cV := !w0 && !l0 && vc == 0 && !XFoundation.Fast10.safeCenter10 gm bm
  let conc := concession10 bm gm
  let n0 := !XFoundation.Fast10.hasAnswer10 bm gm
  (w0 || !l0) && (!w0 || imm) && (!cI || conc) && (w0 || !n0 || conc) &&
    (!((cII || cV) && XFoundation.Fast10.inOrbit10 excSeeds10 bm gm) || dp.contains (bm, gm, .first)) &&
    (!((cIII || cIV) && XFoundation.Fast10.answerCount10 bm gm == 1) || ss.contains (bm, gm, .first))

private def cover10 (dp : List (Nat × Nat × Player)) (bm gm : Nat) : Bool :=
  XFoundation.Fast10.imm10 bm gm || concession10 bm gm || dp.contains (bm, gm, .first) ||
    rSourceAdmitted10 bm gm || refuge10 bm gm || qEntry10 bm gm

private def sCheck10 (dp ss : List (Nat × Nat × Player)) (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
    if tu == .first then proseCases10 dp ss bm gm && cover10 dp bm gm
    else concession10 gm bm == concession10 gm bm && dp.contains (bm, gm, .second) == dp.contains (gm, bm, .first)

private theorem sCheck_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    sCheck ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = sCheck10 deep10 ssB10 bm gm tu := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have h1 := XFoundation.Fast10.encode_decode bm hb
  have h2 := XFoundation.Fast10.encode_decode gm hg
  unfold sCheck sCheck10
  rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, h1, h2]
  cases tu with
  | second =>
    have hown : (Rules.own x).encode = gm := h2
    have hopp : (Rules.opponent x).encode = bm := h1
    rw [hown, hopp]
    by_cases hl : Rules.liveBoard x = true
    · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
        rw [XFoundation.Fast10.liveBoard_eq] at hl; dsimp only [x] at hl; rwa [h1, h2] at hl
      have hsw_l : Rules.liveBoard x.swapColors = true := by
        rw [XFoundation.Fast10.liveBoard_eq]
        simp only [Board.swapColors, x, h1, h2, XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hl10 ⊢
        exact ⟨⟨Eq.trans (Nat.and_comm gm bm) hl10.1.1, hl10.2⟩, hl10.1.2⟩
      have hks : kindS x.swapColors = kindS10 gm bm := by
        rw [kindS_eq10]; simp [Board.swapColors, Player.other, Rules.own, Rules.opponent, x, h1, h2]
      have hdp1 : deep x = deep10.contains (bm, gm, .second) := contains_enc (orbits deepLosses) bm gm .second hb hg
      have hdp2 : deep x.swapColors = deep10.contains (gm, bm, .first) := contains_enc (orbits deepLosses) gm bm .first hg hb
      have hc1 : onLive concession x = concession10 gm bm := by
        unfold onLive; simp only [hl, ↓reduceDIte, concession_eq10 (StrongSolution.posOf x hl) hl]
        change concession10 (Rules.own x).encode (Rules.opponent x).encode = _; rw [hown, hopp]
      have hc2 : onLive concession x.swapColors = concession10 gm bm := by
        unfold onLive; simp only [hsw_l, ↓reduceDIte, concession_eq10 (StrongSolution.posOf x.swapColors hsw_l) hsw_l]
        simp [StrongSolution.posOf, Board.swapColors, Player.other, Rules.own, Rules.opponent, x, h1, h2]
      have hneq : (Player.second == Player.first) = false := rfl
      have htsw : x.swapColors.turn = .first := rfl
      change (!(kindS10 gm bm && XFoundation.Fast10.live10 bm gm) ||
          (if (Player.second == Player.first) = true then _ else kindS x.swapColors && x.swapColors.turn == .first &&
            onLive concession x == onLive concession x.swapColors && deep x == deep x.swapColors)) = _
      simp only [hl10, Bool.and_true, hneq, Bool.false_eq_true, ↓reduceIte, htsw, beq_self_eq_true,
        hks, hdp1, hdp2, hc1, hc2]
      cases kindS10 gm bm <;> simp
    · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
        rw [XFoundation.Fast10.liveBoard_eq] at hl; dsimp only [x] at hl; rw [h1, h2] at hl; simpa using hl
      simp [hl10]
  | first =>
    have hown : (Rules.own x).encode = bm := h1
    have hopp : (Rules.opponent x).encode = gm := h2
    rw [hown, hopp]
    by_cases hl : Rules.liveBoard x = true
    · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
        rw [XFoundation.Fast10.liveBoard_eq] at hl; dsimp only [x] at hl; rwa [h1, h2] at hl
      have himm : RMemory.immediate x = XFoundation.Fast10.imm10 bm gm := by
        rw [XFoundation.Fast10.immediate_eq, h1, h2]; rfl
      have hlf : Rules.liveBoard (Rules.flipBoard x) = true := by
        rw [XFoundation.Fast10.liveBoard_eq]
        simp only [Rules.flipBoard, x, h1, h2, XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hl10 ⊢
        simp_all
      have hsc : RSource.safeCenter (Rules.flipBoard x) = XFoundation.Fast10.safeCenter10 gm bm := by
        rw [safeCenter_eq10 (Rules.flipBoard x) hlf]
        simp [Rules.flipBoard, Player.other, Rules.own, Rules.opponent, x, h1, h2]
      have hac : RSource.answerCount x = XFoundation.Fast10.answerCount10 bm gm := by
        unfold RSource.answerCount RSource.answers RSource.targets; simp only [hl, ↓reduceDIte]
        have := XFoundation.Fast10.answerCount10_eq ⟨x, by simp [Rules.validBoard, hl]⟩ hl rfl
          RSource.safeCenter (fun t hlt => safeCenter_eq10 t hlt)
        simpa [x, h1, h2] using this
      have hex : RSource.isException x = XFoundation.Fast10.inOrbit10 excSeeds10 bm gm := by
        unfold RSource.isException RSource.inOrbit
        rw [XFoundation.Fast10.inOrbit10_eq RSource.exceptionSeeds x (by
          intro sd hsd; simp only [RSource.exceptionSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsd
          rcases hsd with rfl | rfl | rfl <;> rfl), excSeeds10_eq, h1, h2]
      have hdp : deep x = deep10.contains (bm, gm, .first) := contains_enc (orbits deepLosses) bm gm .first hb hg
      have hss : ssB.contains x = ssB10.contains (bm, gm, .first) := contains_enc ssB bm gm .first hb hg
      have hconc : onLive concession x = concession10 bm gm := by
        unfold onLive; simp only [hl, ↓reduceDIte, concession_eq10 (StrongSolution.posOf x hl) hl]
        change concession10 (Rules.own x).encode (Rules.opponent x).encode = _; rw [hown, hopp]
      have hsrc : RSource.protectedSource .first x = rSourceAdmitted10 bm gm := by
        have := protectedSource_eq10 x; simpa [Rules.own, Rules.opponent, x, h1, h2] using this
      have href : refuge x = refuge10 bm gm := by rw [refuge_eq10 x rfl hl, h1, h2]
      have hqe : onLive StructuralClasses.qEntry x = qEntry10 bm gm := by
        unfold onLive; simp only [hl, ↓reduceDIte, qEntry_eq10 (StrongSolution.posOf x hl) hl]
        change qEntry10 (Rules.own x).encode (Rules.opponent x).encode = _; rw [hown, hopp]
      have hvc : (RSource.victims x).length = XFoundation.Fast10.victimsCount10 bm gm := by
        unfold RSource.victims; simpa [x, h1, h2] using XFoundation.Fast10.victimsCount10_eq x.black x.gray
      have hpc : proseCases x = proseCases10 deep10 ssB10 bm gm := by
        unfold proseCases proseCases10 RSource.category RSource.w0 RSource.l0
        rw [show Rules.liveBoard x = true from hl, show x.turn = .first from rfl]
        simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            himm, XFoundation.Fast10.bothCenters_eq, hvc, hsc, hac, hex, hdp, hss, hconc]
        rw [show x.black.encode = bm from h1, show x.gray.encode = gm from h2]
        have hn0 : (XFoundation.Fast10.answerCount10 bm gm != 0) = XFoundation.Fast10.hasAnswer10 bm gm := by
          rw [← XFoundation.Fast10.one_le_answerCount10_eq]
          cases ha : XFoundation.Fast10.answerCount10 bm gm <;> simp
        have hve : (RSource.victims x).isEmpty = (XFoundation.Fast10.victimsCount10 bm gm == 0) := by
          rw [← hvc]; cases RSource.victims x <;> rfl
        rw [hn0, hve]
        have hcat : ∀ c₁ c₂ : RSource.Category, (c₁ == c₂) = decide (c₁ = c₂) := by
          intro c₁ c₂; cases c₁ <;> cases c₂ <;> rfl
        have hcat' : ∀ c₁ c₂ : RSource.Category, (c₁ != c₂) = !decide (c₁ = c₂) := by
          intro c₁ c₂; cases c₁ <;> cases c₂ <;> rfl
        cases XFoundation.Fast10.imm10 bm gm <;>
          cases XFoundation.Fast10.bothCenters10 bm <;>
          cases XFoundation.Fast10.bothCenters10 gm <;>
          cases XFoundation.Fast10.safeCenter10 gm bm <;>
          cases XFoundation.Fast10.victimsCount10 bm gm with
          | zero => simp [Bool.not_not, hcat, hcat']
          | succ n => cases n <;> simp [Bool.not_not, hcat, hcat']
      have hcov : cover x = cover10 deep10 bm gm := by
        unfold cover cover10; rw [himm, hconc, hdp, hsrc, href, hqe]
      change (!(kindS10 bm gm && XFoundation.Fast10.live10 bm gm) || (if (Player.first == Player.first) = true then proseCases x && cover x else _)) =
        (!(kindS10 bm gm && XFoundation.Fast10.live10 bm gm) || (if (Player.first == Player.first) = true then proseCases10 deep10 ssB10 bm gm && cover10 deep10 bm gm else _))
      simp only [hl10, Bool.and_true, beq_self_eq_true, ↓reduceIte, hpc, hcov]
    · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
        rw [XFoundation.Fast10.liveBoard_eq] at hl; dsimp only [x] at hl; rw [h1, h2] at hl; simpa using hl
      simp [hl10]

private def subBlkCheck10 (k j : Nat) : Bool :=
  let dp := deep10
  let ss := ssB10
  (((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).drop (3 * j) |>.take 3).all fun bm =>
    XFoundation.Fast10.tripleMasks.all fun gm =>
      sCheck10 dp ss bm gm .first && sCheck10 dp ss bm gm .second

private theorem subBlk_eq10 (k j : Nat) :
    (subBlk k j).all (Abalone.StructuralProse.rowAll sCheck) = subBlkCheck10 k j := by
  unfold subBlk Abalone.StructuralProse.blk subBlkCheck10
  rw [XFoundation.Fast10.triples_eq_decode, ← List.map_drop, ← List.map_take,
      ← List.map_drop, ← List.map_take, List.all_map]
  apply all_congr_mem; intro bm hbm
  have hbl : bm < 1024 := XFoundation.Fast10.tripleMasks_lt
    (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take hbm))))
  dsimp only [Function.comp_apply, Abalone.StructuralProse.rowAll]
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  apply all_congr_mem; intro gm hgm
  have hgl : gm < 1024 := XFoundation.Fast10.tripleMasks_lt hgm
  dsimp only [Function.comp_apply]; simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [sCheck_eq10 bm gm .first hbl hgl, sCheck_eq10 bm gm .second hbl hgl]

private theorem blk_split4 (k : Nat) :
    Abalone.StructuralProse.blk k = subBlk k 0 ++ subBlk k 1 ++ subBlk k 2 ++ subBlk k 3 := by
  let xs := Abalone.StructuralProse.blk k
  have hlen : xs.length ≤ 12 := by
    dsimp [xs, Abalone.StructuralProse.blk]
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have h0 : xs.take 3 ++ xs.drop 3 = xs := List.take_append_drop 3 xs
  have h1 : (xs.drop 3).take 3 ++ xs.drop 6 = xs.drop 3 := by
    have h := List.take_append_drop 3 (xs.drop 3)
    rw [List.drop_drop] at h
    exact h
  have h2 : (xs.drop 6).take 3 ++ xs.drop 9 = xs.drop 6 := by
    have h := List.take_append_drop 3 (xs.drop 6)
    rw [List.drop_drop] at h
    exact h
  have h3 : (xs.drop 9).take 3 = xs.drop 9 :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  change xs = xs.take 3 ++ (xs.drop 3).take 3 ++ (xs.drop 6).take 3 ++ (xs.drop 9).take 3
  rw [h3, List.append_assoc, List.append_assoc, h2, h1, h0]

private theorem partB_of_sub4 (k : Nat)
    (h0 : (subBlk k 0).all (Abalone.StructuralProse.rowAll sCheck) = true)
    (h1 : (subBlk k 1).all (Abalone.StructuralProse.rowAll sCheck) = true)
    (h2 : (subBlk k 2).all (Abalone.StructuralProse.rowAll sCheck) = true)
    (h3 : (subBlk k 3).all (Abalone.StructuralProse.rowAll sCheck) = true) :
    partB k sCheck = true := by
  change (Abalone.StructuralProse.blk k).all (Abalone.StructuralProse.rowAll sCheck) = true
  rw [blk_split4 k]
  simp only [List.all_append, h0, h1, h2, h3, Bool.and_self]

section
set_option maxRecDepth 100000
private theorem s_0_0 : (subBlk 0 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_0_1 : (subBlk 0 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_0_2 : (subBlk 0 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_0_3 : (subBlk 0 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_1_0 : (subBlk 1 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_1_1 : (subBlk 1 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_1_2 : (subBlk 1 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_1_3 : (subBlk 1 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_2_0 : (subBlk 2 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_2_1 : (subBlk 2 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_2_2 : (subBlk 2 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_2_3 : (subBlk 2 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_3_0 : (subBlk 3 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_3_1 : (subBlk 3 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_3_2 : (subBlk 3 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_3_3 : (subBlk 3 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_4_0 : (subBlk 4 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_4_1 : (subBlk 4 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_4_2 : (subBlk 4 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_4_3 : (subBlk 4 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_5_0 : (subBlk 5 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_5_1 : (subBlk 5 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_5_2 : (subBlk 5 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_5_3 : (subBlk 5 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_6_0 : (subBlk 6 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_6_1 : (subBlk 6 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_6_2 : (subBlk 6 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_6_3 : (subBlk 6 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_7_0 : (subBlk 7 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_7_1 : (subBlk 7 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_7_2 : (subBlk 7 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_7_3 : (subBlk 7 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_8_0 : (subBlk 8 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_8_1 : (subBlk 8 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_8_2 : (subBlk 8 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_8_3 : (subBlk 8 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_9_0 : (subBlk 9 0).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_9_1 : (subBlk 9 1).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_9_2 : (subBlk 9 2).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
private theorem s_9_3 : (subBlk 9 3).all (Abalone.StructuralProse.rowAll sCheck) = true := by rw [subBlk_eq10]; decide +kernel
end

theorem s_0 : partB 0 sCheck = true := partB_of_sub4 0 s_0_0 s_0_1 s_0_2 s_0_3
theorem s_1 : partB 1 sCheck = true := partB_of_sub4 1 s_1_0 s_1_1 s_1_2 s_1_3
theorem s_2 : partB 2 sCheck = true := partB_of_sub4 2 s_2_0 s_2_1 s_2_2 s_2_3
theorem s_3 : partB 3 sCheck = true := partB_of_sub4 3 s_3_0 s_3_1 s_3_2 s_3_3
theorem s_4 : partB 4 sCheck = true := partB_of_sub4 4 s_4_0 s_4_1 s_4_2 s_4_3
theorem s_5 : partB 5 sCheck = true := partB_of_sub4 5 s_5_0 s_5_1 s_5_2 s_5_3
theorem s_6 : partB 6 sCheck = true := partB_of_sub4 6 s_6_0 s_6_1 s_6_2 s_6_3
theorem s_7 : partB 7 sCheck = true := partB_of_sub4 7 s_7_0 s_7_1 s_7_2 s_7_3
theorem s_8 : partB 8 sCheck = true := partB_of_sub4 8 s_8_0 s_8_1 s_8_2 s_8_3
theorem s_9 : partB 9 sCheck = true := partB_of_sub4 9 s_9_0 s_9_1 s_9_2 s_9_3

theorem cases_all : everyBoard sCheck = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact s_0
  | 1, _ => exact s_1
  | 2, _ => exact s_2
  | 3, _ => exact s_3
  | 4, _ => exact s_4
  | 5, _ => exact s_5
  | 6, _ => exact s_6
  | 7, _ => exact s_7
  | 8, _ => exact s_8
  | 9, _ => exact s_9

theorem check_at (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true) :
    (if s.val.turn == .first then proseCases s.val && cover s.val
     else kindS s.val.swapColors && s.val.swapColors.turn == .first &&
       onLive concession s.val == onLive concession s.val.swapColors &&
       deep s.val == deep s.val.swapColors) = true := by
  have h := everyBoard_at cases_all s.val (Rules.live_of_no_winner s live)
  simpa only [sCheck, kind, Rules.live_of_no_winner s live, Bool.and_self, Bool.not_true,
    Bool.false_or] using h

/-- Section 5's case split, as the chapter writes it, on every S position with Black to move. -/
theorem prose_cases (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (turn : s.val.turn = .first) : proseCases s.val = true := by
  have h := check_at s live kind
  simp only [turn, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact h.1

/-- Categories II and V with a remaining answer, outside X, are R's sources. -/
theorem two_five_R (x : Board) (live : Rules.liveBoard x = true) (turn : x.turn = .first)
    (c : RSource.category x = .II ∨ RSource.category x = .V) (nx : RSource.isException x = false)
    (n : 1 ≤ RSource.answerCount x) : RSource.protectedSource .first x = true := by
  have r0 : RSource.r0 x = true := (RSource.r0_iff x).mpr (Or.inl ⟨c, nx, n⟩)
  simp [RSource.protectedSource, Board.normalize, RSource.admitted, live, turn, r0]

/-- Categories III and IV with two or more remaining answers are R's sources. -/
theorem three_four_R (x : Board) (live : Rules.liveBoard x = true) (turn : x.turn = .first)
    (c : RSource.category x = .III ∨ RSource.category x = .IV) (n : 2 ≤ RSource.answerCount x) :
    RSource.protectedSource .first x = true := by
  have r0 : RSource.r0 x = true := (RSource.r0_iff x).mpr (Or.inr ⟨c, n⟩)
  simp [RSource.protectedSource, Board.normalize, RSource.admitted, live, turn, r0]

/-- The exceptions X: `adi/cfj` and its frames are not S; the S ones (`aeh/cfj`, `afh/deg` and
their frames) are deep losses. -/
theorem x_on_s : (Frame4.all.flatMap fun f => RSource.exceptionSeeds.map (transform f)).all
    (fun x => !kindS x || deep x) = true ∧
    (Frame4.all.map fun f => transform f (RSource.exceptionSeeds[0]'(by decide))).all
      (fun x => !kindS x) = true := by decide +kernel

/-- SS4's and SS6's refuges reach a base of R's foundation. -/
theorem refuge_rows : (ssRows.filter fun r => match r.why with
    | .robustBase | .anchorBase => true | _ => false).all
    (fun r => RFoundation.admitted (after r) && r.board.turn == .first) = true := by decide +kernel

/-- Every image of SS4 and SS6 with Black to move has such a refuge (`refuge`, used by `cover`). -/
theorem refuge_images : ((StructuralProseRest.images (ssRows.filter fun r => match r.why with
    | .robustBase | .anchorBase => true | _ => false)).filter (·.turn == .first)).all
    (fun x => kindS x && refuge x) = true := by
  have hlive : ((StructuralProseRest.images (ssRows.filter fun r => match r.why with
      | .robustBase | .anchorBase => true | _ => false)).filter (·.turn == .first)).all
      (fun x => XFoundation.Fast10.live10 x.black.encode x.gray.encode) = true := by decide +kernel
  have hfast : ((StructuralProseRest.images (ssRows.filter fun r => match r.why with
      | .robustBase | .anchorBase => true | _ => false)).filter (·.turn == .first)).all
      (fun x => kindS10 (Rules.own x).encode (Rules.opponent x).encode &&
        refuge10 x.black.encode x.gray.encode) = true := by decide +kernel
  refine List.all_eq_true.mpr fun x hx => ?_
  have ht : x.turn = .first := by simpa using (List.mem_filter.mp hx).2
  have hl : Rules.liveBoard x = true := by
    rw [XFoundation.Fast10.liveBoard_eq]; exact List.all_eq_true.mp hlive x hx
  rw [refuge_eq10 x ht hl, kindS_eq10]
  exact List.all_eq_true.mp hfast x hx

/-! ## The conclusion of section 5 -/

theorem won_nonloss {p : Player} {s : Rules.Position} {n : Nat}
    (w : ∃ σ : Strategy Rules.game p, WinWithin σ s n) : Nonloss Rules.game p s :=
  let ⟨_, win⟩ := w
  win.nonloss

/-- Black, to move on an S position that is neither a concession nor a copy of a deep loss, does
not lose. -/
theorem black_nonloss (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (turn : s.val.turn = .first) (conc : concession s = false) (dp : deep s.val = false) :
    Nonloss Rules.game .first s := by
  have h := check_at s live kind
  simp only [turn, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have c := h.2
  simp only [cover, onLive_eq s live, conc, dp, Bool.or_false, Bool.or_eq_true] at c
  rcases c with ((((imm | src) | ref) | qe))
  · have w0 : StructuralWin.wle 0 s = true := by simp [StructuralWin.wle, live, imm]
    exact won_nonloss ((StructuralWin.sound 0).1 .first s turn w0)
  · exact RColorNonloss.protected_nonloss .first s src
  · obtain ⟨t, mem, ok⟩ := List.any_eq_true.mp ref
    obtain ⟨q, legal, eq⟩ := (RSource.mem_targets_iff (Rules.live_of_no_winner s live) t).mp mem
    simp only [Bool.and_eq_true] at ok
    have safe : Nonloss Rules.game .first q :=
      RFoundation.nonloss (s := q) (by show RFoundation.admitted q.val = true; rw [eq]; exact ok.2)
    exact nonloss_of_move live turn legal safe
  · have w3 := StructuralClasses.qEntry_level live qe
    exact won_nonloss ((StructuralWin.sound 3).1 .first s turn w3)

/-- Section 5: on an S position that is neither a concession nor a copy of a deep loss, the side to
move does not lose. With Gray to move, by the colour swap. -/
theorem current_nonloss (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = false) (dp : deep s.val = false) : Nonloss Rules.game s.val.turn s := by
  cases turn : s.val.turn with
  | first => exact black_nonloss s live kind turn conc dp
  | second =>
    have h := check_at s live kind
    simp only [turn, reduceCtorEq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨k2, t2⟩, c2⟩, d2⟩ := h
    have live2 : Rules.winner (ColorSwap.swap s) = none := by
      have w := ColorSwap.swap_winner s
      change Rules.winner (ColorSwap.swap s) = (Rules.winner s).map Player.other at w
      rw [w, live]; rfl
    have c2' : concession (ColorSwap.swap s) = false := by
      rw [← onLive_eq (p := concession) _ live2, ColorSwap.swap_val, ← c2,
        onLive_eq (p := concession) s live, conc]
    have black := black_nonloss (ColorSwap.swap s) live2 (by simpa using k2) (by simpa using t2) c2'
      (by simpa [← d2] using dp)
    exact (RColorNonloss.nonloss_iff .second s).mpr black

/-! ## Section 6 with the search's W and L -/

open Abalone.UpperSearch (masks idx has agree fixed S T)

/-- The residual positions of the search (neither bit) are B with R's source for the side to move,
S, N or E; kind A has none. -/
def zCheck (x : Board) : Bool :=
  !Rules.liveBoard x || (masks 12).1.testBit (idx x) || (masks 12).2.testBit (idx x) ||
    kindS x || kindN x || kindE x || (kindB x && RSource.protectedSource x.turn x)

theorem zero_bits : everyBoard zCheck = true := by
  refine List.all_eq_true.mpr fun bl _ => List.all_eq_true.mpr fun gr _ =>
    List.all_eq_true.mpr fun tn _ => ?_
  let x : Board := ⟨bl, gr, tn⟩
  show zCheck x = true
  unfold zCheck
  by_cases hl : Rules.liveBoard x = true
  · let s : Rules.Position := ⟨x, by simp only [Rules.validBoard, hl, Bool.true_or]⟩
    have live : Rules.winner s = none := Rules.live_board_no_winner x hl
    have winBit : ∀ {n : Nat}, n ≤ 12 → StructuralChapter.Won s.val.turn s n →
        (masks 12).1.testBit (idx x) = true := fun le w =>
      (UpperSearch.complete agree 12 _ s live (exists_winWithin_weaken w le)).1 rfl
    have lossBit : ∀ {n : Nat}, n ≤ 12 → StructuralChapter.Won s.val.turn.other s n →
        (masks 12).2.testBit (idx x) = true := fun le l =>
      UpperSearch.mask_of_loss s live (exists_winWithin_weaken l le)
    rcases StructuralClasses.kinds_cover s live with kA | kB | kS | kN | kE
    · by_cases h0 : c0 x = true
      · have h0s : c0 s.val = true := h0
        have hw : StructuralClasses.winA s = true := by simp [StructuralClasses.winA, kA, h0s]
        simp [winBit (by omega : 7 ≤ 12) (StructuralClasses.a_win s live hw)]
      · have h0f : c0 x = false := by simpa using h0
        have h0fs : c0 s.val = false := h0f
        have hlA : StructuralClasses.lossA s = true := by simp [StructuralClasses.lossA, kA, h0fs]
        simp [lossBit (by omega : 8 ≤ 12) (StructuralClasses.a_loss s live hlA)]
    · by_cases h0 : c0 x = true
      · simp [winBit (by omega : 7 ≤ 12) (StructuralClasses.c0_won s live h0)]
      · have h0f : c0 x = false := by simpa using h0
        by_cases h1 : StructuralClasses.c1 s = true
        · simp [winBit (by omega : 9 ≤ 12) (StructuralClasses.c1_won s live h1)]
        · have h1f : StructuralClasses.c1 s = false := by simpa using h1
          have cand := StructuralDNB.b_candidates s live kB h0f h1f
          simp only [orbits, StructuralDNB.candidatesB, List.flatMap_append, List.mem_append] at cand
          rcases cand with ((shallow | deep) | bx) | draw
          · have e7 := onLive_at s live
              (List.all_eq_true.mp StructuralClasses.shallow_copies x shallow)
            simp [winBit (by omega : 7 ≤ 12) (StructuralArgument.entry_won 7 s live e7)]
          · simp [winBit (by omega : 11 ≤ 12) (StructuralClasses.bx_won s live deep)]
          · have copy : s.val ∈ orbit StructuralClasses.bx7 := by simpa [orbits] using bx
            have lb : StructuralClasses.lossB s = true := by
              simp [StructuralClasses.lossB, kB, copy]
            simp [lossBit (by omega : 8 ≤ 12) (StructuralClasses.b_loss s live lb)]
          · have src : RSource.protectedSource x.turn x = true :=
              onLive_at s live (List.all_eq_true.mp StructuralDNB.draws_held x draw)
            have kB' : kindB x = true := kB
            simp [kB', src]
    · have kS' : kindS x = true := kS; simp [kS']
    · have kN' : kindN x = true := kN; simp [kN']
    · have kE' : kindE x = true := kE; simp [kE']
  · have hlf : Rules.liveBoard x = false := by simpa using hl
    simp [hlf]

theorem w_win (t : Rules.Position) (w : S t) : FiniteWin Rules.game (Rules.game.turn t) t :=
  SearchSolution.finite_of_won ((UpperSearch.sound agree 12 t w.1).1 w.2)

/-- A forced win of the opponent within at most 12 plies puts the board in the loss mask. -/
theorem lost_bit {s : Rules.Position} (live : Rules.winner s = none) {n : Nat} (le : n ≤ 12)
    (w : ∃ σ : Strategy Rules.game s.val.turn.other, WinWithin σ s n) : has (masks 12).2 s :=
  UpperSearch.mask_of_loss s live (exists_winWithin_weaken w le)

/-- Section 6: every residual position of the search has a move into the residual set. On B and S
the move is S0's from the side to move's non-loss; on N and E it is the definitions and DN. -/
theorem keep_prose (s : Rules.Position) (z : DrawClosure.Z Rules.game (S) (T) s) :
    ∃ t, Rules.game.Move s t ∧ DrawClosure.Z Rules.game (S) (T) t := by
  obtain ⟨live, notS, notT⟩ := z
  have zc := everyBoard_at zero_bits s.val (Rules.live_of_no_winner s live)
  have nw : (masks 12).1.testBit (idx s.val) = false := by
    cases h : (masks 12).1.testBit (idx s.val)
    · rfl
    · exact absurd ⟨live, h⟩ notS
  have nl : (masks 12).2.testBit (idx s.val) = false := by
    cases h : (masks 12).2.testBit (idx s.val)
    · rfl
    · exact absurd ⟨live, h⟩ notT
  have z : DrawClosure.Z Rules.game (S) (T) s := ⟨live, notS, notT⟩
  simp only [zCheck, Rules.live_of_no_winner s live, nw, nl, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true] at zc
  rcases zc with (((kS | kN) | kE) | ⟨_, src⟩)
  · have conc : concession s = false := by
      cases c : concession s
      · rfl
      · have l2 := StructuralClasses.conc_level live c
        exact absurd ⟨live, lost_bit live (by decide) ((StructuralWin.sound 2).2 _ s
          (Player.other_other _).symm l2)⟩ notT
    have dp : deep s.val = false := by
      cases d : deep s.val
      · rfl
      · have l4 := StructuralClasses.deep_loss_level live (List.contains_iff_mem.mp d)
        exact absurd ⟨live, lost_bit live (by decide) ((StructuralWin.sound 4).2 _ s
          (Player.other_other _).symm l4)⟩ notT
    exact DrawClosure.s0_has_z_successor (UpperSearch.boundary agree fixed) w_win z (current_nonloss s live kS conc dp)
  · exact UpperSearch.keep agree fixed s z
  · exact UpperSearch.keep agree fixed s z
  · exact DrawClosure.s0_has_z_successor (UpperSearch.boundary agree fixed) w_win z (RColorNonloss.protected_nonloss _ s src)

/-- Section 6: on every residual position of the search both sides avoid losing. -/
theorem draw_prose (s : Rules.Position) (live : Rules.winner s = none) (nw : ¬ has (masks 12).1 s)
    (nl : ¬ has (masks 12).2 s) : Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s :=
  DrawClosure.both_nonloss (UpperSearch.boundary agree fixed) keep_prose (UpperSearch.s_nonloss agree)
    ⟨live, fun h => nw h.2, fun h => nl h.2⟩

end Abalone.StructuralSDefense
