import Abalone.StructuralSCurrent
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin

/-!
# The prose classifications of E-DIRECT, DN-S and S-CURRENT (2026-11-12)

`StructuralEDirect`, `StructuralDNS` and `StructuralSCurrent` prove their conclusions on every
board without following the prose. This module states the prose's own case analyses and checks
them on every board, so that the tables of the three chapters are theorems:

* E-DIRECT section 2: the eight occupancy rules ED1-ED8 pick, in every frame that carries the
  mover's shape to one of the 17 representatives, a legal move that blocks (`rule_abc` and the
  other 55 rows, `rule_rows`, `rule_held_of`), so the prose's move alone keeps an E position out
  of `L` (`e_not_L_rule`). Every move the rules give puts a marble on e or f (`targets_center`).
  Section 1: the 17 rows are the board-symmetry orbits of their representatives and partition
  the 56 outer triples (`seventeen`). Section 3, lemma EF in its general form (`ef_general`).
* DN-S: an S move from S to S leaves the opponent in place, and a quiet push from S reaches A
  (`quiet_all`); the S moves into the three deep losses are exactly the images of the ten rows
  (`complete_all`, `pairs_legal`); each row's witness wins as the row says, and the predecessor of
  an F70 row is a copy of F70 (`rows_ok`).
* S-CURRENT section 2: two victims without an exit of the side to move are the six forms, all
  concessions (`double_all`), and each form has two victims and no exit (`doubles_ok`); section 3: a quiet push onto both centers is the form black e,
  gray f g, d empty with the third gray marble on a, b or c up to symmetry (`push_all`), and the
  thirty cells of the inventory (`inventory_ok`): an exit, no remaining move, the single
  remaining move, or two distinct remaining moves among at least two, as the prose's table prints.

Each property over all boards is checked in ten blocks of twelve black triples (`partB`,
`everyBoard_of_parts`). The board types and judgements are those of the three modules; R's
non-loss enters only through `not_W` in `e_not_L_rule`. The theorems do not replace the
whole-board proofs of `StructuralEDirect`, `StructuralDNS` and `StructuralSCurrent`; they show
that the prose's own tables and case splits are exact.
-/

namespace Abalone.StructuralProse
open Abalone.StructuralArgument (onLive onLive_at)
open Abalone.StructuralEDirect (kE blocks held outerTriples not_lle0)
open Abalone.StructuralDNB (not_W lle_cases)

/-- Every board with the black triple `bl`. -/
def rowAll (p : Board → Bool) (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn => p ⟨bl, gr, tn⟩

def everyBoard (p : Board → Bool) : Bool := XFoundation.triples.all (rowAll p)

/-- The boards whose black triple is in the `k`-th block of twelve. -/
def partB (k : Nat) (p : Board → Bool) : Bool := ((XFoundation.triples.drop (12 * k)).take 12).all (rowAll p)

/-- The `k`-th block of twelve black triples. -/
def blk (k : Nat) : List CellSet := (XFoundation.triples.drop (12 * k)).take 12

theorem blocks_eq : XFoundation.triples = blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ++ blk 6 ++
    blk 7 ++ blk 8 ++ blk 9 := by decide +kernel

theorem everyBoard_of_parts (p : Board → Bool) (h : ∀ k, k < 10 → partB k p = true) : everyBoard p = true := by
  have split : everyBoard p = (blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4 ++ blk 5 ++ blk 6 ++ blk 7 ++ blk 8 ++
      blk 9).all (rowAll p) := by
    rw [← blocks_eq]; rfl
  rw [split]
  have e : ∀ k, (blk k).all (rowAll p) = partB k p := fun _ => rfl
  simp only [List.all_append, e, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega), Bool.and_self]

/-! ### 10-bit fast mirrors -/

private theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ v ∈ l, f v = g v) : l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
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

private def noCenter10 (m : Nat) : Bool := (m &&& 48) == 0
private def kindA10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.bothCenters10 own || XFoundation.Fast10.bothCenters10 opp
private def kindS10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && XFoundation.Fast10.oneCenter10 opp
private def kindE10 (own opp : Nat) : Bool := noCenter10 own && noCenter10 opp

private theorem noCenter_eq10 (s : CellSet) : noCenter s = noCenter10 s.encode := by
  have h := XFoundation.Fast10.and_mask_eq_zero s [e, f]
  have hm : XFoundation.Fast10.cellsMask [e, f] = 48 := by decide
  rw [hm] at h
  unfold noCenter noCenter10
  rw [h]; simp only [List.any_cons, List.any_nil, Bool.or_false]; cases s.has e <;> cases s.has f <;> rfl

private theorem kindA_eq10 (x : Board) :
    kindA x = kindA10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindA kindA10
  rw [XFoundation.Fast10.bothCenters_eq, XFoundation.Fast10.bothCenters_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, Rules.opponent, Bool.or_comm]

private theorem kindS_eq10 (x : Board) :
    kindS x = kindS10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindS kindS10
  rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, Rules.opponent, Bool.and_comm]

private theorem kindE_eq10 (x : Board) :
    kindE x = kindE10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindE kindE10
  rw [noCenter_eq10, noCenter_eq10]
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
    StructuralClasses.c1 s = c1_10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold StructuralClasses.c1 c1_10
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
  unfold conceded10
  rw [c0_eq10]
  congr 1
  exact c1_eq10 s hl

private def concession10 (own opp : Nat) : Bool :=
  !c0_10 own opp && (XFoundation.Fast10.succs10 own opp).all fun p =>
    p.2.2 && conceded10 p.2.1 p.1

private theorem concession_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    StructuralChapter.concession s = concession10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold StructuralChapter.concession concession10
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

private def guards10 (own opp : Nat) : Bool :=
  c0_10 own opp || c1_10 own opp || rSourceAdmitted10 own opp

private theorem guards_eq10 (t : Rules.Position) (hl : Rules.liveBoard t.val = true) :
    StructuralDNB.guards t = guards10 (Rules.own t.val).encode (Rules.opponent t.val).encode := by
  unfold StructuralDNB.guards guards10
  rw [c0_eq10, c1_eq10 t hl, protectedSource_eq10]

private def blocks10 (own opp : Nat) : Bool :=
  !c0_10 own opp && (XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && guards10 p.2.1 p.1

private theorem blocks_eq10 (u : Rules.Position) (hl : Rules.liveBoard u.val = true) :
    blocks u = blocks10 (Rules.own u.val).encode (Rules.opponent u.val).encode := by
  unfold blocks blocks10
  rw [c0_eq10]
  cases hc0 : c0_10 (Rules.own u.val).encode (Rules.opponent u.val).encode with
  | true => simp
  | false =>
    have hno_imm : XFoundation.Fast10.imm10 (Rules.own u.val).encode (Rules.opponent u.val).encode = false := by
      unfold c0_10 at hc0; simp only [Bool.or_eq_false_iff] at hc0; exact hc0.1
    simp only [Bool.not_false, Bool.true_and]
    apply XFoundation.Fast10.all_successors_eq u hl
    intro t p hp heq1
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp_local u.val hl) u.val.turn hp
    rw [heq1] at hb
    cases hp22 : p.2.2 with
    | false =>
      exfalso
      have hmem : t ∈ Rules.successors u := (XFoundation.Fast10.fastSucc_iff u hl t).mpr ⟨p, hp, heq1⟩
      have hwin : Rules.winner t = some u.val.turn := by
        change Rules.boardWinner t.val = _; rw [hb.2.2.1, hp22]; rfl
      have hany : (Rules.successors u).any (fun v => Rules.winner v == some u.val.turn) = true :=
        List.any_eq_true.mpr ⟨t, hmem, by simp [hwin]⟩
      have himm := (XFoundation.Fast10.fastWinsInOne_iff u hl).mp hany
      rw [hno_imm] at himm; cases himm
    | true =>
      have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
      obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
      simp only [Bool.true_and, guards_eq10 t htl, hto, htw]

private def partB10 (k : Nat) (f : Nat → Nat → Player → Bool) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).all fun bm =>
    XFoundation.Fast10.tripleMasks.all fun gm => f bm gm .first && f bm gm .second

private theorem partB_eq10 (k : Nat) (p : Board → Bool) (f : Nat → Nat → Player → Bool)
    (hp : ∀ bm gm tu, bm < 1024 → gm < 1024 → p ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = f bm gm tu) :
    partB k p = partB10 k f := by
  unfold partB partB10
  rw [XFoundation.Fast10.triples_eq_decode, ← List.map_drop, ← List.map_take, List.all_map]
  apply all_congr_mem
  intro bm hbm
  have hbm' : bm ∈ XFoundation.Fast10.tripleMasks := List.mem_of_mem_drop (List.mem_of_mem_take hbm)
  change rowAll p (CellSet.decode bm) = _
  unfold rowAll
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  apply all_congr_mem
  intro gm hgm
  change ([Player.first, Player.second].all fun tn => p ⟨CellSet.decode bm, CellSet.decode gm, tn⟩) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [hp bm gm .first (XFoundation.Fast10.tripleMasks_lt hbm') (XFoundation.Fast10.tripleMasks_lt hgm),
      hp bm gm .second (XFoundation.Fast10.tripleMasks_lt hbm') (XFoundation.Fast10.tripleMasks_lt hgm)]

private def encodeBoardList (l : List Board) : List (Nat × Nat × Player) :=
  l.map fun b => (b.black.encode, b.gray.encode, b.turn)

private theorem contains_encodeBoardList (l : List Board) (bm gm : Nat) (tu : Player)
    (hb : bm < 1024) (hg : gm < 1024) :
    l.contains ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ =
      (encodeBoardList l).contains (bm, gm, tu) := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
  apply Bool.eq_iff_iff.mpr
  simp only [encodeBoardList, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨x, h, by simp [x, henc_b, henc_g]⟩
  · rintro ⟨b, hb', hmk⟩
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨h1, h2, h3⟩ := hmk
    have e1 : b.black = x.black := CellSet.encode_injective (h1.trans henc_b.symm)
    have e2 : b.gray = x.gray := CellSet.encode_injective (h2.trans henc_g.symm)
    have e3 : b.turn = x.turn := h3
    rcases b with ⟨_, _, _⟩; dsimp [x] at e1 e2 e3 ⊢; subst e1 e2 e3; exact hb'

private theorem board_encode_eq (x : Board) (bm gm : Nat) (tu : Player)
    (hb : bm < 1024) (hg : gm < 1024) :
    (x == ⟨CellSet.decode bm, CellSet.decode gm, tu⟩) =
      (x.black.encode == bm && x.gray.encode == gm && x.turn == tu) := by
  have henc_b : (CellSet.decode bm).encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : (CellSet.decode gm).encode = gm := XFoundation.Fast10.encode_decode gm hg
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; subst h; exact ⟨⟨henc_b, henc_g⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have e1 := CellSet.encode_injective (h1.trans henc_b.symm)
    have e2 := CellSet.encode_injective (h2.trans henc_g.symm)
    rcases x with ⟨_, _, _⟩; simp only at e1 e2 h3; subst e1 e2 h3; rfl

private theorem eq_ofList_eq10 (s : CellSet) (cs : List Cell10) :
    (s == CellSet.ofList cs) = (s.encode == XFoundation.Fast10.cellsMask cs) := by
  have hm := XFoundation.Fast10.encode_ofList cs
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h, hm], fun h => CellSet.encode_injective (h.trans hm.symm)⟩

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

private def shift10 (m fm tm : Nat) : Nat := (m &&& (1023 ^^^ fm)) ||| tm

/-! ## E-DIRECT: the eight rules -/

/-- `own` after the marbles on `frm` go to `to`. -/
def shift (own : CellSet) (frm to : List Cell10) : CellSet :=
  CellSet.ofFunction fun cell => (own.has cell && !frm.contains cell) || to.contains cell

def hasAll (s : CellSet) (cs : List Cell10) : Bool := cs.all s.has

/-- ED1-ED8 on a representative shape `o` of the mover against the other side `y`. -/
def rule (o y : CellSet) : Option CellSet :=
  let is := fun (cs : List Cell10) => o == CellSet.ofList cs
  if is [a,b,c] || is [a,b,d] || is [a,b,g] || is [a,b,h] || is [a,b,i] || is [a,b,j] then
    if o.has h && hasAll y [i,j] then some (shift o [h] [e])
    else if o.has j && hasAll y [h,i] then some (shift o [j] [f])
    else some (shift o [a,b] [e,f])
  else if is [a,d,g] || is [a,d,i] || is [a,g,i] || is [b,d,g] || is [b,d,i] then
    if o.has a then some (shift o [a] [e]) else some (shift o [b] [e])
  else if is [a,c,d] then
    if hasAll y [g,j] then some (shift o [c] [f]) else some (shift o [d] [e])
  else if is [a,c,h] then
    if y == CellSet.ofList [b,g,j] then some (shift o [a] [e]) else some (shift o [h] [e])
  else if is [a,c,i] then
    if y == CellSet.ofList [b,g,j] then some (shift o [i] [f]) else some (shift o [i] [e])
  else if is [a,d,h] then
    if hasAll y [i,j] || y == CellSet.ofList [c,g,i] then some (shift o [h] [e]) else some (shift o [a] [e])
  else if is [a,g,h] then
    if hasAll y [i,j] then some (shift o [h] [e]) else some (shift o [a] [e])
  else if is [a,d,j] then
    if !y.has i then some (shift o [a] [e])
    else if y.has b then some (shift o [a,d] [e,h])
    else some (shift o [j] [f])
  else none

/-- The rule read in every frame that carries the mover's shape to a representative. -/
def targets (own other : CellSet) : List CellSet :=
  Frame4.all.filterMap fun fr =>
    (rule (CellSet.transform fr own) (CellSet.transform fr other)).map (CellSet.transform fr)

/-- The move to `tg` (the mover's marbles afterwards, the other side unmoved) exists and blocks. -/
def ruleBlocks (t : Rules.Position) (tg : CellSet) : Bool :=
  (Rules.successors t).any fun u =>
    RMemory.other u.val == tg && RMemory.own u.val == RMemory.other t.val && blocks u

/-- Some frame applies, and in every frame that applies the rule's move blocks. -/
def ruleHeld (t : Rules.Position) : Bool :=
  let ts := targets (RMemory.own t.val) (RMemory.other t.val)
  !ts.isEmpty && ts.all (ruleBlocks t)

def ruleCheck (x : Board) : Bool :=
  !(kindE x && Rules.liveBoard x) || RMemory.immediate x || (orbits kE).contains x || onLive ruleHeld x

def ruleRow (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn => ruleCheck ⟨bl, gr, tn⟩

private theorem hasAll_eq10 (s : CellSet) (cs : List Cell10) :
    hasAll s cs = (s.encode &&& XFoundation.Fast10.cellsMask cs == XFoundation.Fast10.cellsMask cs) :=
  (XFoundation.Fast10.and_mask_eq_mask s cs).symm

private theorem shift_eq10 (own : CellSet) (frm to : List Cell10) :
    (shift own frm to).encode =
      shift10 own.encode (XFoundation.Fast10.cellsMask frm) (XFoundation.Fast10.cellsMask to) := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold shift10
  by_cases hk : k < 10
  · obtain ⟨cl, rfl⟩ := cell_of_lt hk
    rw [XFoundation.Fast10.testBit_encode]
    unfold shift
    rw [CellSet.has_ofFunction]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      ← XFoundation.Fast10.encode_ofList, XFoundation.Fast10.testBit_encode]
    have h1023 : (1023 : Nat).testBit cl.index = true := by cases cl <;> decide
    rw [h1023]
    have h1 := CellSet.has_ofFunction (fun z => decide (z ∈ frm)) cl
    have h2 := CellSet.has_ofFunction (fun z => decide (z ∈ to)) cl
    simp only [Bool.true_xor]
    change (own.has cl && !decide (cl ∈ frm) || decide (cl ∈ to)) =
      (own.has cl && !(CellSet.ofList frm).has cl || (CellSet.ofList to).has cl)
    rw [show (CellSet.ofList frm).has cl = decide (cl ∈ frm) from h1,
        show (CellSet.ofList to).has cl = decide (cl ∈ to) from h2]
  · have hge : 10 ≤ k := by omega
    have hs := testBit_ge10 (CellSet.encode_lt (shift own frm to)) hge
    have ho := testBit_ge10 (CellSet.encode_lt own) hge
    have ht : (XFoundation.Fast10.cellsMask to).testBit k = false := by
      rw [← XFoundation.Fast10.encode_ofList]
      exact testBit_ge10 (CellSet.encode_lt _) hge
    simp [hs, ho, ht]

private def rule10 (om ym : Nat) : Option Nat :=
  if om == 7 || om == 11 || om == 67 || om == 131 || om == 259 || om == 515 then
    if (om &&& 128 != 0) && (ym &&& 768 == 768) then some (shift10 om 128 16)
    else if (om &&& 512 != 0) && (ym &&& 384 == 384) then some (shift10 om 512 32)
    else some (shift10 om 3 48)
  else if om == 73 || om == 265 || om == 321 || om == 74 || om == 266 then
    if om &&& 1 != 0 then some (shift10 om 1 16) else some (shift10 om 2 16)
  else if om == 13 then
    if ym &&& 576 == 576 then some (shift10 om 4 32) else some (shift10 om 8 16)
  else if om == 133 then
    if ym == 578 then some (shift10 om 1 16) else some (shift10 om 128 16)
  else if om == 261 then
    if ym == 578 then some (shift10 om 256 32) else some (shift10 om 256 16)
  else if om == 137 then
    if (ym &&& 768 == 768) || ym == 324 then some (shift10 om 128 16) else some (shift10 om 1 16)
  else if om == 193 then
    if ym &&& 768 == 768 then some (shift10 om 128 16) else some (shift10 om 1 16)
  else if om == 521 then
    if !(ym &&& 256 != 0) then some (shift10 om 1 16)
    else if ym &&& 2 != 0 then some (shift10 om 9 144)
    else some (shift10 om 512 32)
  else none

private theorem rule_eq10 (o y : CellSet) : (rule o y).map CellSet.encode = rule10 o.encode y.encode := by
  unfold rule rule10
  simp only [eq_ofList_eq10, hasAll_eq10, XFoundation.Fast10.hasCell10_eq]
  have m_eq :
      (XFoundation.Fast10.cellsMask [a,b,c] = 7 ∧ XFoundation.Fast10.cellsMask [a,b,d] = 11 ∧
       XFoundation.Fast10.cellsMask [a,b,g] = 67 ∧ XFoundation.Fast10.cellsMask [a,b,h] = 131 ∧
       XFoundation.Fast10.cellsMask [a,b,i] = 259 ∧ XFoundation.Fast10.cellsMask [a,b,j] = 515 ∧
       XFoundation.Fast10.cellsMask [i,j] = 768 ∧ XFoundation.Fast10.cellsMask [h,i] = 384 ∧
       XFoundation.Fast10.cellsMask [a,d,g] = 73 ∧ XFoundation.Fast10.cellsMask [a,d,i] = 265 ∧
       XFoundation.Fast10.cellsMask [a,g,i] = 321 ∧ XFoundation.Fast10.cellsMask [b,d,g] = 74 ∧
       XFoundation.Fast10.cellsMask [b,d,i] = 266 ∧ XFoundation.Fast10.cellsMask [a,c,d] = 13 ∧
       XFoundation.Fast10.cellsMask [g,j] = 576 ∧ XFoundation.Fast10.cellsMask [a,c,h] = 133 ∧
       XFoundation.Fast10.cellsMask [b,g,j] = 578 ∧ XFoundation.Fast10.cellsMask [a,c,i] = 261 ∧
       XFoundation.Fast10.cellsMask [a,d,h] = 137 ∧ XFoundation.Fast10.cellsMask [c,g,i] = 324 ∧
       XFoundation.Fast10.cellsMask [a,g,h] = 193 ∧ XFoundation.Fast10.cellsMask [a,d,j] = 521 ∧
       XFoundation.Fast10.cellsMask [h] = 128 ∧ XFoundation.Fast10.cellsMask [e] = 16 ∧
       XFoundation.Fast10.cellsMask [j] = 512 ∧ XFoundation.Fast10.cellsMask [f] = 32 ∧
       XFoundation.Fast10.cellsMask [a,b] = 3 ∧ XFoundation.Fast10.cellsMask [e,f] = 48 ∧
       XFoundation.Fast10.cellsMask [a] = 1 ∧ XFoundation.Fast10.cellsMask [b] = 2 ∧
       XFoundation.Fast10.cellsMask [c] = 4 ∧ XFoundation.Fast10.cellsMask [d] = 8 ∧
       XFoundation.Fast10.cellsMask [i] = 256 ∧ XFoundation.Fast10.cellsMask [a,d] = 9 ∧
       XFoundation.Fast10.cellsMask [e,h] = 144) := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,
          s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13⟩ := m_eq
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22]
  have hsh : ∀ (frm to : List Cell10), Option.map CellSet.encode (some (shift o frm to)) =
      some (shift10 o.encode (XFoundation.Fast10.cellsMask frm) (XFoundation.Fast10.cellsMask to)) :=
    fun frm to => by simp only [Option.map_some, shift_eq10]
  have hmap_ite : ∀ (c : Bool) (x y : Option CellSet),
      Option.map CellSet.encode (if c = true then x else y) =
        if c = true then Option.map CellSet.encode x else Option.map CellSet.encode y := by
    intro c x y; cases c <;> rfl
  simp only [XFoundation.Fast10.hasCell10,
      show (1 <<< h.index) = 128 from rfl, show (1 <<< j.index) = 512 from rfl,
      show (1 <<< a.index) = 1 from rfl, show (1 <<< b.index) = 2 from rfl,
      show (1 <<< i.index) = 256 from rfl,
      hmap_ite, hsh, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
      Option.map_none]

private def targets10 (om ym : Nat) : List Nat :=
  Frame4.all.filterMap fun fr =>
    (rule10 (XFoundation.Fast10.transform10 fr om) (XFoundation.Fast10.transform10 fr ym)).map
      (XFoundation.Fast10.transform10 fr)

private theorem targets_eq10 (own other : CellSet) :
    (targets own other).map CellSet.encode = targets10 own.encode other.encode := by
  unfold targets targets10
  rw [List.map_filterMap]
  congr 1; funext fr
  rw [← XFoundation.Fast10.transform_encode, ← XFoundation.Fast10.transform_encode, ← rule_eq10]
  cases rule (CellSet.transform fr own) (CellSet.transform fr other) with
  | none => rfl
  | some s => simp [XFoundation.Fast10.transform_encode]

private def ruleHeld10 (own opp : Nat) : Bool :=
  let ts := targets10 own opp
  !ts.isEmpty && ts.all fun tg =>
    (XFoundation.Fast10.succs10 own opp).any fun p =>
      p.2.2 && p.1 == tg && p.2.1 == opp && blocks10 p.2.1 p.1

private theorem ruleHeld_eq10 (t : Rules.Position) (hl : Rules.liveBoard t.val = true)
    (hni : XFoundation.Fast10.imm10 (Rules.own t.val).encode (Rules.opponent t.val).encode = false) :
    ruleHeld t = ruleHeld10 (Rules.own t.val).encode (Rules.opponent t.val).encode := by
  unfold ruleHeld ruleHeld10
  dsimp only
  rw [rmem_own_eq, rmem_other_eq, ← targets_eq10, List.isEmpty_map, List.all_map]
  congr 1
  apply all_congr_mem; intro tg _
  dsimp only [Function.comp_apply, ruleBlocks]
  apply XFoundation.Fast10.any_successors_eq t hl
  intro u p hp heq1
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local t.val hl) t.val.turn hp
  rw [heq1] at hb
  cases hp22 : p.2.2 with
  | false =>
    exfalso
    have hmem : u ∈ Rules.successors t := (XFoundation.Fast10.fastSucc_iff t hl u).mpr ⟨p, hp, heq1⟩
    have hwin : Rules.winner u = some t.val.turn := by
      change Rules.boardWinner u.val = _; rw [hb.2.2.1, hp22]; rfl
    have hany : (Rules.successors t).any (fun v => Rules.winner v == some t.val.turn) = true :=
      List.any_eq_true.mpr ⟨u, hmem, by simp [hwin]⟩
    have himm := (XFoundation.Fast10.fastWinsInOne_iff t hl).mp hany
    rw [hni] at himm; cases himm
  | true =>
    have hul : Rules.liveBoard u.val = true := by rw [hb.2.1, hp22]
    obtain ⟨huo, huw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    have he1 : (RMemory.other u.val == tg) = (p.1 == tg.encode) := by
      rw [rmem_other_eq, ← huw]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [h], CellSet.encode_injective⟩
    have he2 : (RMemory.own u.val == RMemory.other t.val) = (p.2.1 == (Rules.opponent t.val).encode) := by
      rw [rmem_own_eq, rmem_other_eq, ← huo]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [h], CellSet.encode_injective⟩
    simp only [Bool.true_and, he1, he2, blocks_eq10 u hul, huo, huw]

private def kE10 : List (Nat × Nat × Player) := encodeBoardList (orbits kE)

private def ruleCheck10 (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(kindE10 own opp && XFoundation.Fast10.live10 bm gm) ||
    XFoundation.Fast10.imm10 own opp || kE10.contains (bm, gm, tu) || ruleHeld10 own opp

private theorem ruleCheck_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    ruleCheck ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = ruleCheck10 bm gm tu := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
  have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
    cases tu <;> simp [Rules.own, x, henc_b, henc_g]
  have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
    cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
  have himm : RMemory.immediate x = XFoundation.Fast10.imm10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) := by
    rw [XFoundation.Fast10.immediate_eq, henc_b, henc_g]; cases tu <;> rfl
  unfold ruleCheck ruleCheck10
  rw [kindE_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, himm, hown, hopp,
      contains_encodeBoardList (orbits kE) bm gm tu hb hg]
  unfold onLive
  by_cases hl : Rules.liveBoard x = true
  · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
    rw [dite_eq_left hl]; simp only [hl10]
    cases hi : XFoundation.Fast10.imm10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) with
    | true => simp
    | false =>
      have hni : XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode = false := by
        rw [hown, hopp]; exact hi
      simp only [Bool.or_false]
      have hh := ruleHeld_eq10 (StrongSolution.posOf x hl) hl hni
      congr 1
      change ruleHeld (StrongSolution.posOf x hl) = ruleHeld10 (if tu == .first then bm else gm) (if tu == .first then gm else bm)
      rw [← hown, ← hopp]; exact hh
  · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
    rw [dite_eq_right hl]; simp [hl10]

private def ruleRow10 (bm : Nat) : Bool :=
  XFoundation.Fast10.tripleMasks.all fun gm =>
    ruleCheck10 bm gm .first && ruleCheck10 bm gm .second

private theorem ruleRow_eq10 (bl : CellSet) : ruleRow bl = ruleRow10 bl.encode := by
  unfold ruleRow ruleRow10
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  apply all_congr_mem; intro gm hgm
  change ([Player.first, Player.second].all fun tn => ruleCheck ⟨bl, CellSet.decode gm, tn⟩) = _
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  have h1 := ruleCheck_eq10 bl.encode gm .first (CellSet.encode_lt bl) (XFoundation.Fast10.tripleMasks_lt hgm)
  have h2 := ruleCheck_eq10 bl.encode gm .second (CellSet.encode_lt bl) (XFoundation.Fast10.tripleMasks_lt hgm)
  rw [CellSet.decode_encode] at h1 h2
  rw [h1, h2]

theorem rule_abc : ruleRow (CellSet.ofList [a,b,c]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_hij : ruleRow (CellSet.ofList [h,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_abd : ruleRow (CellSet.ofList [a,b,d]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bcg : ruleRow (CellSet.ofList [b,c,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dhi : ruleRow (CellSet.ofList [d,h,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_gij : ruleRow (CellSet.ofList [g,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_abg : ruleRow (CellSet.ofList [a,b,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bcd : ruleRow (CellSet.ofList [b,c,d]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dij : ruleRow (CellSet.ofList [d,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_ghi : ruleRow (CellSet.ofList [g,h,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_abh : ruleRow (CellSet.ofList [a,b,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_ahi : ruleRow (CellSet.ofList [a,h,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bcj : ruleRow (CellSet.ofList [b,c,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cij : ruleRow (CellSet.ofList [c,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_abi : ruleRow (CellSet.ofList [a,b,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bci : ruleRow (CellSet.ofList [b,c,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bhi : ruleRow (CellSet.ofList [b,h,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bij : ruleRow (CellSet.ofList [b,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_abj : ruleRow (CellSet.ofList [a,b,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_aij : ruleRow (CellSet.ofList [a,i,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bch : ruleRow (CellSet.ofList [b,c,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_chi : ruleRow (CellSet.ofList [c,h,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_acd : ruleRow (CellSet.ofList [a,c,d]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_acg : ruleRow (CellSet.ofList [a,c,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dhj : ruleRow (CellSet.ofList [d,h,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_ghj : ruleRow (CellSet.ofList [g,h,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_ach : ruleRow (CellSet.ofList [a,c,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_acj : ruleRow (CellSet.ofList [a,c,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_ahj : ruleRow (CellSet.ofList [a,h,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_chj : ruleRow (CellSet.ofList [c,h,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_aci : ruleRow (CellSet.ofList [a,c,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bhj : ruleRow (CellSet.ofList [b,h,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_adg : ruleRow (CellSet.ofList [a,d,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cdg : ruleRow (CellSet.ofList [c,d,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dgh : ruleRow (CellSet.ofList [d,g,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dgj : ruleRow (CellSet.ofList [d,g,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_adh : ruleRow (CellSet.ofList [a,d,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cgj : ruleRow (CellSet.ofList [c,g,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_adi : ruleRow (CellSet.ofList [a,d,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bdh : ruleRow (CellSet.ofList [b,d,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bgj : ruleRow (CellSet.ofList [b,g,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cgi : ruleRow (CellSet.ofList [c,g,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_adj : ruleRow (CellSet.ofList [a,d,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_agj : ruleRow (CellSet.ofList [a,g,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cdh : ruleRow (CellSet.ofList [c,d,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cgh : ruleRow (CellSet.ofList [c,g,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_agh : ruleRow (CellSet.ofList [a,g,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cdj : ruleRow (CellSet.ofList [c,d,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_agi : ruleRow (CellSet.ofList [a,g,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bdj : ruleRow (CellSet.ofList [b,d,j]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bgh : ruleRow (CellSet.ofList [b,g,h]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_cdi : ruleRow (CellSet.ofList [c,d,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bdg : ruleRow (CellSet.ofList [b,d,g]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_dgi : ruleRow (CellSet.ofList [d,g,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bdi : ruleRow (CellSet.ofList [b,d,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel
theorem rule_bgi : ruleRow (CellSet.ofList [b,g,i]) = true := by rw [ruleRow_eq10, XFoundation.Fast10.encode_ofList]; decide +kernel

theorem rule_rows : outerTriples.all ruleRow = true := by
  simp only [outerTriples, List.all_cons, List.all_nil, rule_abc, rule_hij, rule_abd, rule_bcg, rule_dhi, rule_gij, rule_abg, rule_bcd, rule_dij, rule_ghi, rule_abh, rule_ahi, rule_bcj, rule_cij, rule_abi, rule_bci, rule_bhi, rule_bij, rule_abj, rule_aij, rule_bch, rule_chi, rule_acd, rule_acg, rule_dhj, rule_ghj, rule_ach, rule_acj, rule_ahj, rule_chj, rule_aci, rule_bhj, rule_adg, rule_cdg, rule_dgh, rule_dgj, rule_adh, rule_cgj, rule_adi, rule_bdh, rule_bgj, rule_cgi, rule_adj, rule_agj, rule_cdh, rule_cgh, rule_agh, rule_cdj, rule_agi, rule_bdj, rule_bgh, rule_cdi, rule_bdg, rule_dgi, rule_bdi, rule_bgi, Bool.and_self]

/-- Every move the rules give, in any frame, puts a marble on e or f. -/
theorem targets_center : outerTriples.all (fun own => XFoundation.triples.all fun other =>
    (targets own other).all fun tg => tg.has e || tg.has f) = true := by
  have heq : ∀ (own other : CellSet),
      (targets own other).all (fun tg => tg.has e || tg.has f) =
      (targets10 own.encode other.encode).all (fun m => m &&& 48 != 0) := by
    intro own other
    rw [← targets_eq10, List.all_map]
    apply all_congr_mem; intro tg _
    dsimp only [Function.comp_apply]
    have h := XFoundation.Fast10.and_mask_ne_zero tg [e, f]
    have hm : XFoundation.Fast10.cellsMask [e, f] = 48 := by decide
    rw [hm] at h; simpa using h.symm
  simp only [heq]
  have htr : outerTriples.all (fun own => XFoundation.triples.all fun other =>
      (targets10 own.encode other.encode).all (fun m => m &&& 48 != 0)) =
      (outerTriples.map CellSet.encode).all (fun om => XFoundation.Fast10.tripleMasks.all fun ym =>
        (targets10 om ym).all (fun m => m &&& 48 != 0)) := by
    rw [List.all_map]; apply all_congr_mem; intro own _
    rw [XFoundation.Fast10.triples_eq_decode, List.all_map]; apply all_congr_mem; intro ym hym
    dsimp only [Function.comp_apply]
    rw [XFoundation.Fast10.encode_decode ym (XFoundation.Fast10.tripleMasks_lt hym)]
  rw [htr]; decide +kernel

theorem rule_held_of {t : Rules.Position} (h : ruleHeld t = true) : held t = true := by
  simp only [ruleHeld, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨ne, all⟩ := h
  obtain ⟨tg, mem⟩ := List.exists_mem_of_ne_nil _ ne
  have one := List.all_eq_true.mp all tg mem
  simp only [ruleBlocks, List.any_eq_true, Bool.and_eq_true] at one
  obtain ⟨u, umem, _, blk⟩ := one
  exact List.any_eq_true.mpr ⟨u, umem, blk⟩

theorem rule_at_board (s : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true) :
    ruleCheck s.val = true := by
  have board := Rules.live_of_no_winner s live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have black := XFoundation.triple_cover s.val.black board.1.2
  have gray := XFoundation.triple_cover s.val.gray board.2
  have none : noCenter s.val.black = true := by
    simp only [kindE, Bool.and_eq_true] at kind
    exact kind.1
  have outer := List.all_eq_true.mp StructuralEDirect.outer_cover _ black
  simp only [none, Bool.not_true, Bool.false_or] at outer
  have row := List.all_eq_true.mp rule_rows _ (List.contains_iff_mem.mp outer)
  simp only [ruleRow] at row
  have cell := List.all_eq_true.mp row _ gray
  rcases s with ⟨⟨bl, gr, tn⟩, _⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at cell
  cases tn
  · exact cell.1
  · exact cell.2

/-- E-DIRECT with the prose's move: outside an immediate exit and K_E, the move of ED1-ED8
blocks, so the E position is not in `L`. -/
theorem e_not_L_rule (t : Rules.Position) (live : Rules.winner t = none) (kind : kindE t.val = true)
    (imm : RMemory.immediate t.val = false) (notK : (orbits kE).contains t.val = false) :
    ruleHeld t = true ∧ L t = false := by
  have row := rule_at_board t live kind
  simp only [ruleCheck, Rules.live_of_no_winner t live, kind, imm, notK, Bool.and_self, Bool.not_true,
    Bool.or_false, Bool.false_or] at row
  have rh := onLive_at t live row
  refine ⟨rh, ?_⟩
  obtain ⟨u, mem, blk⟩ := List.any_eq_true.mp (rule_held_of rh)
  simp only [blocks, Bool.and_eq_true, Bool.not_eq_true'] at blk
  cases l : L t with
  | false => rfl
  | true =>
    exfalso
    rcases lle_cases 6 (by omega) l with zero | every
    · rw [not_lle0 kind] at zero
      cases zero
    · have w := every u mem
      rw [not_W blk.1 (List.all_eq_true.mp blk.2)] at w
      cases w

/-! ## E-DIRECT section 1: seventeen orbits -/

/-- The 17 rows of section 1: a representative and the row as printed. -/
def rows17 : List (CellSet × List CellSet) :=
  [([a,b,c], [[a,b,c],[h,i,j]]), ([a,b,d], [[a,b,d],[b,c,g],[d,h,i],[g,i,j]]),
   ([a,b,g], [[a,b,g],[b,c,d],[d,i,j],[g,h,i]]), ([a,b,h], [[a,b,h],[a,h,i],[b,c,j],[c,i,j]]),
   ([a,b,i], [[a,b,i],[b,c,i],[b,h,i],[b,i,j]]), ([a,b,j], [[a,b,j],[a,i,j],[b,c,h],[c,h,i]]),
   ([a,c,d], [[a,c,d],[a,c,g],[d,h,j],[g,h,j]]), ([a,c,h], [[a,c,h],[a,c,j],[a,h,j],[c,h,j]]),
   ([a,c,i], [[a,c,i],[b,h,j]]), ([a,d,g], [[a,d,g],[c,d,g],[d,g,h],[d,g,j]]),
   ([a,d,h], [[a,d,h],[c,g,j]]), ([a,d,i], [[a,d,i],[b,d,h],[b,g,j],[c,g,i]]),
   ([a,d,j], [[a,d,j],[a,g,j],[c,d,h],[c,g,h]]), ([a,g,h], [[a,g,h],[c,d,j]]),
   ([a,g,i], [[a,g,i],[b,d,j],[b,g,h],[c,d,i]]), ([b,d,g], [[b,d,g],[d,g,i]]),
   ([b,d,i], [[b,d,i],[b,g,i]])].map fun (r, row) => (CellSet.ofList r, row.map CellSet.ofList)

/-- Each row is the orbit of its representative under the four frames; together the rows are
the 56 outer triples, each once. -/
theorem seventeen :
    (rows17.all fun (r, row) => (row.all fun x => Frame4.all.any fun fr => CellSet.transform fr r == x) &&
      (Frame4.all.all fun fr => row.contains (CellSet.transform fr r))) &&
    ((rows17.flatMap (·.2)).length == 56) && (rows17.flatMap (·.2)).Nodup &&
    ((rows17.flatMap (·.2)).all fun x => outerTriples.contains x) &&
    (outerTriples.all fun x => (rows17.flatMap (·.2)).contains x) = true := by decide +kernel

/-! ## E-DIRECT section 3: lemma EF in general -/

/-- Black has a, b, Gray c, and d is occupied. -/
def efShape (x : Board) : Bool :=
  x.black.has a && x.black.has b && x.gray.has c && (x.black.has d || x.gray.has d)

/-- A Black move inside E onto such an arrival had a, b against c before. -/
def efGeneral (x : Board) : Bool :=
  !(kindE x && Rules.liveBoard x && x.turn == .first) ||
    onLive (fun s => (Rules.successors s).all fun t => !(kindE t.val && efShape t.val) || efShape' s.val) x
where efShape' (y : Board) : Bool := y.black.has a && y.black.has b && y.gray.has c

private def efGeneral10 (bm gm : Nat) (tu : Player) : Bool :=
  !(kindE10 bm gm && XFoundation.Fast10.live10 bm gm && tu == .first) ||
    (XFoundation.Fast10.succs10 bm gm).all fun p =>
      !(kindE10 p.2.1 p.1 && (p.1 &&& 3 == 3) && (p.2.1 &&& 4 != 0) && ((p.1 ||| p.2.1) &&& 8 != 0)) ||
        ((bm &&& 3 == 3) && (gm &&& 4 != 0))

private theorem efGeneral_eq10_aux (x : Board) (bm gm : Nat) (tu : Player)
    (henc_b : x.black.encode = bm) (henc_g : x.gray.encode = gm) (ht : x.turn = tu) :
    efGeneral x = efGeneral10 bm gm tu := by
  have hshape' : efGeneral.efShape' x = ((bm &&& 3 == 3) && (gm &&& 4 != 0)) := by
    unfold efGeneral.efShape'
    have h1 := XFoundation.Fast10.and_mask_eq_mask x.black [a, b]
    have hm1 : XFoundation.Fast10.cellsMask [a, b] = 3 := by decide
    rw [hm1] at h1; simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
    rw [← h1, XFoundation.Fast10.hasCell10_eq x.gray c, henc_b, henc_g]; rfl
  unfold efGeneral efGeneral10
  cases tu with
  | second =>
    have hneq : (Player.second == Player.first) = false := rfl
    simp only [ht, hneq, Bool.and_false, Bool.not_false, Bool.true_or]
  | first =>
    have hown : (Rules.own x).encode = bm := by simp [Rules.own, ht, henc_b]
    have hopp : (Rules.opponent x).encode = gm := by simp [Rules.opponent, ht, henc_g]
    rw [kindE_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, hown, hopp, ht]
    unfold onLive
    by_cases hl : Rules.liveBoard x = true
    · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
        rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
      rw [dite_eq_left hl]
      simp only [hl10, beq_self_eq_true, Bool.and_true]
      congr 1
      change (Rules.successors (StrongSolution.posOf x hl)).all _ = _
      rw [← hown, ← hopp]
      apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x hl) hl
      intro t p hp heq1
      have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local x hl) x.turn hp
      dsimp only [StrongSolution.posOf] at heq1
      rw [heq1, ht] at hbd
      simp only [Player.other, beq_self_eq_true, ↓reduceIte] at hbd
      have ht_tu : t.val.turn = .second := hbd.2.2.2.1
      have ht_b : t.val.black.encode = p.1 := hbd.2.2.2.2.1
      have ht_g : t.val.gray.encode = p.2.1 := hbd.2.2.2.2.2
      have hkE : kindE t.val = kindE10 p.2.1 p.1 := by
        rw [kindE_eq10]; simp [Rules.own, Rules.opponent, ht_tu, ht_b, ht_g]
      have hef : efShape t.val = ((p.1 &&& 3 == 3) && (p.2.1 &&& 4 != 0) && ((p.1 ||| p.2.1) &&& 8 != 0)) := by
        unfold efShape
        have h1 := XFoundation.Fast10.and_mask_eq_mask t.val.black [a, b]
        have hm1 : XFoundation.Fast10.cellsMask [a, b] = 3 := by decide
        rw [hm1] at h1; simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
        rw [← h1, XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10_eq, ht_b, ht_g]
        have hor : ((p.1 &&& 8 != 0) || (p.2.1 &&& 8 != 0)) = ((p.1 ||| p.2.1) &&& 8 != 0) := by
          have hbit : ∀ n : Nat, (n &&& 8 != 0) = n.testBit 3 := fun n => by
            have heq : n &&& 8 = if n.testBit 3 then 8 else 0 := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and]
              by_cases hk : k = 3
              · subst hk; cases n.testBit 3 <;> simp
              · have h8 : (8 : Nat).testBit k = false := match k with
                  | 0 => by decide
                  | 1 => by decide
                  | 2 => by decide
                  | 3 => absurd rfl hk
                  | k + 4 => Nat.testBit_lt_two_pow
                      (Nat.lt_of_lt_of_le (by decide : 8 < 16) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 4 k)))
                cases n.testBit 3 <;> simp [h8]
            rw [heq]; cases n.testBit 3 <;> rfl
          rw [hbit p.1, hbit p.2.1, hbit (p.1 ||| p.2.1), Nat.testBit_or]
        simp only [XFoundation.Fast10.hasCell10,
          show (1 <<< c.index) = 4 from rfl, show (1 <<< d.index) = 8 from rfl, Bool.and_assoc]
        rw [hor]
      dsimp only [StrongSolution.posOf]
      rw [hkE, hef, hshape', hown, hopp]
      simp only [Bool.and_assoc]
    · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
        rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
      simp [hl10]

private theorem efGeneral_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    efGeneral ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = efGeneral10 bm gm tu :=
  efGeneral_eq10_aux ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ bm gm tu
    (XFoundation.Fast10.encode_decode bm hb) (XFoundation.Fast10.encode_decode gm hg) rfl

theorem ef_general_0 : partB 0 efGeneral = true := by rw [partB_eq10 0 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_1 : partB 1 efGeneral = true := by rw [partB_eq10 1 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_2 : partB 2 efGeneral = true := by rw [partB_eq10 2 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_3 : partB 3 efGeneral = true := by rw [partB_eq10 3 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_4 : partB 4 efGeneral = true := by rw [partB_eq10 4 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_5 : partB 5 efGeneral = true := by rw [partB_eq10 5 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_6 : partB 6 efGeneral = true := by rw [partB_eq10 6 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_7 : partB 7 efGeneral = true := by rw [partB_eq10 7 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_8 : partB 8 efGeneral = true := by rw [partB_eq10 8 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general_9 : partB 9 efGeneral = true := by rw [partB_eq10 9 efGeneral efGeneral10 efGeneral_eq10]; decide +kernel
theorem ef_general : everyBoard efGeneral = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact ef_general_0
  | 1, _ => exact ef_general_1
  | 2, _ => exact ef_general_2
  | 3, _ => exact ef_general_3
  | 4, _ => exact ef_general_4
  | 5, _ => exact ef_general_5
  | 6, _ => exact ef_general_6
  | 7, _ => exact ef_general_7
  | 8, _ => exact ef_general_8
  | 9, _ => exact ef_general_9

/-! ## DN-S -/

inductive Reason | eject | center | f70
  deriving DecidableEq

/-- One row of DN-S: predecessor (Gray to move), arrival, reason and the mover's marbles after
the witness move. -/
structure Row where
  pred : Board
  arr : Board
  reason : Reason
  witness : CellSet

def dnsRows : List Row :=
  [⟨board [a,e,h] [b,c,f] .second, board [a,e,h] [c,f,j] .first, .eject, CellSet.ofList [a,b,f]⟩,
   ⟨board [a,e,h] [b,f,j] .second, board [a,e,h] [c,f,j] .first, .f70, CellSet.ofList [c,f,j]⟩,
   ⟨board [a,e,h] [c,f,g] .second, board [a,e,h] [c,f,j] .first, .center, CellSet.ofList [c,e,f]⟩,
   ⟨board [a,e,h] [c,f,i] .second, board [a,e,h] [c,f,j] .first, .f70, CellSet.ofList [c,f,j]⟩,
   ⟨board [a,e,h] [f,g,j] .second, board [a,e,h] [c,f,j] .first, .center, CellSet.ofList [e,f,j]⟩,
   ⟨board [a,e,h] [f,i,j] .second, board [a,e,h] [c,f,j] .first, .eject, CellSet.ofList [f,h,i]⟩,
   ⟨board [a,c,e] [b,f,g] .second, board [a,c,e] [f,g,j] .first, .center, CellSet.ofList [b,e,f]⟩,
   ⟨board [a,c,e] [f,g,i] .second, board [a,c,e] [f,g,j] .first, .eject, CellSet.ofList [c,f,g]⟩,
   ⟨board [a,f,h] [c,d,e] .second, board [a,f,h] [d,e,g] .first, .center, CellSet.ofList [c,e,f]⟩,
   ⟨board [a,f,h] [d,e,j] .second, board [a,f,h] [d,e,g] .first, .center, CellSet.ofList [e,f,j]⟩]

def img (fr : Frame4) (sw : Bool) (x : Board) : Board :=
  let y := transform fr x
  if sw then y.swapColors else y

/-- The images of the ten rows' moves under the four frames and the color swap. -/
def pairs : List (Board × Board) :=
  dnsRows.flatMap fun r => Frame4.all.flatMap fun fr => [false, true].map fun sw =>
    (img fr sw r.pred, img fr sw r.arr)

/-- The row's move exists, and its witness move wins as the reason says: it ejects, it is a safe
entry, or (F70) it reaches a copy of a deep loss from a copy of F70. -/
def rowOk (r : Row) : Bool :=
  onLive (fun s => (Rules.successors s).any (fun u => u.val == r.arr) &&
    (Rules.successors s).any fun u => RMemory.other u.val == r.witness &&
      match r.reason with
      | .eject => Rules.winner u == some s.val.turn
      | .center => StructuralChapter.safeEntry u
      | .f70 => (orbits deepLosses).contains u.val && (orbit deepWinS).contains r.pred) r.pred

private def deepLosses10 : List (Nat × Nat × Player) := encodeBoardList (orbits deepLosses)
private def deepWinS10 : List (Nat × Nat × Player) := encodeBoardList (orbit deepWinS)

private def rowOk10 (r : Row) : Bool :=
  XFoundation.Fast10.live10 r.pred.black.encode r.pred.gray.encode &&
  let own := (Rules.own r.pred).encode
  let opp := (Rules.opponent r.pred).encode
  let ss := XFoundation.Fast10.succs10 own opp
  ss.any (fun p => XFoundation.Fast10.decodeNext r.pred.turn p == r.arr) &&
  ss.any (fun p => p.1 == r.witness.encode &&
    match r.reason with
    | .eject => !p.2.2
    | .center => p.2.2 && safeArrival10 p.2.1 p.1
    | .f70 =>
      let u := XFoundation.Fast10.decodeNext r.pred.turn p
      deepLosses10.contains (u.black.encode, u.gray.encode, u.turn) &&
        deepWinS10.contains (r.pred.black.encode, r.pred.gray.encode, r.pred.turn))

theorem rows_ok : dnsRows.all rowOk = true := by
  have hrow : ∀ r : Row, rowOk r = rowOk10 r := by
    intro r; unfold rowOk rowOk10 onLive
    by_cases h : Rules.liveBoard r.pred = true
    · have h10 : XFoundation.Fast10.live10 r.pred.black.encode r.pred.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      congr 1
      · exact XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf r.pred h) h
          (fun u => u == r.arr) (fun p => XFoundation.Fast10.decodeNext r.pred.turn p == r.arr) (fun _ _ => rfl)
      · apply XFoundation.Fast10.any_successors_eq (StrongSolution.posOf r.pred h) h
        intro u p hp heq1
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
          (live10_own_opp_local r.pred h) r.pred.turn hp
        dsimp only [StrongSolution.posOf] at heq1
        rw [heq1] at hb
        obtain ⟨huo, huw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        have hew : (RMemory.other u.val == r.witness) = (p.1 == r.witness.encode) := by
          rw [rmem_other_eq, ← huw]
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          exact ⟨fun he => by rw [he], CellSet.encode_injective⟩
        rw [hew]; congr 1
        cases r.reason with
        | eject =>
          change (Rules.boardWinner u.val == some r.pred.turn) = _
          rw [hb.2.2.1]; cases p.2.2 <;> simp
        | center =>
          unfold StructuralChapter.safeEntry
          change (Rules.boardWinner u.val == none && safeArrival u.val) = _
          rw [hb.2.2.1]
          cases hp22 : p.2.2 with
          | false => simp
          | true =>
            simp [safeArrival_eq10, huo, huw]
        | f70 =>
          have h1 : (orbits deepLosses).contains u.val =
              deepLosses10.contains (u.val.black.encode, u.val.gray.encode, u.val.turn) := by
            have hh := contains_encodeBoardList (orbits deepLosses) u.val.black.encode u.val.gray.encode u.val.turn
              (CellSet.encode_lt _) (CellSet.encode_lt _)
            rw [CellSet.decode_encode, CellSet.decode_encode] at hh; exact hh
          have h2 : (orbit deepWinS).contains r.pred =
              deepWinS10.contains (r.pred.black.encode, r.pred.gray.encode, r.pred.turn) := by
            have hh := contains_encodeBoardList (orbit deepWinS) r.pred.black.encode r.pred.gray.encode r.pred.turn
              (CellSet.encode_lt _) (CellSet.encode_lt _)
            rw [CellSet.decode_encode, CellSet.decode_encode] at hh; exact hh
          rw [h1, h2, heq1]
    · have h10 : XFoundation.Fast10.live10 r.pred.black.encode r.pred.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : rowOk = rowOk10 := funext hrow
  rw [hfun]; decide +kernel

/-- Every image is a legal S move into a copy of a deep loss. -/
theorem pairs_legal : pairs.all (fun (p, t) => kindS p && (orbits deepLosses).contains t &&
    onLive (fun s => (Rules.successors s).any fun u => u.val == t) p) = true := by
  have heq : ∀ (pt : Board × Board),
      onLive (fun s => (Rules.successors s).any fun u => u.val == pt.2) pt.1 =
      (XFoundation.Fast10.live10 pt.1.black.encode pt.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own pt.1).encode (Rules.opponent pt.1).encode).any fun q =>
          XFoundation.Fast10.decodeNext pt.1.turn q == pt.2) := by
    intro pt; unfold onLive
    by_cases h : Rules.liveBoard pt.1 = true
    · have h10 : XFoundation.Fast10.live10 pt.1.black.encode pt.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      exact XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf pt.1 h) h
        (fun u => u == pt.2) (fun q => XFoundation.Fast10.decodeNext pt.1.turn q == pt.2) (fun _ _ => rfl)
    · have h10 : XFoundation.Fast10.live10 pt.1.black.encode pt.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : (fun pt : Board × Board =>
      onLive (fun s => (Rules.successors s).any fun u => u.val == pt.2) pt.1) =
    (fun pt => XFoundation.Fast10.live10 pt.1.black.encode pt.1.gray.encode &&
      (XFoundation.Fast10.succs10 (Rules.own pt.1).encode (Rules.opponent pt.1).encode).any fun q =>
        XFoundation.Fast10.decodeNext pt.1.turn q == pt.2) := funext heq
  simp only [show ∀ (a b : Board), onLive (fun s => (Rules.successors s).any fun u => u.val == b) a =
      (XFoundation.Fast10.live10 a.black.encode a.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own a).encode (Rules.opponent a).encode).any fun q =>
          XFoundation.Fast10.decodeNext a.turn q == b) from fun a b => heq (a, b)]
  decide +kernel

/-- Every move from S into a copy of a deep loss is one of the images. -/
def complete (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) ||
    onLive (fun s => (Rules.successors s).all fun t => !(orbits deepLosses).contains t.val || pairs.contains (s.val, t.val)) x

/-- A live move from S that moves the opponent's marbles reaches A; so a move from S to S leaves
the opponent in place. -/
def quiet (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) ||
    onLive (fun s => (Rules.successors s).all fun t => Rules.winner t != none ||
      RMemory.own t.val == RMemory.other s.val || kindA t.val) x

private def pairs10 : List (Nat × Nat × Player × Nat × Nat × Player) :=
  pairs.map fun (p, t) => (p.black.encode, p.gray.encode, p.turn, t.black.encode, t.gray.encode, t.turn)

private theorem contains_pairs10 (bm gm : Nat) (tu : Player) (b' g' : Nat) (tu' : Player)
    (hb : bm < 1024) (hg : gm < 1024) (hb' : b' < 1024) (hg' : g' < 1024) :
    pairs.contains (⟨CellSet.decode bm, CellSet.decode gm, tu⟩, ⟨CellSet.decode b', CellSet.decode g', tu'⟩) =
      pairs10.contains (bm, gm, tu, b', g', tu') := by
  let p : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  let t : Board := ⟨CellSet.decode b', CellSet.decode g', tu'⟩
  have h1 := XFoundation.Fast10.encode_decode bm hb
  have h2 := XFoundation.Fast10.encode_decode gm hg
  have h3 := XFoundation.Fast10.encode_decode b' hb'
  have h4 := XFoundation.Fast10.encode_decode g' hg'
  apply Bool.eq_iff_iff.mpr
  simp only [pairs10, List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨(p, t), h, by simp [p, t, h1, h2, h3, h4]⟩
  · rintro ⟨⟨p0, t0⟩, hmem, hmk⟩
    simp only [Prod.mk.injEq] at hmk
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hmk
    have ep1 := CellSet.encode_injective (e1.trans h1.symm)
    have ep2 := CellSet.encode_injective (e2.trans h2.symm)
    have et1 := CellSet.encode_injective (e4.trans h3.symm)
    have et2 := CellSet.encode_injective (e5.trans h4.symm)
    rcases p0 with ⟨_, _, _⟩; rcases t0 with ⟨_, _, _⟩
    dsimp [p, t] at ep1 ep2 e3 et1 et2 e6 ⊢; subst ep1 ep2 e3 et1 et2 e6; exact hmem

private def completeBlk10 (k : Nat) : Bool :=
  let dl := deepLosses10
  let ps := pairs10
  ((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).all fun bm =>
    XFoundation.Fast10.tripleMasks.all fun gm =>
      let f := fun (tu : Player) =>
        let own := if tu == .first then bm else gm
        let opp := if tu == .first then gm else bm
        !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
          (XFoundation.Fast10.succs10 own opp).all fun q =>
            let b' := if tu == .first then q.1 else q.2.1
            let g' := if tu == .first then q.2.1 else q.1
            !dl.contains (b', g', tu.other) || ps.contains (bm, gm, tu, b', g', tu.other)
      f .first && f .second

private theorem complete_part_eq (k : Nat) : partB k complete = completeBlk10 k := by
  have h := partB_eq10 k complete (fun bm gm tu =>
    let own := if tu == .first then bm else gm
    let opp := if tu == .first then gm else bm
    !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
      (XFoundation.Fast10.succs10 own opp).all fun q =>
        let b' := if tu == .first then q.1 else q.2.1
        let g' := if tu == .first then q.2.1 else q.1
        !deepLosses10.contains (b', g', tu.other) || pairs10.contains (bm, gm, tu, b', g', tu.other))
    (by
      intro bm gm tu hb hg
      let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
      have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
      have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
      have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
        cases tu <;> simp [Rules.own, x, henc_b, henc_g]
      have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
        cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
      unfold complete
      rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, hown, hopp]
      unfold onLive
      by_cases hl : Rules.liveBoard x = true
      · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
          rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
        rw [dite_eq_left hl]; simp only [hl10]
        congr 1
        rw [← hown, ← hopp]
        apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x hl) hl
        intro t q hq heq1
        have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
          (live10_own_opp_local x hl) x.turn hq
        dsimp only [StrongSolution.posOf] at heq1
        rw [heq1] at hbd
        have ht_tu : t.val.turn = tu.other := hbd.2.2.2.1
        have ht_b : t.val.black.encode = if tu == .first then q.1 else q.2.1 := by
          simpa [x] using hbd.2.2.2.2.1
        have ht_g : t.val.gray.encode = if tu == .first then q.2.1 else q.1 := by
          simpa [x] using hbd.2.2.2.2.2
        have hdl : (orbits deepLosses).contains t.val =
            deepLosses10.contains (t.val.black.encode, t.val.gray.encode, t.val.turn) := by
          have hh := contains_encodeBoardList (orbits deepLosses) t.val.black.encode t.val.gray.encode t.val.turn
            (CellSet.encode_lt _) (CellSet.encode_lt _)
          rw [CellSet.decode_encode, CellSet.decode_encode] at hh; exact hh
        have hps : pairs.contains (x, t.val) =
            pairs10.contains (bm, gm, tu, t.val.black.encode, t.val.gray.encode, t.val.turn) := by
          have hh := contains_pairs10 bm gm tu t.val.black.encode t.val.gray.encode t.val.turn
            hb hg (CellSet.encode_lt _) (CellSet.encode_lt _)
          rw [CellSet.decode_encode, CellSet.decode_encode] at hh; exact hh
        dsimp only [StrongSolution.posOf]
        rw [hdl, hps, ht_b, ht_g, ht_tu]
      · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
          rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
        simp [hl10])
  exact h

theorem complete_all_0 : partB 0 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_1 : partB 1 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_2 : partB 2 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_3 : partB 3 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_4 : partB 4 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_5 : partB 5 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_6 : partB 6 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_7 : partB 7 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_8 : partB 8 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all_9 : partB 9 complete = true := by rw [complete_part_eq]; decide +kernel
theorem complete_all : everyBoard complete = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact complete_all_0
  | 1, _ => exact complete_all_1
  | 2, _ => exact complete_all_2
  | 3, _ => exact complete_all_3
  | 4, _ => exact complete_all_4
  | 5, _ => exact complete_all_5
  | 6, _ => exact complete_all_6
  | 7, _ => exact complete_all_7
  | 8, _ => exact complete_all_8
  | 9, _ => exact complete_all_9

private def quiet10 (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
    (XFoundation.Fast10.succs10 own opp).all fun p =>
      !p.2.2 || p.2.1 == opp || kindA10 p.2.1 p.1

private theorem quiet_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    quiet ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = quiet10 bm gm tu := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
  have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
    cases tu <;> simp [Rules.own, x, henc_b, henc_g]
  have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
    cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
  unfold quiet quiet10
  rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, hown, hopp]
  unfold onLive
  by_cases hl : Rules.liveBoard x = true
  · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
    rw [dite_eq_left hl]; simp only [hl10]
    congr 1; rw [← hown, ← hopp]
    apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x hl) hl
    intro t p hp heq1
    have hbd := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp_local x hl) x.turn hp
    dsimp only [StrongSolution.posOf] at heq1
    rw [heq1] at hbd
    change (Rules.boardWinner t.val != none || RMemory.own t.val == RMemory.other x || kindA t.val) = _
    rw [hbd.2.2.1]
    cases hp22 : p.2.2 with
    | false => simp
    | true =>
      obtain ⟨hto, htw⟩ := own_opp_of_dnb hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
      have heq_o : (RMemory.own t.val == RMemory.other x) = (p.2.1 == (Rules.opponent x).encode) := by
        rw [rmem_own_eq, rmem_other_eq, ← hto]
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        exact ⟨fun he => by rw [he], CellSet.encode_injective⟩
      simp only [↓reduceIte, bne_self_eq_false, Bool.false_or, Bool.not_true, heq_o, kindA_eq10, hto, htw]
  · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
    simp [hl10]

theorem quiet_all_0 : partB 0 quiet = true := by rw [partB_eq10 0 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_1 : partB 1 quiet = true := by rw [partB_eq10 1 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_2 : partB 2 quiet = true := by rw [partB_eq10 2 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_3 : partB 3 quiet = true := by rw [partB_eq10 3 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_4 : partB 4 quiet = true := by rw [partB_eq10 4 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_5 : partB 5 quiet = true := by rw [partB_eq10 5 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_6 : partB 6 quiet = true := by rw [partB_eq10 6 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_7 : partB 7 quiet = true := by rw [partB_eq10 7 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_8 : partB 8 quiet = true := by rw [partB_eq10 8 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all_9 : partB 9 quiet = true := by rw [partB_eq10 9 quiet quiet10 quiet_eq10]; decide +kernel
theorem quiet_all : everyBoard quiet = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact quiet_all_0
  | 1, _ => exact quiet_all_1
  | 2, _ => exact quiet_all_2
  | 3, _ => exact quiet_all_3
  | 4, _ => exact quiet_all_4
  | 5, _ => exact quiet_all_5
  | 6, _ => exact quiet_all_6
  | 7, _ => exact quiet_all_7
  | 8, _ => exact quiet_all_8
  | 9, _ => exact quiet_all_9

/-! ## S-CURRENT section 2: two victims -/

/-- The victims the side not to move could eject at once. -/
def damage (x : Board) : List Cell10 :=
  ((RMemory.ejectionPairs.filter fun (pair, v) => RMemory.hasAll (RMemory.other x) pair && (RMemory.own x).has v).map
    (·.2)).eraseDups

/-- SI1-SI6, Black to move. -/
def doubles : List Board :=
  [board [c,f,i] [a,b,e] .first, board [c,f,h] [a,b,e] .first, board [f,h,i] [a,b,e] .first,
   board [c,e,j] [a,b,f] .first, board [a,f,h] [b,e,i] .first, board [b,f,i] [a,e,h] .first]

private def damage10 (own opp : Nat) : Nat :=
  ((RMemory.ejectionPairs.filter fun (pair, v) =>
    (opp &&& XFoundation.Fast10.cellsMask pair == XFoundation.Fast10.cellsMask pair) &&
      (own &&& (1 <<< v.index) != 0)).map (·.2)).eraseDups.length

private theorem damage_length_eq10 (x : Board) :
    (damage x).length = damage10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold damage damage10
  have h : (RMemory.ejectionPairs.filter fun (pair, v) => RMemory.hasAll (RMemory.other x) pair && (RMemory.own x).has v) =
      (RMemory.ejectionPairs.filter fun (pair, v) =>
        ((Rules.opponent x).encode &&& XFoundation.Fast10.cellsMask pair == XFoundation.Fast10.cellsMask pair) &&
          ((Rules.own x).encode &&& (1 <<< v.index) != 0)) := by
    apply List.filter_congr; rintro ⟨pair, v⟩ _
    dsimp only
    rw [rmem_other_eq, rmem_own_eq, XFoundation.Fast10.hasCell10_eq]
    congr 1
    exact (XFoundation.Fast10.and_mask_eq_mask (Rules.opponent x) pair).symm
  rw [h]

/-- Each of the six forms is a live S board without an exit of Black, with two victims or more. -/
theorem doubles_ok : doubles.all (fun x => kindS x && Rules.liveBoard x && !RMemory.immediate x &&
    decide (2 ≤ (damage x).length)) = true := by
  have h : ∀ x : Board,
      (kindS x && Rules.liveBoard x && !RMemory.immediate x && decide (2 ≤ (damage x).length)) =
      (kindS10 (Rules.own x).encode (Rules.opponent x).encode &&
        XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode &&
        decide (2 ≤ damage10 (Rules.own x).encode (Rules.opponent x).encode)) := by
    intro x
    have himm : RMemory.immediate x = XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode := by
      rw [XFoundation.Fast10.immediate_eq]; rcases x with ⟨_, _, tu⟩; cases tu <;> rfl
    rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, himm, damage_length_eq10]
  simp only [h]; decide +kernel

def doubleCheck (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) || RMemory.immediate x || decide ((damage x).length < 2) ||
    ((orbits doubles).contains x && onLive StructuralChapter.concession x)

private def doubles10 : List (Nat × Nat × Player) := encodeBoardList (orbits doubles)

private def doubleBlk10 (k : Nat) : Bool :=
  let ds := doubles10
  ((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).all fun bm =>
    XFoundation.Fast10.tripleMasks.all fun gm =>
      let f := fun (tu : Player) =>
        let own := if tu == .first then bm else gm
        let opp := if tu == .first then gm else bm
        !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
          XFoundation.Fast10.imm10 own opp ||
          decide (damage10 own opp < 2) ||
          (ds.contains (bm, gm, tu) && concession10 own opp)
      f .first && f .second

private theorem double_part_eq (k : Nat) : partB k doubleCheck = doubleBlk10 k :=
  partB_eq10 k doubleCheck (fun bm gm tu =>
    let own := if tu == .first then bm else gm
    let opp := if tu == .first then gm else bm
    !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) ||
      XFoundation.Fast10.imm10 own opp ||
      decide (damage10 own opp < 2) ||
      (doubles10.contains (bm, gm, tu) && concession10 own opp))
    (by
      intro bm gm tu hb hg
      let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
      have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
      have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
      have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
        cases tu <;> simp [Rules.own, x, henc_b, henc_g]
      have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
        cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
      have himm : RMemory.immediate x = XFoundation.Fast10.imm10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) := by
        rw [XFoundation.Fast10.immediate_eq, henc_b, henc_g]; cases tu <;> rfl
      unfold doubleCheck
      rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, himm, damage_length_eq10,
          hown, hopp, contains_encodeBoardList (orbits doubles) bm gm tu hb hg]
      unfold onLive
      by_cases hl : Rules.liveBoard x = true
      · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
          rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
        rw [dite_eq_left hl]
        simp only [hl10]
        congr 1; congr 1
        rw [concession_eq10 (StrongSolution.posOf x hl) hl]
        change concession10 (Rules.own x).encode (Rules.opponent x).encode = _
        rw [hown, hopp]
      · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
          rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
        simp [hl10])

theorem double_all_0 : partB 0 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_1 : partB 1 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_2 : partB 2 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_3 : partB 3 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_4 : partB 4 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_5 : partB 5 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_6 : partB 6 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_7 : partB 7 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_8 : partB 8 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all_9 : partB 9 doubleCheck = true := by rw [double_part_eq]; decide +kernel
theorem double_all : everyBoard doubleCheck = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact double_all_0
  | 1, _ => exact double_all_1
  | 2, _ => exact double_all_2
  | 3, _ => exact double_all_3
  | 4, _ => exact double_all_4
  | 5, _ => exact double_all_5
  | 6, _ => exact double_all_6
  | 7, _ => exact double_all_7
  | 8, _ => exact double_all_8
  | 9, _ => exact double_all_9

/-! ## S-CURRENT section 3: the quiet push and the thirty cells -/

/-- The side to move has a quiet push onto both centers. -/
def pushes (s : Rules.Position) : Bool :=
  (Rules.successors s).any fun u => Rules.winner u == none && RMemory.bothCenters (RMemory.other u.val) &&
    RMemory.own u.val != RMemory.other s.val

/-- Up to a frame: the side to move e, the other f, g and one of a, b, c, and d empty. -/
def normal (x : Board) : Bool :=
  Frame4.all.any fun fr =>
    let t := transform fr x
    (RMemory.own t).has e && (RMemory.other t).has f && (RMemory.other t).has g &&
      !(RMemory.own t).has d && !(RMemory.other t).has d &&
      ((RMemory.other t).has a || (RMemory.other t).has b || (RMemory.other t).has c)

/-- If the side not to move could push onto both centers, the board has the normal form. -/
def pushCheck (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) ||
    (let y : Board := ⟨x.black, x.gray, x.turn.other⟩
     !Rules.liveBoard y || !onLive pushes y || normal x)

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
    have hne : (RMemory.own u.val != RMemory.other s.val) = (p.2.1 != (Rules.opponent s.val).encode) := by
      rw [rmem_own_eq, rmem_other_eq, ← huo]
      apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
      exact ⟨fun h he => h (CellSet.encode_injective he), fun h he => h (by rw [he])⟩
    rw [hne, rmem_other_eq, XFoundation.Fast10.bothCenters_eq, huw]
    simp only [↓reduceIte, beq_self_eq_true, Bool.true_and]

private def normal10 (own opp : Nat) : Bool :=
  Frame4.all.any fun fr =>
    let ot := XFoundation.Fast10.transform10 fr own
    let wt := XFoundation.Fast10.transform10 fr opp
    (ot &&& 16 != 0) && (wt &&& 32 != 0) && (wt &&& 64 != 0) &&
      (ot &&& 8 == 0) && (wt &&& 8 == 0) && (wt &&& 7 != 0)

private theorem normal_eq10 (x : Board) :
    normal x = normal10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold normal normal10
  apply List.any_congr rfl; intro fr
  have h1 : (RMemory.own (transform fr x)).encode = XFoundation.Fast10.transform10 fr (Rules.own x).encode := by
    rw [rmem_own_eq]; rcases x with ⟨_, _, tu⟩
    cases tu <;> simp [Rules.own, transform, XFoundation.Fast10.transform_encode]
  have h2 : (RMemory.other (transform fr x)).encode = XFoundation.Fast10.transform10 fr (Rules.opponent x).encode := by
    rw [rmem_other_eq]; rcases x with ⟨_, _, tu⟩
    cases tu <;> simp [Rules.opponent, transform, XFoundation.Fast10.transform_encode]
  have h7 := XFoundation.Fast10.and_mask_ne_zero (RMemory.other (transform fr x)) [a, b, c]
  have hm7 : XFoundation.Fast10.cellsMask [a, b, c] = 7 := by decide
  rw [hm7] at h7
  simp only [List.any_cons, List.any_nil, Bool.or_false] at h7
  have hne : ∀ (s : CellSet) (z : Cell10), (!s.has z) = (s.encode &&& (1 <<< z.index) == 0) := by
    intro s z; rw [XFoundation.Fast10.hasCell10_eq]; unfold XFoundation.Fast10.hasCell10
    cases h : (s.encode &&& (1 <<< z.index) == 0) <;> simp [bne, h]
  dsimp only
  rw [XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10_eq, XFoundation.Fast10.hasCell10_eq,
      hne, hne, show ((RMemory.other (transform fr x)).has a || (RMemory.other (transform fr x)).has b ||
        (RMemory.other (transform fr x)).has c) = ((RMemory.other (transform fr x)).encode &&& 7 != 0) by
        rw [Bool.or_assoc]; exact h7.symm, h1, h2]
  rfl

private def pushCheck10 (bm gm : Nat) (tu : Player) : Bool :=
  let own := if tu == .first then bm else gm
  let opp := if tu == .first then gm else bm
  !(kindS10 own opp && XFoundation.Fast10.live10 bm gm) || !pushes10 opp own || normal10 own opp

private theorem pushCheck_eq10 (bm gm : Nat) (tu : Player) (hb : bm < 1024) (hg : gm < 1024) :
    pushCheck ⟨CellSet.decode bm, CellSet.decode gm, tu⟩ = pushCheck10 bm gm tu := by
  let x : Board := ⟨CellSet.decode bm, CellSet.decode gm, tu⟩
  let y : Board := ⟨x.black, x.gray, x.turn.other⟩
  have henc_b : x.black.encode = bm := XFoundation.Fast10.encode_decode bm hb
  have henc_g : x.gray.encode = gm := XFoundation.Fast10.encode_decode gm hg
  have hown : (Rules.own x).encode = if tu == .first then bm else gm := by
    cases tu <;> simp [Rules.own, x, henc_b, henc_g]
  have hopp : (Rules.opponent x).encode = if tu == .first then gm else bm := by
    cases tu <;> simp [Rules.opponent, x, henc_b, henc_g]
  have hy_own : (Rules.own y).encode = (Rules.opponent x).encode := by
    cases tu <;> rfl
  have hy_opp : (Rules.opponent y).encode = (Rules.own x).encode := by
    cases tu <;> rfl
  have hy_live : Rules.liveBoard y = Rules.liveBoard x := by
    rw [XFoundation.Fast10.liveBoard_eq, XFoundation.Fast10.liveBoard_eq]
  unfold pushCheck pushCheck10
  rw [kindS_eq10, XFoundation.Fast10.liveBoard_eq, henc_b, henc_g, normal_eq10, hown, hopp]
  dsimp only [y]
  unfold onLive
  by_cases hl : Rules.liveBoard x = true
  · have hl10 : XFoundation.Fast10.live10 bm gm = true := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; exact hl
    have hly : Rules.liveBoard y = true := hy_live.trans hl
    rw [dite_eq_left hly]; simp only [hl10]
    cases kindS10 (if tu == .first then bm else gm) (if tu == .first then gm else bm) with
    | false => simp
    | true =>
      simp only [Bool.and_true, Bool.not_true, Bool.false_or]
      congr 1
      rw [show Rules.liveBoard { black := CellSet.decode bm, gray := CellSet.decode gm, turn := tu.other } = true from hly]
      simp only [Bool.not_true, Bool.false_or]
      rw [pushes_eq10 (StrongSolution.posOf y hly) hly]
      congr 1
      change pushes10 (Rules.own y).encode (Rules.opponent y).encode = _
      rw [hy_own, hy_opp, hown, hopp]
  · have hl10 : XFoundation.Fast10.live10 bm gm = false := by
      rw [← henc_b, ← henc_g, ← XFoundation.Fast10.liveBoard_eq]; simpa using hl
    simp [hl10]

theorem push_all_0 : partB 0 pushCheck = true := by rw [partB_eq10 0 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_1 : partB 1 pushCheck = true := by rw [partB_eq10 1 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_2 : partB 2 pushCheck = true := by rw [partB_eq10 2 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_3 : partB 3 pushCheck = true := by rw [partB_eq10 3 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_4 : partB 4 pushCheck = true := by rw [partB_eq10 4 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_5 : partB 5 pushCheck = true := by rw [partB_eq10 5 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_6 : partB 6 pushCheck = true := by rw [partB_eq10 6 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_7 : partB 7 pushCheck = true := by rw [partB_eq10 7 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_8 : partB 8 pushCheck = true := by rw [partB_eq10 8 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all_9 : partB 9 pushCheck = true := by rw [partB_eq10 9 pushCheck pushCheck10 pushCheck_eq10]; decide +kernel
theorem push_all : everyBoard pushCheck = true := everyBoard_of_parts _ fun k hk => by
  match k, hk with
  | 0, _ => exact push_all_0
  | 1, _ => exact push_all_1
  | 2, _ => exact push_all_2
  | 3, _ => exact push_all_3
  | 4, _ => exact push_all_4
  | 5, _ => exact push_all_5
  | 6, _ => exact push_all_6
  | 7, _ => exact push_all_7
  | 8, _ => exact push_all_8
  | 9, _ => exact push_all_9

/-- A move that does not concede: it ends the game, or leaves no C0 and no safe entry. -/
def remains (t : Rules.Position) : Bool :=
  !(Rules.winner t == none && (StructuralChapter.c0 t.val || (Rules.successors t).any StructuralChapter.safeEntry))

/-- Black's marbles after each move that remains. -/
def remaining (s : Rules.Position) : List CellSet :=
  ((Rules.successors s).filter remains).map fun t => RMemory.other t.val

inductive Cell | exit | none | one (m : List Cell10) | many (m₁ m₂ : List Cell10)

/-- The inventory of section 3: black e, p, q; gray f, g, y; Black to move. A move is written by
Black's marbles after it. -/
def inventory : List (Cell10 × Cell10 × Cell10 × Cell) :=
  [(a, b, c, .exit), (a, b, i, .exit), (a, c, i, .exit), (a, h, i, .exit), (a, i, j, .exit),
   (a, b, j, .none), (a, c, j, .none),
   (a, b, h, .one [b,d,e]), (a, h, j, .one [d,e,j]),
   (a, c, h, .many [c,d,e] [b,c,e]),
   (b, a, h, .exit), (b, c, h, .exit), (b, h, i, .exit), (b, h, j, .exit),
   (b, a, j, .none), (b, c, i, .none), (b, c, j, .none), (b, i, j, .none),
   (b, a, c, .one [c,d,e]), (b, a, i, .one [d,e,i]),
   (c, a, b, .exit),
   (c, a, i, .none), (c, h, i, .none), (c, i, j, .none),
   (c, b, i, .one [a,b,e]), (c, b, j, .one [a,b,j]), (c, h, j, .one [d,e,j]),
   (c, a, h, .many [d,e,h] [a,d,e]), (c, a, j, .many [d,e,j] [a,b,j]), (c, b, h, .many [b,d,e] [a,b,h])]

def cellOk : Cell10 × Cell10 × Cell10 × Cell → Bool
  | (y, p, q, cl) =>
    let x : Board := board [e,p,q] [f,g,y] .first
    match cl with
    | .exit => RMemory.immediate x
    | .none => !RMemory.immediate x && onLive (fun s => (remaining s).isEmpty) x
    | .one m => !RMemory.immediate x && onLive (fun s => remaining s == [CellSet.ofList m]) x
    | .many m₁ m₂ => !RMemory.immediate x && onLive (fun s => (remaining s).contains (CellSet.ofList m₁) &&
        (remaining s).contains (CellSet.ofList m₂) && CellSet.ofList m₁ != CellSet.ofList m₂) x

private def remaining10 (own opp : Nat) : List Nat :=
  ((XFoundation.Fast10.succs10 own opp).filter fun p => !p.2.2 || !conceded10 p.2.1 p.1).map (·.1)

private theorem remaining_map_encode (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (remaining s).map CellSet.encode =
      remaining10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold remaining remaining10
  have hconv : (Rules.successors s).filter remains =
      (Rules.successors s).filter (fun t =>
        if Rules.liveBoard t.val then !conceded10 (Rules.own t.val).encode (Rules.opponent t.val).encode else true) := by
    apply List.filter_congr; intro t _
    unfold remains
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

private def cellOk10 : Cell10 × Cell10 × Cell10 × Cell → Bool
  | (y, p, q, cl) =>
    let bm := XFoundation.Fast10.cellsMask [e, p, q]
    let gm := XFoundation.Fast10.cellsMask [f, g, y]
    match cl with
    | .exit => XFoundation.Fast10.imm10 bm gm
    | .none => !XFoundation.Fast10.imm10 bm gm && XFoundation.Fast10.live10 bm gm && (remaining10 bm gm).isEmpty
    | .one m => !XFoundation.Fast10.imm10 bm gm && XFoundation.Fast10.live10 bm gm &&
        remaining10 bm gm == [XFoundation.Fast10.cellsMask m]
    | .many m₁ m₂ => !XFoundation.Fast10.imm10 bm gm && XFoundation.Fast10.live10 bm gm &&
        (remaining10 bm gm).contains (XFoundation.Fast10.cellsMask m₁) &&
        (remaining10 bm gm).contains (XFoundation.Fast10.cellsMask m₂) &&
        XFoundation.Fast10.cellsMask m₁ != XFoundation.Fast10.cellsMask m₂

private theorem cellOk_eq10 (r : Cell10 × Cell10 × Cell10 × Cell) : cellOk r = cellOk10 r := by
  rcases r with ⟨y, p, q, cl⟩
  let x : Board := board [e, p, q] [f, g, y] .first
  have hbm : x.black.encode = XFoundation.Fast10.cellsMask [e, p, q] := XFoundation.Fast10.encode_ofList _
  have hgm : x.gray.encode = XFoundation.Fast10.cellsMask [f, g, y] := XFoundation.Fast10.encode_ofList _
  have himm : RMemory.immediate x = XFoundation.Fast10.imm10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) := by
    rw [XFoundation.Fast10.immediate_eq, hbm, hgm]; rfl
  have hlist_eq : ∀ (l : List CellSet) (m : List Cell10),
      (l == [CellSet.ofList m]) = (l.map CellSet.encode == [XFoundation.Fast10.cellsMask m]) := by
    intro l m; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h; rw [h, List.map_cons, List.map_nil, XFoundation.Fast10.encode_ofList]
    · intro h; cases l with
      | nil => cases h
      | cons a l' => cases l' with
        | cons _ _ => exact absurd (congrArg List.length h) (by simp)
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          rw [CellSet.encode_injective (h.trans (XFoundation.Fast10.encode_ofList m).symm)]
  have hmem_eq : ∀ (l : List CellSet) (m : List Cell10),
      l.contains (CellSet.ofList m) = (l.map CellSet.encode).contains (XFoundation.Fast10.cellsMask m) := by
    intro l m; apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem, List.mem_map]
    constructor
    · intro h; exact ⟨_, h, XFoundation.Fast10.encode_ofList m⟩
    · rintro ⟨a, ha, he⟩; rwa [CellSet.encode_injective (he.trans (XFoundation.Fast10.encode_ofList m).symm)] at ha
  unfold cellOk cellOk10
  dsimp only
  cases cl with
  | exit => exact himm
  | none =>
    rw [himm]; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = true := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; exact h
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = true := h
      simp only [h', ↓reduceDIte, h10, Bool.and_true]
      rw [← List.isEmpty_map (f := CellSet.encode), remaining_map_encode (StrongSolution.posOf x h) h]
      dsimp only [StrongSolution.posOf]
      rw [show (Rules.own x).encode = XFoundation.Fast10.cellsMask [e, p, q] from hbm,
          show (Rules.opponent x).encode = XFoundation.Fast10.cellsMask [f, g, y] from hgm]
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = false := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; simpa using h
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = false := Bool.eq_false_iff.mpr h
      simp only [h', Bool.false_eq_true, ↓reduceDIte, h10, Bool.and_false, Bool.false_and]
  | one m =>
    rw [himm]; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = true := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; exact h
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = true := h
      simp only [h', ↓reduceDIte, h10, Bool.and_true]
      rw [hlist_eq, remaining_map_encode (StrongSolution.posOf x h) h]
      dsimp only [StrongSolution.posOf]
      rw [show (Rules.own x).encode = XFoundation.Fast10.cellsMask [e, p, q] from hbm,
          show (Rules.opponent x).encode = XFoundation.Fast10.cellsMask [f, g, y] from hgm]
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = false := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; simpa using h
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = false := Bool.eq_false_iff.mpr h
      simp only [h', Bool.false_eq_true, ↓reduceDIte, h10, Bool.and_false, Bool.false_and]
  | many m₁ m₂ =>
    rw [himm]; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = true := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; exact h
      have hne : (CellSet.ofList m₁ != CellSet.ofList m₂) = (XFoundation.Fast10.cellsMask m₁ != XFoundation.Fast10.cellsMask m₂) := by
        apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
        exact ⟨fun he heq => he (CellSet.encode_injective (by rw [XFoundation.Fast10.encode_ofList, XFoundation.Fast10.encode_ofList]; exact heq)),
               fun he heq => he (by rw [← XFoundation.Fast10.encode_ofList, ← XFoundation.Fast10.encode_ofList, heq])⟩
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = true := h
      simp only [h', ↓reduceDIte, h10, Bool.and_true, Bool.and_assoc]
      rw [hmem_eq, hmem_eq, hne, remaining_map_encode (StrongSolution.posOf x h) h]
      dsimp only [StrongSolution.posOf]
      rw [show (Rules.own x).encode = XFoundation.Fast10.cellsMask [e, p, q] from hbm,
          show (Rules.opponent x).encode = XFoundation.Fast10.cellsMask [f, g, y] from hgm]
    · have h10 : XFoundation.Fast10.live10 (XFoundation.Fast10.cellsMask [e, p, q]) (XFoundation.Fast10.cellsMask [f, g, y]) = false := by rw [← hbm, ← hgm, ← XFoundation.Fast10.liveBoard_eq]; simpa using h
      have h' : Rules.liveBoard (board [e, p, q] [f, g, y] .first) = false := Bool.eq_false_iff.mpr h
      simp only [h', Bool.false_eq_true, ↓reduceDIte, h10, Bool.and_false, Bool.false_and]

/-- The thirty cells: each pair p < q from a, b, c, h, i, j without y occurs, and each cell is as
printed (for two or more remaining moves, the two printed witnesses are among them). -/
theorem inventory_ok :
    (inventory.all cellOk) && inventory.length == 30 &&
    ([a,b,c].all fun y => (([a,b,c,h,i,j].filter (· != y)).map fun p =>
      ([a,b,c,h,i,j].filter fun q => q != y && Cell10.all.idxOf p < Cell10.all.idxOf q).all fun q =>
        inventory.any fun (y', p', q', _) => y' == y && p' == p && q' == q).all id) = true := by
  have hfun : cellOk = cellOk10 := funext cellOk_eq10
  rw [hfun]; decide +kernel

end Abalone.StructuralProse
