import Abalone.StructuralArgument

/-!
# The class budgets of the DB-G chapter, without the chapter table

`proofs/STRUCTURAL_WL_AND_DN.md` defines W and L in layers: A, B and S from local checks and
named positions, then N, then E. That definition is stated here from the rules. The budgets
of the DB-G chapter follow from it in the chapter's order (`a_win` to `dbg_loss`), and the
levels of `wle`, `lle` give `sWin_W`, `sLoss_L`. Neither uses a table.

That every position of `W`, `L` is in these layers is `StructuralClassBridge`, which does.
-/

namespace Abalone.StructuralClasses
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralArgument (onLive onLive_at conceded base_of_c0 base_nine tableOf_le qLe_concession
  own_none_of_kindN own_none_of_kindE noCenterSet preCheck pre_of_check target_live any_isSome catalogue
  anatomy move_or_pass push_lands)

/-! ## The layers -/

/-- BX7, the only B loss class. -/
def bx7 : Board := board [b,e,h] [d,i,j] .first
/-- BX2-4 and BX6: the shallow B wins. BX1 and BX5 are `deepWinsB`. -/
def shallowStarts : List Board := shallowRows.map Prod.fst

/-- C1: a safe entry to both centers. -/
def c1 (s : Rules.Position) : Bool := (Rules.successors s).any safeEntry
/-- A move leaves the opponent in Q. -/
def qEntry (s : Rules.Position) : Bool :=
  (Rules.successors s).any fun t => Rules.winner t == none && concession t

def winA (s : Rules.Position) : Bool := kindA s.val && c0 s.val
def lossA (s : Rules.Position) : Bool := kindA s.val && !c0 s.val
def winB (s : Rules.Position) : Bool :=
  kindB s.val && (c0 s.val || c1 s || (orbits shallowStarts).contains s.val || (orbits deepWinsB).contains s.val)
def lossB (s : Rules.Position) : Bool := kindB s.val && (orbit bx7).contains s.val
def winS (s : Rules.Position) : Bool :=
  kindS s.val && (c0 s.val || c1 s || qEntry s || (orbit deepWinS).contains s.val)
def lossS (s : Rules.Position) : Bool :=
  kindS s.val && (concession s || (orbits deepLosses).contains s.val)

/-- The wins of A, B and S. -/
def winLow (s : Rules.Position) : Bool := Rules.winner s == none && (winA s || winB s || winS s)
/-- The losses of A, B and S. -/
def lossLow (s : Rules.Position) : Bool := Rules.winner s == none && (lossA s || lossB s || lossS s)

def winN (s : Rules.Position) : Bool :=
  Rules.winner s == none && kindN s.val && (RMemory.immediate s.val || (Rules.successors s).any lossLow)
def lossN (s : Rules.Position) : Bool :=
  Rules.winner s == none && kindN s.val && !winN s && (Rules.successors s).all winLow

/-- An E win is an ejection or a move out of E into a loss. -/
def winE (s : Rules.Position) : Bool :=
  Rules.winner s == none && kindE s.val && (RMemory.immediate s.val ||
    (Rules.successors s).any fun t => !kindE t.val && (lossLow t || lossN t))
def lossE (s : Rules.Position) : Bool :=
  Rules.winner s == none && kindE s.val && !winE s &&
    (Rules.successors s).all fun t => winLow t || winN t || winE t

/-- The structural wins. -/
def sWin (s : Rules.Position) : Bool := winLow s || winN s || winE s
/-- The structural losses. -/
def sLoss (s : Rules.Position) : Bool := lossLow s || lossN s || lossE s

/-! ## Rows computed on every copy -/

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

private def tableOf10 (m : Nat) : Nat :=
  if m &&& 645 != 0 then 3
  else if m &&& 258 != 0 then 5 else 7

private theorem tableOf_eq10 (s : CellSet) : tableOf s = tableOf10 s.encode := by
  have h1 : (s.has a || s.has c || s.has Cell10.h || s.has j) = (s.encode &&& 645 != 0) := by
    have hh := XFoundation.Fast10.and_mask_ne_zero s [a, c, Cell10.h, j]
    have hm : XFoundation.Fast10.cellsMask [a, c, Cell10.h, j] = 645 := by decide
    rw [hm] at hh
    simpa [Bool.or_assoc] using hh.symm
  have h2 : (s.has b || s.has i) = (s.encode &&& 258 != 0) := by
    have hh := XFoundation.Fast10.and_mask_ne_zero s [b, i]
    have hm : XFoundation.Fast10.cellsMask [b, i] = 258 := by decide
    rw [hm] at hh
    simpa using hh.symm
  unfold tableOf tableOf10
  rw [h1, h2]

private def kappa10 (own opp : Nat) : Nat :=
  if XFoundation.Fast10.imm10 own opp then 1
  else if XFoundation.Fast10.bothCenters10 own then tableOf10 own
  else if XFoundation.Fast10.bothCenters10 opp then tableOf10 opp + 1
  else 0

private theorem kappa_eq10 (s : Board) :
    kappa s = kappa10 (Rules.own s).encode (Rules.opponent s).encode := by
  unfold kappa kappa10
  rw [XFoundation.Fast10.immediate_eq, rmem_own_eq, rmem_other_eq,
      XFoundation.Fast10.bothCenters_eq, XFoundation.Fast10.bothCenters_eq,
      tableOf_eq10, tableOf_eq10]
  rcases s with ⟨_, _, tu⟩; cases tu <;> rfl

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

private def baseLe10 (n own opp : Nat) : Bool :=
  if c0_10 own opp then decide (kappa10 own opp ≤ n)
  else (XFoundation.Fast10.succs10 own opp).any fun p =>
    p.2.2 && safeArrival10 p.2.1 p.1 && decide (kappa10 p.2.1 p.1 + 1 ≤ n)

private theorem baseLe_eq10 (n : Nat) (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    baseLe n s = baseLe10 n (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold baseLe baseLe10
  rw [c0_eq10, kappa_eq10]
  cases c0_10 (Rules.own s.val).encode (Rules.opponent s.val).encode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply XFoundation.Fast10.any_successors_eq s hl
    intro t p hp heq
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp_local s.val hl) s.val.turn hp
    rw [heq] at hb
    obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    unfold safeEntry
    change (Rules.boardWinner t.val == none && safeArrival t.val && decide (kappa t.val + 1 ≤ n)) = _
    rw [hb.2.2.1, safeArrival_eq10, kappa_eq10, hto, htw]
    cases p.2.2 <;> simp
  · rfl

private def conceded10 (own opp : Nat) : Bool :=
  c0_10 own opp || (XFoundation.Fast10.succs10 own opp).any fun p =>
    p.2.2 && safeArrival10 p.2.1 p.1

private theorem conceded_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    conceded s = conceded10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold conceded conceded10
  rw [c0_eq10]
  congr 1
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
  change (Rules.boardWinner t.val == none && (c0 t.val || (Rules.successors t).any safeEntry)) = _
  rw [hb.2.2.1]
  cases hp22 : p.2.2 with
  | false => simp
  | true =>
    have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    change (c0 t.val || (Rules.successors t).any safeEntry) = conceded10 p.2.1 p.1
    rw [show (c0 t.val || (Rules.successors t).any safeEntry) = conceded t from rfl,
        conceded_eq10 t htl, hto, htw]

private def qLe10 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, own, opp =>
    concession10 own opp && (XFoundation.Fast10.succs10 own opp).all fun p =>
      p.2.2 && baseLe10 n p.2.1 p.1

private theorem qLe_eq10 (n : Nat) (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    qLe n s = qLe10 n (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [qLe, qLe10]
    rw [concession_eq10 s hl]
    cases hc : concession10 (Rules.own s.val).encode (Rules.opponent s.val).encode with
    | false => rfl
    | true =>
      have hc' : concession s = true := by rw [concession_eq10 s hl]; exact hc
      simp only [Bool.true_and]
      apply XFoundation.Fast10.all_successors_eq s hl
      intro t p hp heq
      have hmem : t ∈ Rules.successors s :=
        (XFoundation.Fast10.fastSucc_iff s hl t).mpr ⟨p, hp, heq⟩
      have htlw : Rules.winner t = none := by
        unfold concession at hc'
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc'
        exact (hc'.2 t hmem).1
      have htl : Rules.liveBoard t.val = true := Rules.live_of_no_winner t htlw
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local s.val hl) s.val.turn hp
      rw [heq] at hb
      have hp22 : p.2.2 = true := by rw [← hb.2.1]; exact htl
      obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
      simp only [hp22, Bool.true_and, baseLe_eq10 n t htl, hto, htw]

private def entryLe10 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, own, opp =>
    (XFoundation.Fast10.succs10 own opp).any fun p => p.2.2 && qLe10 n p.2.1 p.1

private theorem entryLe_eq10 (n : Nat) (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    entryLe n s = entryLe10 n (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [entryLe, entryLe10]
    apply XFoundation.Fast10.any_successors_eq s hl
    intro t p hp heq
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
      (live10_own_opp_local s.val hl) s.val.turn hp
    rw [heq] at hb
    change (Rules.boardWinner t.val == none && qLe n t) = _
    rw [hb.2.2.1]
    cases hp22 : p.2.2 with
    | false => simp
    | true =>
      have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
      obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, qLe_eq10 n t htl, hto, htw]

private def noCenter10 (m : Nat) : Bool := (m &&& 48) == 0

private def kindA10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.bothCenters10 own || XFoundation.Fast10.bothCenters10 opp
private def kindB10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && noCenter10 opp
private def kindS10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.oneCenter10 own && XFoundation.Fast10.oneCenter10 opp
private def kindN10 (own opp : Nat) : Bool :=
  noCenter10 own && XFoundation.Fast10.oneCenter10 opp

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

private theorem kindB_eq10 (x : Board) :
    kindB x = kindB10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindB kindB10
  rw [rmem_own_eq, rmem_other_eq, XFoundation.Fast10.oneCenter_eq, noCenter_eq10]

private theorem kindS_eq10 (x : Board) :
    kindS x = kindS10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindS kindS10
  rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> simp [Rules.own, Rules.opponent, Bool.and_comm]

private theorem kindN_eq10 (x : Board) :
    kindN x = kindN10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold kindN kindN10
  rw [rmem_own_eq, rmem_other_eq, XFoundation.Fast10.oneCenter_eq, noCenter_eq10]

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

private def lossA10 (own opp : Nat) : Bool := kindA10 own opp && !c0_10 own opp
private def lossLow10 (own opp : Nat) (tu : Player) : Bool :=
  lossA10 own opp ||
    (kindB10 own opp && (orbit bx7).contains (XFoundation.Fast10.decodeNext tu.other (opp, own, true))) ||
    (kindS10 own opp && (concession10 own opp ||
      (orbits deepLosses).contains (XFoundation.Fast10.decodeNext tu.other (opp, own, true))))

private theorem decodeNext_inv (s : Board) :
    XFoundation.Fast10.decodeNext s.turn.other ((Rules.opponent s).encode, (Rules.own s).encode, true) = s := by
  rcases s with ⟨bl, gr, tu⟩
  cases tu <;> simp [XFoundation.Fast10.decodeNext, Rules.own, Rules.opponent, Player.other,
    CellSet.decode_encode]

private theorem lossLow_eq10 (t : Rules.Position) (hl : Rules.liveBoard t.val = true) :
    lossLow t = lossLow10 (Rules.own t.val).encode (Rules.opponent t.val).encode t.val.turn := by
  have hnw : Rules.winner t = none := Rules.live_board_no_winner t.val hl
  unfold lossLow lossLow10 lossA lossB lossS lossA10
  rw [hnw, beq_self_eq_true, Bool.true_and, kindA_eq10, c0_eq10, kindB_eq10, kindS_eq10,
      concession_eq10 t hl, decodeNext_inv t.val]

private def winN10 (own opp : Nat) (tu : Player) : Bool :=
  kindN10 own opp && (XFoundation.Fast10.imm10 own opp ||
    (XFoundation.Fast10.succs10 own opp).any fun p =>
      p.2.2 && lossLow10 p.2.1 p.1 tu.other)

private theorem winN_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    winN s = winN10 (Rules.own s.val).encode (Rules.opponent s.val).encode s.val.turn := by
  have hnw : Rules.winner s = none := Rules.live_board_no_winner s.val hl
  have himm : RMemory.immediate s.val =
      XFoundation.Fast10.imm10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
    rw [XFoundation.Fast10.immediate_eq]; rcases s.val with ⟨_, _, tu⟩; cases tu <;> rfl
  unfold winN winN10
  rw [hnw, beq_self_eq_true, Bool.true_and, kindN_eq10, himm]
  congr 1; congr 1
  apply XFoundation.Fast10.any_successors_eq s hl
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
    (live10_own_opp_local s.val hl) s.val.turn hp
  rw [heq] at hb
  cases hp22 : p.2.2 with
  | false =>
    have hwn : Rules.winner t = some s.val.turn := by
      change Rules.boardWinner t.val = _; rw [hb.2.2.1, hp22]; rfl
    unfold lossLow; simp [hwn]
  | true =>
    have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    rw [lossLow_eq10 t htl, hto, htw, hb.2.2.2.1]; simp

private theorem rawTargets_isEmpty_eq10 (x : Board) :
    (Rules.rawTargets x).isEmpty =
      (!XFoundation.Fast10.live10 x.black.encode x.gray.encode ||
       (XFoundation.Fast10.rawSuccs10 (Rules.own x).encode (Rules.opponent x).encode).isEmpty) := by
  rw [XFoundation.Fast10.rawTargets_eq_fastRawTargets]
  unfold XFoundation.Fast10.fastRawTargets
  cases XFoundation.Fast10.live10 x.black.encode x.gray.encode <;> simp

private def preCheck10 (rows : List (Board × Board)) (target : Board) (pred : CellSet → Bool) : Bool :=
  let r := RMemory.other target
  let w' := RMemory.own target
  let mover := target.turn.other
  let src := StructuralArgument.before mover r w'
  (!pred r || (XFoundation.Fast10.live10 src.black.encode src.gray.encode &&
    !(XFoundation.Fast10.rawSuccs10 (Rules.own src).encode (Rules.opponent src).encode).isEmpty)) &&
  catalogue.all fun m =>
    let o := StructuralArgument.origin m r
    !StructuralArgument.fits m r || !pred o ||
      (!StructuralArgument.pushPossible m w' &&
        (!(StructuralArgument.disjointSets o w' && m.entries.all fun x => !w'.has x) ||
          rows.contains (StructuralArgument.before mover o w', target)))

private theorem preCheck_eq10 (rows : List (Board × Board)) (target : Board) (pred : CellSet → Bool) :
    preCheck rows target pred = preCheck10 rows target pred := by
  unfold preCheck preCheck10
  dsimp only
  rw [rawTargets_isEmpty_eq10]
  cases XFoundation.Fast10.live10 _ _ <;> simp

theorem shallow_copies : ((orbits shallowStarts).all (onLive (entryLe 7))) = true := by
  have heq : ∀ (x : Board),
      onLive (entryLe 7) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 7 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, entryLe_eq10 7 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (entryLe 7) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 7 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

theorem shallow_nine : ((orbits shallowStarts).all (onLive (entryLe 9))) = true := by
  have heq : ∀ (x : Board),
      onLive (entryLe 9) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 9 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, entryLe_eq10 9 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (entryLe 9) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 9 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

theorem bx7_copies : ((orbit bx7).all (onLive (qLe 8))) = true := by
  have heq : ∀ (x : Board),
      onLive (qLe 8) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        qLe10 8 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, qLe_eq10 8 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (qLe 8) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        qLe10 8 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

/-- BX1 and BX5: a move after which every reply concedes or enters Q within 9. -/
def tacticAt (y : Rules.Position) : Bool :=
  (Rules.successors y).any fun t => Rules.winner t == none &&
    (Rules.successors t).all fun u => Rules.winner u == none && (conceded u || entryLe 9 u)

theorem bx_tactic : ((orbits deepWinsB).all (onLive tacticAt)) = true := by
  have heq : ∀ (x : Board),
      onLive tacticAt x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).any fun p =>
          p.2.2 && (XFoundation.Fast10.succs10 p.2.1 p.1).all fun q =>
            q.2.2 && (conceded10 q.2.1 q.1 || entryLe10 9 q.2.1 q.1)) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      unfold tacticAt
      apply XFoundation.Fast10.any_successors_eq (StrongSolution.posOf x h) h
      intro t p hp heq1
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local x h) x.turn hp
      dsimp only [StrongSolution.posOf] at heq1
      rw [heq1] at hb
      change (Rules.boardWinner t.val == none && _) = _
      rw [hb.2.2.1]
      cases hp22 : p.2.2 with
      | false => simp
      | true =>
        have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and]
        have hall := XFoundation.Fast10.all_successors_eq t htl
          (fun u => Rules.winner u == none && (conceded u || entryLe 9 u))
          (fun q => q.2.2 && (conceded10 q.2.1 q.1 || entryLe10 9 q.2.1 q.1))
          (by
            intro u q hq heq2
            have hbu := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
              (live10_own_opp_local t.val htl) t.val.turn hq
            rw [heq2] at hbu
            change (Rules.boardWinner u.val == none && _) = _
            rw [hbu.2.2.1]
            cases hq22 : q.2.2 with
            | false => simp
            | true =>
              have hul : Rules.liveBoard u.val = true := by rw [hbu.2.1, hq22]
              obtain ⟨huo, huw⟩ := own_opp_of_dnb hbu.2.2.2.1 hbu.2.2.2.2.1 hbu.2.2.2.2.2
              simp only [↓reduceIte, beq_self_eq_true, Bool.true_and,
                conceded_eq10 u hul, entryLe_eq10 9 u hul, huo, huw])
        rw [hto, htw] at hall
        exact hall
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive tacticAt = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).any fun p =>
          p.2.2 && (XFoundation.Fast10.succs10 p.2.1 p.1).all fun q =>
            q.2.2 && (conceded10 q.2.1 q.1 || entryLe10 9 q.2.1 q.1) := funext heq
  rw [hfun]; decide +kernel

/-- Every copy of the seven N boards before a deep win is an N win. -/
theorem np_copies : ((orbits npBoards).all (onLive winN)) = true := by
  have heq : ∀ (x : Board),
      onLive winN x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        winN10 (Rules.own x).encode (Rules.opponent x).encode x.turn) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, winN_eq10 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive winN = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        winN10 (Rules.own x).encode (Rules.opponent x).encode x.turn := funext heq
  rw [hfun]; decide +kernel

/-- Every copy of the three E boards before T1, T2 has a Q entry. -/
theorem bypass_copies : ((orbits ebBoards).all (onLive (entryLe 11))) = true := by
  have heq : ∀ (x : Board),
      onLive (entryLe 11) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 11 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and, entryLe_eq10 11 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (entryLe 11) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 11 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

theorem nx_long : ((orbits nxBoards).all (orbits longLosses).contains) = true := by decide +kernel

/-! ## The reversal tables on every copy -/

/-- Reversing a side without a center onto each target gives only `sources`. -/
def reverseCheck (sources targets : List Board) : Bool :=
  targets.all fun x => preCheck (sources.map fun y => (y, x)) x noCenterSet

theorem reverse_mem {sources targets : List Board} (check : reverseCheck sources targets = true)
    (alive : targets.all Rules.liveBoard = true) (s t : Rules.Position) (live : Rules.winner s = none)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ targets) (own : noCenterSet (RMemory.own s.val) = true) :
    s.val ∈ sources := by
  have row := pre_of_check (List.all_eq_true.mp check _ target) s t live mem rfl own
    (target_live t (List.all_eq_true.mp alive _ target))
  obtain ⟨y, inY, same⟩ := List.mem_map.mp row
  have := congrArg Prod.fst same
  simp only at this
  rwa [← this]

theorem deep_reverse : reverseCheck (orbits npBoards) (orbits (deepWinsB ++ [deepWinS])) = true := by
  unfold reverseCheck; simp only [preCheck_eq10]; decide +kernel
theorem x_reverse : reverseCheck (orbits nxBoards) (orbit xStar) = true := by
  unfold reverseCheck; simp only [preCheck_eq10]; decide +kernel
theorem long_reverse : reverseCheck (orbits ebBoards) (orbits longLosses) = true := by
  unfold reverseCheck; simp only [preCheck_eq10]; decide +kernel

theorem deep_alive : ((orbits (deepWinsB ++ [deepWinS])).all Rules.liveBoard) = true := by decide +kernel
theorem x_alive : ((orbit xStar).all Rules.liveBoard) = true := by decide +kernel
theorem long_alive : ((orbits longLosses).all Rules.liveBoard) = true := by decide +kernel

/-- Every N board with a move into X* is listed. -/
theorem n_x_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbit xStar) : s.val ∈ orbits nxBoards :=
  reverse_mem x_reverse x_alive s t live mem target (own_none_of_kindN _ kind)

/-- Every E board with a move into T1, T2 is listed. -/
theorem e_long_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbits longLosses) : s.val ∈ orbits ebBoards :=
  reverse_mem long_reverse long_alive s t live mem target (own_none_of_kindE _ kind)

/-- Every N board with a move into a deep win is listed, and is an N win. -/
theorem n_deep_win (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbits (deepWinsB ++ [deepWinS])) :
    s.val ∈ orbits npBoards ∧ winN s = true := by
  have listed := reverse_mem deep_reverse deep_alive s t live mem target (own_none_of_kindN _ kind)
  exact ⟨listed, onLive_at s live (List.all_eq_true.mp np_copies _ listed)⟩

theorem deep_left {x : Board} (mem : x ∈ orbits deepWinsB) : x ∈ orbits (deepWinsB ++ [deepWinS]) := by
  simp only [orbits, List.flatMap_append, List.mem_append]
  exact Or.inl mem

theorem deep_right {x : Board} (mem : x ∈ orbit deepWinS) : x ∈ orbits (deepWinsB ++ [deepWinS]) := by
  simp only [orbits, List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact Or.inr mem

/-! ## Local budgets -/

section budgets
variable (s : Rules.Position) (live : Rules.winner s = none)
include live

theorem c0_won (h : c0 s.val = true) : Won s.val.turn s 7 :=
  StructuralArgument.base_won 7 s live (base_of_c0 s h (Nat.le_refl 7))

theorem c1_won (h : c1 s = true) : Won s.val.turn s 9 :=
  StructuralArgument.base_won 9 s live (base_nine s (by simp [c1] at h; simp [h]))

theorem reply_won (h : (conceded s || entryLe 9 s) = true) : Won s.val.turn s 9 := by
  rcases Bool.or_eq_true _ _ ▸ h with yes | entry
  · exact StructuralArgument.base_won 9 s live (base_nine s yes)
  · exact StructuralArgument.entry_won 9 s live entry

/-- A wins within 7. -/
theorem a_win (w : winA s = true) : Won s.val.turn s 7 := by
  simp only [winA, Bool.and_eq_true] at w
  exact c0_won s live w.2

omit live in
theorem safe_of_lossA (h : lossA s = true) : safeArrival s.val = true := by
  simp only [lossA, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨kind, notC0⟩ := h
  simp only [c0, Bool.or_eq_false_iff] at notC0
  simp only [safeArrival, notC0.1, Bool.not_false, Bool.and_true]
  have notOwn := notC0.2
  rcases hs : s.val with ⟨_, _, tn⟩
  rw [hs] at kind notOwn
  cases tn <;> simp_all [kindA, RMemory.own, RMemory.other]

/-- A losses within 8. -/
theorem a_loss (l : lossA s = true) : Won s.val.turn.other s 8 :=
  won_up (wait_won s live (safe_of_lossA s l)) (by have := tableOf_le (RMemory.other s.val); omega)

/-- The only B loss class is within 8. -/
theorem b_loss (l : lossB s = true) : Won s.val.turn.other s 8 := by
  simp only [lossB, Bool.and_eq_true, List.contains_iff_mem] at l
  exact StructuralArgument.q_won 8 s live (onLive_at s live (List.all_eq_true.mp bx7_copies _ l.2))

/-- BX1 and BX5 are within 11. The chapter counts 12. -/
theorem bx_won (mem : s.val ∈ orbits deepWinsB) : Won s.val.turn s 11 := by
  have one := onLive_at s live (List.all_eq_true.mp bx_tactic _ mem)
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp one
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨tlive, every⟩ := hit
  have legal : Rules.game.Move s t := ⟨live, inT⟩
  have after : Won s.val.turn t 10 := by
    rw [← turn_of_move legal]
    refine all_moves_winWithin tlive (fun same => Player.other_ne _ same.symm) fun u move => ?_
    have row := List.all_eq_true.mp every u move.2
    simp only [Bool.and_eq_true, beq_iff_eq] at row
    have win := reply_won u row.1 row.2
    rwa [StructuralWin.move_turn t u move] at win
  exact move_winWithin rfl legal after

omit live in
theorem qEntry_entry (h : qEntry s = true) : entryLe 11 s = true := by
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  apply List.any_eq_true.mpr
  have ten := StructuralArgument.q_le_ten t hit.1 hit.2
  exact ⟨t, inT, by simp [hit.1, ten]⟩

/-- A win of A, B or S outside X*, BX1, BX5 and H_W is within 9. -/
theorem ordinary_win (w : winLow s = true) (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB)
    (dw : s.val ∉ orbit deepWinS) : Won s.val.turn s 9 := by
  simp only [winLow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at w
  rcases w.2 with (wa | wb) | ws
  · exact won_up (a_win s live wa) (by omega)
  · simp only [winB, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at wb
    rcases wb.2 with ((zero | one) | shallow) | deep
    · exact won_up (c0_won s live zero) (by omega)
    · exact c1_won s live one
    · have entry := onLive_at s live (List.all_eq_true.mp shallow_copies _ shallow)
      exact won_up (StructuralArgument.entry_won 7 s live entry) (by omega)
    · exact absurd deep db
  · simp only [winS, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ws
    rcases ws.2 with ((zero | one) | entry) | deep
    · exact won_up (c0_won s live zero) (by omega)
    · exact c1_won s live one
    · exact StructuralArgument.w9_won s live ws.1 11 (qEntry_entry s entry) x
    · exact absurd deep dw

/-- The same win along the chapter's route: C0, C1 or a Q entry within 9. -/
theorem ordinary_route (w : winLow s = true) (x : s.val ∉ orbit xStar) (db : s.val ∉ orbits deepWinsB)
    (dw : s.val ∉ orbit deepWinS) : baseLe 9 s = true ∨ entryLe 9 s = true := by
  simp only [winLow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at w
  rcases w.2 with (wa | wb) | ws
  · simp only [winA, Bool.and_eq_true] at wa
    exact Or.inl (base_of_c0 s wa.2 (by omega))
  · simp only [winB, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at wb
    rcases wb.2 with ((zero | one) | shallow) | deep
    · exact Or.inl (base_of_c0 s zero (by omega))
    · exact Or.inl (base_nine s (by simp only [c1] at one; simp [one]))
    · exact Or.inr (onLive_at s live (List.all_eq_true.mp shallow_nine _ shallow))
    · exact absurd deep db
  · simp only [winS, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ws
    rcases ws.2 with ((zero | one) | entry) | deep
    · exact Or.inl (base_of_c0 s zero (by omega))
    · exact Or.inl (base_nine s (by simp only [c1] at one; simp [one]))
    · cases base : baseLe 9 s with
      | true => exact Or.inl rfl
      | false =>
        cases fast : entryLe 9 s with
        | true => exact Or.inr rfl
        | false =>
          exact absurd ((StructuralArgument.w9 s live ws.1 base 11 (qEntry_entry s entry)).2.mp fast) x
    · exact absurd deep dw

theorem low_win (w : winLow s = true) : Won s.val.turn s 11 := by
  by_cases x : s.val ∈ orbit xStar
  · exact StructuralArgument.x_star_within s live x
  by_cases db : s.val ∈ orbits deepWinsB
  · exact bx_won s live db
  by_cases dw : s.val ∈ orbit deepWinS
  · exact StructuralArgument.deep_win_within s live dw
  exact won_up (ordinary_win s live w x db dw) (by omega)

/-- S losses are within 10. -/
theorem s_loss (l : lossS s = true) : Won s.val.turn.other s 10 := by
  simp only [lossS, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at l
  rcases l.2 with conc | deep
  · exact StructuralArgument.q_won 10 s live (StructuralArgument.q_le_ten s live conc)
  · exact StructuralArgument.deep_loss_within s live deep

theorem low_loss (l : lossLow s = true) : Won s.val.turn.other s 10 := by
  simp only [lossLow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at l
  rcases l.2 with (la | lb) | ls
  · exact won_up (a_loss s live la) (by omega)
  · exact won_up (b_loss s live lb) (by omega)
  · exact s_loss s live ls

/-- A move into a loss within `n`. -/
theorem enter_loss {n : Nat} {t : Rules.Position} (mem : t ∈ Rules.successors s)
    (lost : Won t.val.turn.other t n) : Won s.val.turn s (n + 1) := by
  have legal : Rules.game.Move s t := ⟨live, mem⟩
  rw [turn_of_move legal] at lost
  exact move_winWithin rfl legal lost

/-- N wins are within 11. -/
theorem n_win (w : winN s = true) : Won s.val.turn s 11 := by
  simp only [winN, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at w
  rcases w.2 with imm | ⟨t, mem, lost⟩
  · exact won_up (c0_won s live (by simp [c0, imm])) (by omega)
  · have tlive : Rules.winner t = none := by
      simp only [lossLow, Bool.and_eq_true, beq_iff_eq] at lost
      exact lost.1
    exact enter_loss s live mem (low_loss t tlive lost)

/-- N losses outside T1, T2 are within 10. -/
theorem n_loss (l : lossN s = true) (long : s.val ∉ orbits longLosses) : Won s.val.turn.other s 10 := by
  simp only [lossN, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at l
  obtain ⟨⟨⟨_, kind⟩, notWin⟩, every⟩ := l
  refine all_moves_winWithin live (fun same => Player.other_ne _ same.symm) fun t legal => ?_
  have tw := every t legal.2
  have tlive : Rules.winner t = none := by
    simp only [winLow, Bool.and_eq_true, beq_iff_eq] at tw
    exact tw.1
  have notDeep (target : t.val ∈ orbits (deepWinsB ++ [deepWinS])) : False := by
    have := (n_deep_win s t live kind legal.2 target).2
    rw [notWin] at this
    cases this
  have x : t.val ∉ orbit xStar := fun target => long <| List.contains_iff_mem.mp <|
    List.all_eq_true.mp nx_long _ (n_x_orbit s t live kind legal.2 target)
  have win := ordinary_win t tlive tw x (fun m => notDeep (deep_left m)) (fun m => notDeep (deep_right m))
  rwa [StructuralWin.move_turn s t legal] at win

/-- All N losses are within 12. -/
theorem n_loss_all (l : lossN s = true) : Won s.val.turn.other s 12 := by
  by_cases long : s.val ∈ orbits longLosses
  · exact StructuralArgument.long_loss_within s live long
  · exact won_up (n_loss s live l long) (by omega)

/-- E wins are within 11. An entry into T1, T2 is replaced by the bypass. -/
theorem e_win (w : winE s = true) : Won s.val.turn s 11 := by
  simp only [winE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true] at w
  obtain ⟨⟨_, kind⟩, imm | ⟨t, mem, _, lost⟩⟩ := w
  · exact won_up (c0_won s live (by simp [c0, imm])) (by omega)
  · have tlive : Rules.winner t = none := by
      rcases lost with low | n
      · simp only [lossLow, Bool.and_eq_true, beq_iff_eq] at low
        exact low.1
      · simp only [lossN, Bool.and_eq_true, beq_iff_eq] at n
        exact n.1.1.1
    rcases lost with low | n
    · exact enter_loss s live mem (low_loss t tlive low)
    · by_cases long : t.val ∈ orbits longLosses
      · have listed := e_long_orbit s t live kind mem long
        exact StructuralArgument.entry_won 11 s live
          (onLive_at s live (List.all_eq_true.mp bypass_copies _ listed))
      · exact enter_loss s live mem (n_loss t tlive n long)

/-- E losses are within 12. -/
theorem e_loss (l : lossE s = true) : Won s.val.turn.other s 12 := by
  simp only [lossE, Bool.and_eq_true, List.all_eq_true] at l
  refine all_moves_winWithin live (fun same => Player.other_ne _ same.symm) fun t legal => ?_
  have tw := l.2 t legal.2
  simp only [Bool.or_eq_true] at tw
  have win : Won t.val.turn t 11 := by
    rcases tw with (low | n) | e
    · have tlive : Rules.winner t = none := by
        simp only [winLow, Bool.and_eq_true, beq_iff_eq] at low
        exact low.1
      exact low_win t tlive low
    · have tlive : Rules.winner t = none := by
        simp only [winN, Bool.and_eq_true, beq_iff_eq] at n
        exact n.1.1
      exact n_win t tlive n
    · have tlive : Rules.winner t = none := by
        simp only [winE, Bool.and_eq_true, beq_iff_eq] at e
        exact e.1.1
      exact e_win t tlive e
  rwa [StructuralWin.move_turn s t legal] at win

/-- Theorem DB-G on the structural wins. -/
theorem dbg_win (w : sWin s = true) : Won s.val.turn s 12 := by
  simp only [sWin, Bool.or_eq_true] at w
  rcases w with (low | n) | e
  · exact won_up (low_win s live low) (by omega)
  · exact won_up (n_win s live n) (by omega)
  · exact won_up (e_win s live e) (by omega)

/-- Theorem DB-G on the structural losses. -/
theorem dbg_loss (l : sLoss s = true) : Won s.val.turn.other s 12 := by
  simp only [sLoss, Bool.or_eq_true] at l
  rcases l with (low | n) | e
  · exact won_up (low_loss s live low) (by omega)
  · exact n_loss_all s live n
  · exact e_loss s live e

end budgets

/-! ## The layers are inside W and L

Counting levels: a safe entry is `lle 0`, C1 `wle 1`, Q `lle 2`, a Q entry `wle 3`, H_L and an
N loss `lle 4`, H_W, BX1, BX5 and N, E wins `wle 5`, an E loss `lle 6`. -/

theorem wle_step {k : Nat} {s : Rules.Position} (h : wle k s = true) : wle (k + 1) s = true := by
  simp [wle, h]

theorem lle_step {k : Nat} {s : Rules.Position} (h : lle k s = true) : lle (k + 1) s = true := by
  simp [lle, h]

theorem wle_up {k m : Nat} {s : Rules.Position} (h : wle k s = true) (le : k ≤ m) : wle m s = true := by
  induction le with
  | refl => exact h
  | step _ ih => exact wle_step ih

theorem lle_up {k m : Nat} {s : Rules.Position} (h : lle k s = true) (le : k ≤ m) : lle m s = true := by
  induction le with
  | refl => exact h
  | step _ ih => exact lle_step ih

theorem owns_turn (x : Board) : CenterWin.Owns x.turn x = RMemory.bothCenters (RMemory.own x) := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

theorem owns_other (x : Board) : CenterWin.Owns x.turn.other x = RMemory.bothCenters (RMemory.other x) := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

theorem enter_level {k : Nat} {s t : Rules.Position} (live : Rules.winner s = none)
    (mem : t ∈ Rules.successors s) (lost : lle k t = true) : wle (k + 1) s = true := by
  simp only [wle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inr ⟨live, List.any_eq_true.mpr ⟨t, mem, lost⟩⟩

theorem every_level {k : Nat} {s : Rules.Position} (live : Rules.winner s = none)
    (every : ∀ t ∈ Rules.successors s, wle k t = true) : lle (k + 1) s = true := by
  simp only [lle, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inr ⟨live, List.all_eq_true.mpr every⟩

theorem c0_level {s : Rules.Position} (live : Rules.winner s = none) (h : c0 s.val = true) : wle 0 s = true := by
  simpa [wle, live, owns_turn, c0] using h

theorem safe_level {t : Rules.Position} (h : safeEntry t = true) : lle 0 t = true := by
  simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  simp [lle, h.1, owns_other, h.2.1, h.2.2]

theorem c1_level {s : Rules.Position} (live : Rules.winner s = none) (h : c1 s = true) : wle 1 s = true := by
  obtain ⟨t, mem, safe⟩ := List.any_eq_true.mp h
  exact enter_level live mem (safe_level safe)

theorem conceded_level {s : Rules.Position} (live : Rules.winner s = none) (h : conceded s = true) :
    wle 1 s = true := by
  simp only [conceded, Bool.or_eq_true] at h
  rcases h with zero | one
  · exact wle_step (c0_level live zero)
  · exact c1_level live one

theorem conc_level {s : Rules.Position} (live : Rules.winner s = none) (h : concession s = true) :
    lle 2 s = true := by
  simp only [concession, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact every_level live fun t mem => conceded_level (h.2 t mem).1 (h.2 t mem).2

theorem qEntry_level {s : Rules.Position} (live : Rules.winner s = none) (h : qEntry s = true) :
    wle 3 s = true := by
  obtain ⟨t, mem, hit⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  exact enter_level live mem (conc_level hit.1 hit.2)

theorem entry_qEntry {n : Nat} {s : Rules.Position} (h : entryLe n s = true) : qEntry s = true := by
  cases n with
  | zero => cases h
  | succ n =>
    obtain ⟨t, mem, hit⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    exact List.any_eq_true.mpr ⟨t, mem, by simp [hit.1, qLe_concession hit.2]⟩

theorem reply_level {s : Rules.Position} (live : Rules.winner s = none)
    (h : (conceded s || entryLe 9 s) = true) : wle 3 s = true := by
  rcases Bool.or_eq_true _ _ ▸ h with yes | entry
  · exact wle_up (conceded_level live yes) (by omega)
  · exact qEntry_level live (entry_qEntry entry)

/-- An ordinary win is at most `wle 3`. -/
theorem ordinary_level {s : Rules.Position} (w : winLow s = true) (db : s.val ∉ orbits deepWinsB)
    (dw : s.val ∉ orbit deepWinS) : wle 3 s = true := by
  simp only [winLow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at w
  obtain ⟨live, (wa | wb) | ws⟩ := w
  · simp only [winA, Bool.and_eq_true] at wa
    exact wle_up (c0_level live wa.2) (by omega)
  · simp only [winB, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at wb
    rcases wb.2 with ((zero | one) | shallow) | deep
    · exact wle_up (c0_level live zero) (by omega)
    · exact wle_up (c1_level live one) (by omega)
    · exact qEntry_level live (entry_qEntry (onLive_at s live (List.all_eq_true.mp shallow_copies _ shallow)))
    · exact absurd deep db
  · simp only [winS, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ws
    rcases ws.2 with ((zero | one) | entry) | deep
    · exact wle_up (c0_level live zero) (by omega)
    · exact wle_up (c1_level live one) (by omega)
    · exact qEntry_level live entry
    · exact absurd deep dw

theorem deep_loss_level {s : Rules.Position} (live : Rules.winner s = none) (mem : s.val ∈ orbits deepLosses) :
    lle 4 s = true := by
  have every := onLive_at s live (List.all_eq_true.mp StructuralArgument.deep_copies _ mem)
  refine every_level live fun t inT => ?_
  have row := List.all_eq_true.mp every t inT
  simp only [Bool.and_eq_true, beq_iff_eq] at row
  exact reply_level row.1 row.2

theorem bx_level {s : Rules.Position} (live : Rules.winner s = none) (mem : s.val ∈ orbits deepWinsB) :
    wle 5 s = true := by
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp (onLive_at s live (List.all_eq_true.mp bx_tactic _ mem))
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  refine enter_level live inT (every_level hit.1 fun u inU => ?_)
  have row := List.all_eq_true.mp hit.2 u inU
  simp only [Bool.and_eq_true, beq_iff_eq] at row
  exact reply_level row.1 row.2

theorem deep_win_level {s : Rules.Position} (live : Rules.winner s = none) (mem : s.val ∈ orbit deepWinS) :
    wle 5 s = true := by
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp
    (onLive_at s live (List.all_eq_true.mp StructuralArgument.deep_win_moves _ mem))
  have inLoss := List.contains_iff_mem.mp hit
  have tlive := Rules.live_board_no_winner t.val (List.all_eq_true.mp StructuralArgument.deep_live _ inLoss)
  exact enter_level live inT (deep_loss_level tlive inLoss)

theorem low_win_level {s : Rules.Position} (w : winLow s = true) : wle 5 s = true := by
  have live : Rules.winner s = none := by
    simp only [winLow, Bool.and_eq_true, beq_iff_eq] at w
    exact w.1
  by_cases db : s.val ∈ orbits deepWinsB
  · exact bx_level live db
  by_cases dw : s.val ∈ orbit deepWinS
  · exact deep_win_level live dw
  exact wle_up (ordinary_level w db dw) (by omega)

theorem low_loss_level {s : Rules.Position} (l : lossLow s = true) : lle 4 s = true := by
  simp only [lossLow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at l
  obtain ⟨live, (la | lb) | ls⟩ := l
  · have safe := safe_of_lossA s la
    have : safeEntry s = true := by simp [safeEntry, live, safe]
    exact lle_up (safe_level this) (by omega)
  · simp only [lossB, Bool.and_eq_true, List.contains_iff_mem] at lb
    have q := onLive_at s live (List.all_eq_true.mp bx7_copies _ lb.2)
    exact lle_up (conc_level live (qLe_concession q)) (by omega)
  · simp only [lossS, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ls
    rcases ls.2 with conc | deep
    · exact lle_up (conc_level live conc) (by omega)
    · exact deep_loss_level live deep

theorem n_loss_level {s : Rules.Position} (l : lossN s = true) : lle 4 s = true := by
  simp only [lossN, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at l
  obtain ⟨⟨⟨live, kind⟩, notWin⟩, every⟩ := l
  refine every_level live fun t mem => ?_
  have notDeep (target : t.val ∈ orbits (deepWinsB ++ [deepWinS])) : False := by
    have := (n_deep_win s t live kind mem target).2
    rw [notWin] at this
    cases this
  exact ordinary_level (every t mem) (fun m => notDeep (deep_left m)) (fun m => notDeep (deep_right m))

theorem n_win_level {s : Rules.Position} (w : winN s = true) : wle 5 s = true := by
  simp only [winN, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at w
  obtain ⟨⟨live, _⟩, imm | ⟨t, mem, lost⟩⟩ := w
  · exact wle_up (c0_level live (by simp [c0, imm])) (by omega)
  · exact enter_level live mem (low_loss_level lost)

theorem e_win_level {s : Rules.Position} (w : winE s = true) : wle 5 s = true := by
  simp only [winE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true] at w
  obtain ⟨⟨live, _⟩, imm | ⟨t, mem, _, lost⟩⟩ := w
  · exact wle_up (c0_level live (by simp [c0, imm])) (by omega)
  · rcases lost with low | n
    · exact enter_level live mem (low_loss_level low)
    · exact enter_level live mem (n_loss_level n)

/-- The structural wins are inside `W`. -/
theorem sWin_W {s : Rules.Position} (w : sWin s = true) : W s = true := by
  simp only [sWin, Bool.or_eq_true] at w
  rcases w with (low | n) | e
  · exact low_win_level low
  · exact n_win_level n
  · exact e_win_level e

/-- The structural losses are inside `L`. -/
theorem sLoss_L {s : Rules.Position} (l : sLoss s = true) : L s = true := by
  simp only [sLoss, Bool.or_eq_true] at l
  rcases l with (low | n) | e
  · exact lle_up (low_loss_level low) (by omega)
  · exact lle_up (n_loss_level n) (by omega)
  · simp only [lossE, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at e
    refine every_level e.1.1.1 fun t mem => ?_
    exact sWin_W (s := t) (by simpa [sWin] using e.2 t mem)

/-- A side cannot have both. -/
theorem win_loss_disjoint (s : Rules.Position) (w : sWin s = true) : sLoss s = false := by
  apply Bool.eq_false_iff.mpr
  intro l
  have := sLoss_L l
  rw [W_L_disjoint s (sWin_W w)] at this
  cases this

/-! ## Chapter statements that need no table -/

/-- Every N board with a move into a deep win is listed, and is a win itself. -/
theorem n_deep_orbit (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ orbits (deepWinsB ++ [deepWinS])) :
    s.val ∈ orbits npBoards ∧ W s = true := by
  obtain ⟨listed, win⟩ := n_deep_win s t live kind mem target
  exact ⟨listed, sWin_W (by simp [sWin, win])⟩

/-- So an N loss never moves into a deep win. -/
theorem n_loss_avoids_deep (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (l : L s = true) (mem : t ∈ Rules.successors s) : t.val ∉ orbits (deepWinsB ++ [deepWinS]) := by
  intro target
  have w := (n_deep_orbit s t live kind mem target).2
  rw [W_L_disjoint s w] at l
  cases l

/-- The five kinds cover every position. -/
theorem kinds_cover (s : Rules.Position) (_live : Rules.winner s = none) :
    kindA s.val = true ∨ kindB s.val = true ∨ kindS s.val = true ∨ kindN s.val = true ∨ kindE s.val = true := by
  rcases s.val with ⟨bl, gr, tn⟩
  cases tn <;> simp only [RMemory.own, RMemory.other, kindA, kindB, kindS, kindN, kindE, noCenter,
      RMemory.bothCenters, RMemory.oneCenter] <;>
    generalize bl.has e = p1 <;> generalize bl.has f = p2 <;>
    generalize gr.has e = p3 <;> generalize gr.has f = p4 <;> revert p1 p2 p3 p4 <;> decide

/-- A push that does not eject moves a center marble. -/
theorem pushes_move_center : (catalogue.all fun m =>
    !(decide (2 ≤ m.sel.length) && match m.entries with
      | [front] => (Rules.neighbor front m.dir).isSome
      | _ => false) ||
      (m.sel.contains e || m.sel.contains f)) = true := by
  decide +kernel

/-- A side without a center cannot push without ejecting, so it keeps the opponent's marbles. -/
theorem keeps_other (s t : Rules.Position) (live : Rules.winner s = none) (tLive : Rules.winner t = none)
    (mem : t ∈ Rules.successors s) (own : noCenterSet (RMemory.own s.val) = true) :
    RMemory.own t.val = RMemory.other s.val := by
  rcases move_or_pass s t live mem with legal | ⟨_, same⟩
  · obtain ⟨m, inCat, all, _, _, branch⟩ := anatomy legal
    rcases branch with ⟨_, sameOther⟩ | ⟨_, front, pushed, _, _, _, _, ent, run, nonempty, short, _, trans, rear⟩
    · exact sameOther
    · exfalso
      have lands := push_lands run nonempty trans rear (StructuralArgument.counts s live).2
        (StructuralArgument.counts t tLive).1
      have len : pushed.length ≠ 0 := by simpa using nonempty
      have entries' : m.entries = [front] := ent
      have row := List.all_eq_true.mp pushes_move_center m inCat
      have long : decide (2 ≤ m.sel.length) = true := by
        apply decide_eq_true
        omega
      simp only [long, entries', any_isSome lands, Bool.and_true, Bool.not_true, Bool.false_or,
        Bool.or_eq_true, List.contains_iff_mem] at row
      simp only [noCenterSet, noCenter, Bool.and_eq_true, Bool.not_eq_true'] at own
      rcases row with inE | inF
      · have := all .e (by simpa using inE)
        rw [own.1] at this
        cases this
      · have := all .f (by simpa using inF)
        rw [own.2] at this
        cases this
  · exact same

/-- A move from N arrives in B or S, as the chapter says. -/
theorem n_arrival (s t : Rules.Position) (live : Rules.winner s = none) (tLive : Rules.winner t = none)
    (mem : t ∈ Rules.successors s) (kind : kindN s.val = true) :
    kindB t.val = true ∨ kindS t.val = true := by
  have same := keeps_other s t live tLive mem (own_none_of_kindN _ kind)
  have one : RMemory.oneCenter (RMemory.own t.val) = true := by
    rw [same]
    simp only [kindN, Bool.and_eq_true] at kind
    exact kind.2
  have de := StructuralArgument.own_other_disjoint t tLive .e
  have df := StructuralArgument.own_other_disjoint t tLive .f
  rcases hs : t.val with ⟨bl, gr, tn⟩
  rw [hs] at one de df
  cases tn <;> simp only [RMemory.own, RMemory.other, kindB, kindS, noCenter, RMemory.oneCenter] at one de df ⊢ <;>
    revert one de df <;> generalize bl.has e = p1 <;> generalize bl.has f = p2 <;>
    generalize gr.has e = p3 <;> generalize gr.has f = p4 <;> revert p1 p2 p3 p4 <;> decide

/-- A move out of E arrives in A or N: it is a center entry, as the chapter says. -/
theorem e_arrival (s t : Rules.Position) (live : Rules.winner s = none) (tLive : Rules.winner t = none)
    (mem : t ∈ Rules.successors s) (kind : kindE s.val = true) (out : kindE t.val = false) :
    (kindA t.val = true ∨ kindN t.val = true) ∧ noCenter (RMemory.other t.val) = false := by
  have same := keeps_other s t live tLive mem (own_none_of_kindE _ kind)
  have none : noCenter (RMemory.own t.val) = true := by
    rw [same]
    rcases hs : s.val with ⟨_, _, tn⟩
    rw [hs] at kind
    simp only [kindE, Bool.and_eq_true] at kind
    cases tn
    · exact kind.2
    · exact kind.1
  rcases hs : t.val with ⟨bl, gr, tn⟩
  rw [hs] at none out
  cases tn <;> simp only [RMemory.own, RMemory.other, kindA, kindE, kindN, noCenter, RMemory.bothCenters,
      RMemory.oneCenter] at none out ⊢ <;>
    revert none out <;> generalize bl.has e = p1 <;> generalize bl.has f = p2 <;>
    generalize gr.has e = p3 <;> generalize gr.has f = p4 <;> revert p1 p2 p3 p4 <;> decide

end Abalone.StructuralClasses
