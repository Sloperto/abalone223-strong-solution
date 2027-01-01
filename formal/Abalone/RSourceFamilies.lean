import Abalone.RSourceCheck

/-! Kernel comparison of `RSource.admitted` with the Python R₀ ∪ C bit table on
every live board: 120 Black-triple families × 120 Gray triples × both turns. -/

namespace Abalone.RSourceCheck
open AbstractGame Abalone.Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

private def excSeeds10 : List (Nat × Nat) := [(265, 548), (145, 548), (161, 88)]
private def bridgeSeeds10 : List (Nat × Nat) := [(21, 98), (21, 224), (515, 352)]

private def rSourceAdmitted10 (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.inOrbit10 bridgeSeeds10 bm gm then true
  else if XFoundation.Fast10.imm10 bm gm || XFoundation.Fast10.bothCenters10 bm ||
      XFoundation.Fast10.bothCenters10 gm then false
  else
    let vc := XFoundation.Fast10.victimsCount10 bm gm
    let scG := XFoundation.Fast10.safeCenter10 gm bm
    if 2 ≤ vc then false
    else if vc != 0 then
      if scG then decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
      else !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm && XFoundation.Fast10.hasAnswer10 bm gm
    else if scG then decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
    else !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm && XFoundation.Fast10.hasAnswer10 bm gm

private theorem rSource_admitted_eq (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (ht : s.val.turn = .first) :
    RSource.admitted s.val = rSourceAdmitted10 s.val.black.encode s.val.gray.encode := by
  have hsafe (t : Board) (htlive : Rules.liveBoard t = true) :
      RSource.safeCenter t = XFoundation.Fast10.safeCenter10 (Rules.own t).encode (Rules.opponent t).encode := by
    unfold RSource.safeCenter RSource.targets RSource.moverCenters
    simp only [dite_eq_left htlive]
    exact XFoundation.Fast10.safeCenter10_eq
      ⟨t, by simp only [Rules.validBoard, htlive, Bool.true_or]⟩ htlive
  have hscG : RSource.safeCenter (Rules.flipBoard s.val) =
      XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode := by
    have hfl : Rules.liveBoard (Rules.flipBoard s.val) = true := hlive
    rw [hsafe _ hfl]
    simp [Rules.flipBoard, Rules.own, Rules.opponent, ht, Player.other]
  have hvac : (RSource.victims s.val).length =
      XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode :=
    XFoundation.Fast10.victimsCount10_eq s.val.black s.val.gray
  have hanc : RSource.answerCount s.val =
      XFoundation.Fast10.answerCount10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.answerCount RSource.answers RSource.targets
    simp only [dite_eq_left hlive]
    exact XFoundation.Fast10.answerCount10_eq s hlive ht RSource.safeCenter hsafe
  have hexc : RSource.isException s.val =
      XFoundation.Fast10.inOrbit10 excSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.isException RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.exceptionSeeds s.val (by
      intro sd hsd; simp [RSource.exceptionSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.exceptionSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        excSeeds10 := by decide
    rw [hseeds]
  have hbr : RSource.bridge s.val =
      XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.bridge RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.bridgeSeeds s.val (by
      intro sd hsd; simp [RSource.bridgeSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.bridgeSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        bridgeSeeds10 := by decide
    rw [hseeds]
  unfold RSource.admitted rSourceAdmitted10
  simp only [hlive, ht, beq_self_eq_true, Bool.true_and, hbr]
  cases XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode with
  | true => simp
  | false =>
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    unfold RSource.r0 RSource.category RSource.w0 RSource.l0
    simp only [hlive, ht, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, XFoundation.Fast10.immediate_eq, XFoundation.Fast10.bothCenters_eq]
    cases (XFoundation.Fast10.imm10 s.val.black.encode s.val.gray.encode ||
        XFoundation.Fast10.bothCenters10 s.val.black.encode) with
    | true => simp
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases XFoundation.Fast10.bothCenters10 s.val.gray.encode with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (!(RSource.victims s.val).isEmpty) =
            (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) := by
          rw [← hvac]
          cases RSource.victims s.val <;> rfl
        rw [hvac, hne, hscG]
        by_cases h2 : 2 ≤ XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) <;>
          cases XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode <;>
          simp only [↓reduceIte, Bool.false_eq_true, hexc, hanc, XFoundation.Fast10.one_le_answerCount10_eq]

private theorem rank_tripleMasks_all :
    XFoundation.Fast10.tripleMasks.all
      (fun m => LevelCheck.rank (CellSet.decode m) == XFoundation.Fast10.colexRank10 m) = true := by
  decide +kernel

private theorem rank_decode_eq {m : Nat} (hm : m ∈ XFoundation.Fast10.tripleMasks) :
    LevelCheck.rank (CellSet.decode m) = XFoundation.Fast10.colexRank10 m :=
  beq_iff_eq.mp (List.all_eq_true.mp rank_tripleMasks_all m hm)

private theorem testBit_eq_shift_mod (n k : Nat) :
    ((n >>> k) % 2 == 1) = n.testBit k := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  cases h : ((n >>> k) % 2 == 1) with
  | true =>
    have h1 : (n >>> k) % 2 = 1 := beq_iff_eq.mp h
    rw [h1]; rfl
  | false =>
    have h0 : (n >>> k) % 2 ≠ 1 := by
      intro heq; simp [heq] at h
    have hlt : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hz : (n >>> k) % 2 = 0 := by omega
    rw [hz]; rfl

private theorem row_testBit_eq (rbm rgm t : Nat) (hrg : rgm < 120) (ht : t < 2) :
    ((RSourceTable.table >>> (240 * rbm + 2 * rgm + t)) % 2 == 1) =
      ((RSourceTable.table >>> (240 * rbm)) &&& ((1 <<< 240) - 1)).testBit (2 * rgm + t) := by
  rw [testBit_eq_shift_mod, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (1 <<< 240) - 1 = 2 ^ 240 - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hmask, Nat.testBit_two_pow_sub_one]
  have hlt : 2 * rgm + t < 240 := by omega
  have hadd : 240 * rbm + 2 * rgm + t = 240 * rbm + (2 * rgm + t) := Nat.add_assoc _ _ _
  simp [hlt, hadd]

private def checkFamily10 (bm : Nat) : Bool :=
  let rbm := XFoundation.Fast10.colexRank10 bm
  let row := (RSourceTable.table >>> (240 * rbm)) &&& ((1 <<< 240) - 1)
  XFoundation.Fast10.tripleMasks.all fun gm =>
    if !XFoundation.Fast10.live10 bm gm then true
    else
      let rgm := XFoundation.Fast10.colexRank10 gm
      (rSourceAdmitted10 bm gm == row.testBit (2 * rgm)) && !row.testBit (2 * rgm + 1)

private theorem checkFamily10_eq (black : CellSet)
    (hbm : black.encode ∈ XFoundation.Fast10.tripleMasks) :
    checkFamily black = checkFamily10 black.encode := by
  unfold checkFamily LevelCheck.candidates checkFamily10
  rw [XFoundation.Fast10.triples_eq_decode, List.flatMap_map, List.all_flatMap]
  have hrbm : LevelCheck.rank black = XFoundation.Fast10.colexRank10 black.encode := by
    have := rank_decode_eq hbm
    rwa [CellSet.decode_encode] at this
  suffices ∀ (l : List Nat), (∀ gm ∈ l, gm ∈ XFoundation.Fast10.tripleMasks) →
      (l.all fun gm => ([⟨black, CellSet.decode gm, .first⟩, ⟨black, CellSet.decode gm, .second⟩] : List Board).all checkBoard) =
      (l.all fun gm =>
        if !XFoundation.Fast10.live10 black.encode gm then true
        else
          let rgm := XFoundation.Fast10.colexRank10 gm
          let row := (RSourceTable.table >>> (240 * XFoundation.Fast10.colexRank10 black.encode)) &&& ((1 <<< 240) - 1)
          (rSourceAdmitted10 black.encode gm == row.testBit (2 * rgm)) && !row.testBit (2 * rgm + 1)) from
    this XFoundation.Fast10.tripleMasks (fun _ h => h)
  intro l hl
  induction l with
  | nil => rfl
  | cons gm rest ih =>
    rw [List.all_cons, List.all_cons, ih (fun g hg => hl g (List.Mem.tail _ hg))]
    congr 1
    have hgm : gm ∈ XFoundation.Fast10.tripleMasks := hl gm (List.Mem.head _)
    have hlt := XFoundation.Fast10.tripleMasks_lt hgm
    have hrgm : LevelCheck.rank (CellSet.decode gm) = XFoundation.Fast10.colexRank10 gm := rank_decode_eq hgm
    have hrgm_lt : XFoundation.Fast10.colexRank10 gm < 120 := XFoundation.Fast10.colexRank10_lt hgm
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkBoard]
    by_cases hlive1 : Rules.liveBoard ⟨black, CellSet.decode gm, .first⟩ = true
    · have hl10 : XFoundation.Fast10.live10 black.encode gm = true := by
        have h := hlive1
        rw [XFoundation.Fast10.liveBoard_eq, XFoundation.Fast10.encode_decode gm hlt] at h
        exact h
      have hlive2 : Rules.liveBoard ⟨black, CellSet.decode gm, .second⟩ = true := hlive1
      simp only [hlive1, hlive2, hl10, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hadm1 := rSource_admitted_eq
        ⟨⟨black, CellSet.decode gm, .first⟩, by simp only [Rules.validBoard, hlive1, Bool.true_or]⟩ hlive1 rfl
      dsimp only at hadm1
      rw [hadm1, XFoundation.Fast10.encode_decode gm hlt]
      have hadm2 : RSource.admitted ⟨black, CellSet.decode gm, .second⟩ = false := by
        simp [RSource.admitted]
      rw [hadm2]
      have hb0 : rbit ⟨black, CellSet.decode gm, .first⟩ =
          ((RSourceTable.table >>> (240 * XFoundation.Fast10.colexRank10 black.encode)) &&& ((1 <<< 240) - 1)).testBit
            (2 * XFoundation.Fast10.colexRank10 gm) := by
        unfold rbit LevelCheck.index
        rw [hrbm, hrgm]
        simpa using row_testBit_eq (XFoundation.Fast10.colexRank10 black.encode)
          (XFoundation.Fast10.colexRank10 gm) 0 hrgm_lt (by decide)
      have hb1 : rbit ⟨black, CellSet.decode gm, .second⟩ =
          ((RSourceTable.table >>> (240 * XFoundation.Fast10.colexRank10 black.encode)) &&& ((1 <<< 240) - 1)).testBit
            (2 * XFoundation.Fast10.colexRank10 gm + 1) := by
        unfold rbit LevelCheck.index
        rw [hrbm, hrgm]
        exact row_testBit_eq (XFoundation.Fast10.colexRank10 black.encode)
          (XFoundation.Fast10.colexRank10 gm) 1 hrgm_lt (by decide)
      rw [hb0, hb1]
      cases ((RSourceTable.table >>> (240 * XFoundation.Fast10.colexRank10 black.encode)) &&& ((1 <<< 240) - 1)).testBit
          (2 * XFoundation.Fast10.colexRank10 gm + 1) <;> simp
    · have hl10 : XFoundation.Fast10.live10 black.encode gm = false := by
        cases h : XFoundation.Fast10.live10 black.encode gm
        · rfl
        · exfalso; apply hlive1
          rw [XFoundation.Fast10.liveBoard_eq, XFoundation.Fast10.encode_decode gm hlt]; exact h
      have hlive2 : Rules.liveBoard ⟨black, CellSet.decode gm, .second⟩ = false := by
        cases h : Rules.liveBoard ⟨black, CellSet.decode gm, .second⟩
        · rfl
        · exfalso; exact hlive1 h
      simp only [hlive1, hlive2, hl10, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_self]

private theorem chunk0 : ((XFoundation.Fast10.tripleMasks.take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk1 : (((XFoundation.Fast10.tripleMasks.drop 10).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk2 : (((XFoundation.Fast10.tripleMasks.drop 20).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk3 : (((XFoundation.Fast10.tripleMasks.drop 30).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk4 : (((XFoundation.Fast10.tripleMasks.drop 40).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk5 : (((XFoundation.Fast10.tripleMasks.drop 50).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk6 : (((XFoundation.Fast10.tripleMasks.drop 60).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk7 : (((XFoundation.Fast10.tripleMasks.drop 70).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk8 : (((XFoundation.Fast10.tripleMasks.drop 80).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk9 : (((XFoundation.Fast10.tripleMasks.drop 90).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk10 : (((XFoundation.Fast10.tripleMasks.drop 100).take 10).all checkFamily10) = true := by decide +kernel
private theorem chunk11 : (((XFoundation.Fast10.tripleMasks.drop 110).take 10).all checkFamily10) = true := by decide +kernel

private theorem all_of_chunks (p : Nat → Bool) (l : List Nat) (hlen : l.length = 120)
    (h0 : (l.take 10).all p = true)
    (h1 : ((l.drop 10).take 10).all p = true)
    (h2 : ((l.drop 20).take 10).all p = true)
    (h3 : ((l.drop 30).take 10).all p = true)
    (h4 : ((l.drop 40).take 10).all p = true)
    (h5 : ((l.drop 50).take 10).all p = true)
    (h6 : ((l.drop 60).take 10).all p = true)
    (h7 : ((l.drop 70).take 10).all p = true)
    (h8 : ((l.drop 80).take 10).all p = true)
    (h9 : ((l.drop 90).take 10).all p = true)
    (h10 : ((l.drop 100).take 10).all p = true)
    (h11 : ((l.drop 110).take 10).all p = true) : l.all p = true := by
  have step (n : Nat) (ht : ((l.drop n).take 10).all p = true)
      (hd : (l.drop (n + 10)).all p = true) : (l.drop n).all p = true := by
    have hs := (List.take_append_drop 10 (l.drop n)).symm
    rw [List.drop_drop, Nat.add_comm] at hs
    rw [Nat.add_comm] at hd
    rw [hs, List.all_append, ht, hd]; rfl
  have c12 : (l.drop 120).all p = true := by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  exact step 0 h0 (step 10 h1 (step 20 h2 (step 30 h3 (step 40 h4 (step 50 h5
    (step 60 h6 (step 70 h7 (step 80 h8 (step 90 h9 (step 100 h10 (step 110 h11 c12)))))))))))

private theorem all_families10_ok : XFoundation.Fast10.tripleMasks.all checkFamily10 = true :=
  all_of_chunks checkFamily10 XFoundation.Fast10.tripleMasks (by decide)
    chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 chunk8 chunk9 chunk10 chunk11

private theorem check_triple (xs : List Cell10) (bm : Nat)
    (hm : XFoundation.Fast10.cellsMask xs = bm)
    (hc : XFoundation.Fast10.tripleMasks.contains bm = true) :
    checkFamily (CellSet.ofList xs) = true := by
  have hmem : bm ∈ XFoundation.Fast10.tripleMasks := List.contains_iff_mem.mp hc
  have henc : (CellSet.ofList xs).encode = bm := by rw [XFoundation.Fast10.encode_ofList, hm]
  rw [checkFamily10_eq _ (by rwa [henc]), henc]
  exact List.all_eq_true.mp all_families10_ok bm hmem

theorem checked_abc : checkFamily (CellSet.ofList [a,b,c]) = true := check_triple [a,b,c] 7 (by decide +kernel) (by decide +kernel)
theorem checked_abd : checkFamily (CellSet.ofList [a,b,d]) = true := check_triple [a,b,d] 11 (by decide +kernel) (by decide +kernel)
theorem checked_abe : checkFamily (CellSet.ofList [a,b,e]) = true := check_triple [a,b,e] 19 (by decide +kernel) (by decide +kernel)
theorem checked_abf : checkFamily (CellSet.ofList [a,b,f]) = true := check_triple [a,b,f] 35 (by decide +kernel) (by decide +kernel)
theorem checked_abg : checkFamily (CellSet.ofList [a,b,g]) = true := check_triple [a,b,g] 67 (by decide +kernel) (by decide +kernel)
theorem checked_abh : checkFamily (CellSet.ofList [a,b,h]) = true := check_triple [a,b,h] 131 (by decide +kernel) (by decide +kernel)
theorem checked_abi : checkFamily (CellSet.ofList [a,b,i]) = true := check_triple [a,b,i] 259 (by decide +kernel) (by decide +kernel)
theorem checked_abj : checkFamily (CellSet.ofList [a,b,j]) = true := check_triple [a,b,j] 515 (by decide +kernel) (by decide +kernel)
theorem checked_acd : checkFamily (CellSet.ofList [a,c,d]) = true := check_triple [a,c,d] 13 (by decide +kernel) (by decide +kernel)
theorem checked_ace : checkFamily (CellSet.ofList [a,c,e]) = true := check_triple [a,c,e] 21 (by decide +kernel) (by decide +kernel)
theorem checked_acf : checkFamily (CellSet.ofList [a,c,f]) = true := check_triple [a,c,f] 37 (by decide +kernel) (by decide +kernel)
theorem checked_acg : checkFamily (CellSet.ofList [a,c,g]) = true := check_triple [a,c,g] 69 (by decide +kernel) (by decide +kernel)
theorem checked_ach : checkFamily (CellSet.ofList [a,c,h]) = true := check_triple [a,c,h] 133 (by decide +kernel) (by decide +kernel)
theorem checked_aci : checkFamily (CellSet.ofList [a,c,i]) = true := check_triple [a,c,i] 261 (by decide +kernel) (by decide +kernel)
theorem checked_acj : checkFamily (CellSet.ofList [a,c,j]) = true := check_triple [a,c,j] 517 (by decide +kernel) (by decide +kernel)
theorem checked_ade : checkFamily (CellSet.ofList [a,d,e]) = true := check_triple [a,d,e] 25 (by decide +kernel) (by decide +kernel)
theorem checked_adf : checkFamily (CellSet.ofList [a,d,f]) = true := check_triple [a,d,f] 41 (by decide +kernel) (by decide +kernel)
theorem checked_adg : checkFamily (CellSet.ofList [a,d,g]) = true := check_triple [a,d,g] 73 (by decide +kernel) (by decide +kernel)
theorem checked_adh : checkFamily (CellSet.ofList [a,d,h]) = true := check_triple [a,d,h] 137 (by decide +kernel) (by decide +kernel)
theorem checked_adi : checkFamily (CellSet.ofList [a,d,i]) = true := check_triple [a,d,i] 265 (by decide +kernel) (by decide +kernel)
theorem checked_adj : checkFamily (CellSet.ofList [a,d,j]) = true := check_triple [a,d,j] 521 (by decide +kernel) (by decide +kernel)
theorem checked_aef : checkFamily (CellSet.ofList [a,e,f]) = true := check_triple [a,e,f] 49 (by decide +kernel) (by decide +kernel)
theorem checked_aeg : checkFamily (CellSet.ofList [a,e,g]) = true := check_triple [a,e,g] 81 (by decide +kernel) (by decide +kernel)
theorem checked_aeh : checkFamily (CellSet.ofList [a,e,h]) = true := check_triple [a,e,h] 145 (by decide +kernel) (by decide +kernel)
theorem checked_aei : checkFamily (CellSet.ofList [a,e,i]) = true := check_triple [a,e,i] 273 (by decide +kernel) (by decide +kernel)
theorem checked_aej : checkFamily (CellSet.ofList [a,e,j]) = true := check_triple [a,e,j] 529 (by decide +kernel) (by decide +kernel)
theorem checked_afg : checkFamily (CellSet.ofList [a,f,g]) = true := check_triple [a,f,g] 97 (by decide +kernel) (by decide +kernel)
theorem checked_afh : checkFamily (CellSet.ofList [a,f,h]) = true := check_triple [a,f,h] 161 (by decide +kernel) (by decide +kernel)
theorem checked_afi : checkFamily (CellSet.ofList [a,f,i]) = true := check_triple [a,f,i] 289 (by decide +kernel) (by decide +kernel)
theorem checked_afj : checkFamily (CellSet.ofList [a,f,j]) = true := check_triple [a,f,j] 545 (by decide +kernel) (by decide +kernel)
theorem checked_agh : checkFamily (CellSet.ofList [a,g,h]) = true := check_triple [a,g,h] 193 (by decide +kernel) (by decide +kernel)
theorem checked_agi : checkFamily (CellSet.ofList [a,g,i]) = true := check_triple [a,g,i] 321 (by decide +kernel) (by decide +kernel)
theorem checked_agj : checkFamily (CellSet.ofList [a,g,j]) = true := check_triple [a,g,j] 577 (by decide +kernel) (by decide +kernel)
theorem checked_ahi : checkFamily (CellSet.ofList [a,h,i]) = true := check_triple [a,h,i] 385 (by decide +kernel) (by decide +kernel)
theorem checked_ahj : checkFamily (CellSet.ofList [a,h,j]) = true := check_triple [a,h,j] 641 (by decide +kernel) (by decide +kernel)
theorem checked_aij : checkFamily (CellSet.ofList [a,i,j]) = true := check_triple [a,i,j] 769 (by decide +kernel) (by decide +kernel)
theorem checked_bcd : checkFamily (CellSet.ofList [b,c,d]) = true := check_triple [b,c,d] 14 (by decide +kernel) (by decide +kernel)
theorem checked_bce : checkFamily (CellSet.ofList [b,c,e]) = true := check_triple [b,c,e] 22 (by decide +kernel) (by decide +kernel)
theorem checked_bcf : checkFamily (CellSet.ofList [b,c,f]) = true := check_triple [b,c,f] 38 (by decide +kernel) (by decide +kernel)
theorem checked_bcg : checkFamily (CellSet.ofList [b,c,g]) = true := check_triple [b,c,g] 70 (by decide +kernel) (by decide +kernel)
theorem checked_bch : checkFamily (CellSet.ofList [b,c,h]) = true := check_triple [b,c,h] 134 (by decide +kernel) (by decide +kernel)
theorem checked_bci : checkFamily (CellSet.ofList [b,c,i]) = true := check_triple [b,c,i] 262 (by decide +kernel) (by decide +kernel)
theorem checked_bcj : checkFamily (CellSet.ofList [b,c,j]) = true := check_triple [b,c,j] 518 (by decide +kernel) (by decide +kernel)
theorem checked_bde : checkFamily (CellSet.ofList [b,d,e]) = true := check_triple [b,d,e] 26 (by decide +kernel) (by decide +kernel)
theorem checked_bdf : checkFamily (CellSet.ofList [b,d,f]) = true := check_triple [b,d,f] 42 (by decide +kernel) (by decide +kernel)
theorem checked_bdg : checkFamily (CellSet.ofList [b,d,g]) = true := check_triple [b,d,g] 74 (by decide +kernel) (by decide +kernel)
theorem checked_bdh : checkFamily (CellSet.ofList [b,d,h]) = true := check_triple [b,d,h] 138 (by decide +kernel) (by decide +kernel)
theorem checked_bdi : checkFamily (CellSet.ofList [b,d,i]) = true := check_triple [b,d,i] 266 (by decide +kernel) (by decide +kernel)
theorem checked_bdj : checkFamily (CellSet.ofList [b,d,j]) = true := check_triple [b,d,j] 522 (by decide +kernel) (by decide +kernel)
theorem checked_bef : checkFamily (CellSet.ofList [b,e,f]) = true := check_triple [b,e,f] 50 (by decide +kernel) (by decide +kernel)
theorem checked_beg : checkFamily (CellSet.ofList [b,e,g]) = true := check_triple [b,e,g] 82 (by decide +kernel) (by decide +kernel)
theorem checked_beh : checkFamily (CellSet.ofList [b,e,h]) = true := check_triple [b,e,h] 146 (by decide +kernel) (by decide +kernel)
theorem checked_bei : checkFamily (CellSet.ofList [b,e,i]) = true := check_triple [b,e,i] 274 (by decide +kernel) (by decide +kernel)
theorem checked_bej : checkFamily (CellSet.ofList [b,e,j]) = true := check_triple [b,e,j] 530 (by decide +kernel) (by decide +kernel)
theorem checked_bfg : checkFamily (CellSet.ofList [b,f,g]) = true := check_triple [b,f,g] 98 (by decide +kernel) (by decide +kernel)
theorem checked_bfh : checkFamily (CellSet.ofList [b,f,h]) = true := check_triple [b,f,h] 162 (by decide +kernel) (by decide +kernel)
theorem checked_bfi : checkFamily (CellSet.ofList [b,f,i]) = true := check_triple [b,f,i] 290 (by decide +kernel) (by decide +kernel)
theorem checked_bfj : checkFamily (CellSet.ofList [b,f,j]) = true := check_triple [b,f,j] 546 (by decide +kernel) (by decide +kernel)
theorem checked_bgh : checkFamily (CellSet.ofList [b,g,h]) = true := check_triple [b,g,h] 194 (by decide +kernel) (by decide +kernel)
theorem checked_bgi : checkFamily (CellSet.ofList [b,g,i]) = true := check_triple [b,g,i] 322 (by decide +kernel) (by decide +kernel)
theorem checked_bgj : checkFamily (CellSet.ofList [b,g,j]) = true := check_triple [b,g,j] 578 (by decide +kernel) (by decide +kernel)
theorem checked_bhi : checkFamily (CellSet.ofList [b,h,i]) = true := check_triple [b,h,i] 386 (by decide +kernel) (by decide +kernel)
theorem checked_bhj : checkFamily (CellSet.ofList [b,h,j]) = true := check_triple [b,h,j] 642 (by decide +kernel) (by decide +kernel)
theorem checked_bij : checkFamily (CellSet.ofList [b,i,j]) = true := check_triple [b,i,j] 770 (by decide +kernel) (by decide +kernel)
theorem checked_cde : checkFamily (CellSet.ofList [c,d,e]) = true := check_triple [c,d,e] 28 (by decide +kernel) (by decide +kernel)
theorem checked_cdf : checkFamily (CellSet.ofList [c,d,f]) = true := check_triple [c,d,f] 44 (by decide +kernel) (by decide +kernel)
theorem checked_cdg : checkFamily (CellSet.ofList [c,d,g]) = true := check_triple [c,d,g] 76 (by decide +kernel) (by decide +kernel)
theorem checked_cdh : checkFamily (CellSet.ofList [c,d,h]) = true := check_triple [c,d,h] 140 (by decide +kernel) (by decide +kernel)
theorem checked_cdi : checkFamily (CellSet.ofList [c,d,i]) = true := check_triple [c,d,i] 268 (by decide +kernel) (by decide +kernel)
theorem checked_cdj : checkFamily (CellSet.ofList [c,d,j]) = true := check_triple [c,d,j] 524 (by decide +kernel) (by decide +kernel)
theorem checked_cef : checkFamily (CellSet.ofList [c,e,f]) = true := check_triple [c,e,f] 52 (by decide +kernel) (by decide +kernel)
theorem checked_ceg : checkFamily (CellSet.ofList [c,e,g]) = true := check_triple [c,e,g] 84 (by decide +kernel) (by decide +kernel)
theorem checked_ceh : checkFamily (CellSet.ofList [c,e,h]) = true := check_triple [c,e,h] 148 (by decide +kernel) (by decide +kernel)
theorem checked_cei : checkFamily (CellSet.ofList [c,e,i]) = true := check_triple [c,e,i] 276 (by decide +kernel) (by decide +kernel)
theorem checked_cej : checkFamily (CellSet.ofList [c,e,j]) = true := check_triple [c,e,j] 532 (by decide +kernel) (by decide +kernel)
theorem checked_cfg : checkFamily (CellSet.ofList [c,f,g]) = true := check_triple [c,f,g] 100 (by decide +kernel) (by decide +kernel)
theorem checked_cfh : checkFamily (CellSet.ofList [c,f,h]) = true := check_triple [c,f,h] 164 (by decide +kernel) (by decide +kernel)
theorem checked_cfi : checkFamily (CellSet.ofList [c,f,i]) = true := check_triple [c,f,i] 292 (by decide +kernel) (by decide +kernel)
theorem checked_cfj : checkFamily (CellSet.ofList [c,f,j]) = true := check_triple [c,f,j] 548 (by decide +kernel) (by decide +kernel)
theorem checked_cgh : checkFamily (CellSet.ofList [c,g,h]) = true := check_triple [c,g,h] 196 (by decide +kernel) (by decide +kernel)
theorem checked_cgi : checkFamily (CellSet.ofList [c,g,i]) = true := check_triple [c,g,i] 324 (by decide +kernel) (by decide +kernel)
theorem checked_cgj : checkFamily (CellSet.ofList [c,g,j]) = true := check_triple [c,g,j] 580 (by decide +kernel) (by decide +kernel)
theorem checked_chi : checkFamily (CellSet.ofList [c,h,i]) = true := check_triple [c,h,i] 388 (by decide +kernel) (by decide +kernel)
theorem checked_chj : checkFamily (CellSet.ofList [c,h,j]) = true := check_triple [c,h,j] 644 (by decide +kernel) (by decide +kernel)
theorem checked_cij : checkFamily (CellSet.ofList [c,i,j]) = true := check_triple [c,i,j] 772 (by decide +kernel) (by decide +kernel)
theorem checked_def : checkFamily (CellSet.ofList [d,e,f]) = true := check_triple [d,e,f] 56 (by decide +kernel) (by decide +kernel)
theorem checked_deg : checkFamily (CellSet.ofList [d,e,g]) = true := check_triple [d,e,g] 88 (by decide +kernel) (by decide +kernel)
theorem checked_deh : checkFamily (CellSet.ofList [d,e,h]) = true := check_triple [d,e,h] 152 (by decide +kernel) (by decide +kernel)
theorem checked_dei : checkFamily (CellSet.ofList [d,e,i]) = true := check_triple [d,e,i] 280 (by decide +kernel) (by decide +kernel)
theorem checked_dej : checkFamily (CellSet.ofList [d,e,j]) = true := check_triple [d,e,j] 536 (by decide +kernel) (by decide +kernel)
theorem checked_dfg : checkFamily (CellSet.ofList [d,f,g]) = true := check_triple [d,f,g] 104 (by decide +kernel) (by decide +kernel)
theorem checked_dfh : checkFamily (CellSet.ofList [d,f,h]) = true := check_triple [d,f,h] 168 (by decide +kernel) (by decide +kernel)
theorem checked_dfi : checkFamily (CellSet.ofList [d,f,i]) = true := check_triple [d,f,i] 296 (by decide +kernel) (by decide +kernel)
theorem checked_dfj : checkFamily (CellSet.ofList [d,f,j]) = true := check_triple [d,f,j] 552 (by decide +kernel) (by decide +kernel)
theorem checked_dgh : checkFamily (CellSet.ofList [d,g,h]) = true := check_triple [d,g,h] 200 (by decide +kernel) (by decide +kernel)
theorem checked_dgi : checkFamily (CellSet.ofList [d,g,i]) = true := check_triple [d,g,i] 328 (by decide +kernel) (by decide +kernel)
theorem checked_dgj : checkFamily (CellSet.ofList [d,g,j]) = true := check_triple [d,g,j] 584 (by decide +kernel) (by decide +kernel)
theorem checked_dhi : checkFamily (CellSet.ofList [d,h,i]) = true := check_triple [d,h,i] 392 (by decide +kernel) (by decide +kernel)
theorem checked_dhj : checkFamily (CellSet.ofList [d,h,j]) = true := check_triple [d,h,j] 648 (by decide +kernel) (by decide +kernel)
theorem checked_dij : checkFamily (CellSet.ofList [d,i,j]) = true := check_triple [d,i,j] 776 (by decide +kernel) (by decide +kernel)
theorem checked_efg : checkFamily (CellSet.ofList [e,f,g]) = true := check_triple [e,f,g] 112 (by decide +kernel) (by decide +kernel)
theorem checked_efh : checkFamily (CellSet.ofList [e,f,h]) = true := check_triple [e,f,h] 176 (by decide +kernel) (by decide +kernel)
theorem checked_efi : checkFamily (CellSet.ofList [e,f,i]) = true := check_triple [e,f,i] 304 (by decide +kernel) (by decide +kernel)
theorem checked_efj : checkFamily (CellSet.ofList [e,f,j]) = true := check_triple [e,f,j] 560 (by decide +kernel) (by decide +kernel)
theorem checked_egh : checkFamily (CellSet.ofList [e,g,h]) = true := check_triple [e,g,h] 208 (by decide +kernel) (by decide +kernel)
theorem checked_egi : checkFamily (CellSet.ofList [e,g,i]) = true := check_triple [e,g,i] 336 (by decide +kernel) (by decide +kernel)
theorem checked_egj : checkFamily (CellSet.ofList [e,g,j]) = true := check_triple [e,g,j] 592 (by decide +kernel) (by decide +kernel)
theorem checked_ehi : checkFamily (CellSet.ofList [e,h,i]) = true := check_triple [e,h,i] 400 (by decide +kernel) (by decide +kernel)
theorem checked_ehj : checkFamily (CellSet.ofList [e,h,j]) = true := check_triple [e,h,j] 656 (by decide +kernel) (by decide +kernel)
theorem checked_eij : checkFamily (CellSet.ofList [e,i,j]) = true := check_triple [e,i,j] 784 (by decide +kernel) (by decide +kernel)
theorem checked_fgh : checkFamily (CellSet.ofList [f,g,h]) = true := check_triple [f,g,h] 224 (by decide +kernel) (by decide +kernel)
theorem checked_fgi : checkFamily (CellSet.ofList [f,g,i]) = true := check_triple [f,g,i] 352 (by decide +kernel) (by decide +kernel)
theorem checked_fgj : checkFamily (CellSet.ofList [f,g,j]) = true := check_triple [f,g,j] 608 (by decide +kernel) (by decide +kernel)
theorem checked_fhi : checkFamily (CellSet.ofList [f,h,i]) = true := check_triple [f,h,i] 416 (by decide +kernel) (by decide +kernel)
theorem checked_fhj : checkFamily (CellSet.ofList [f,h,j]) = true := check_triple [f,h,j] 672 (by decide +kernel) (by decide +kernel)
theorem checked_fij : checkFamily (CellSet.ofList [f,i,j]) = true := check_triple [f,i,j] 800 (by decide +kernel) (by decide +kernel)
theorem checked_ghi : checkFamily (CellSet.ofList [g,h,i]) = true := check_triple [g,h,i] 448 (by decide +kernel) (by decide +kernel)
theorem checked_ghj : checkFamily (CellSet.ofList [g,h,j]) = true := check_triple [g,h,j] 704 (by decide +kernel) (by decide +kernel)
theorem checked_gij : checkFamily (CellSet.ofList [g,i,j]) = true := check_triple [g,i,j] 832 (by decide +kernel) (by decide +kernel)
theorem checked_hij : checkFamily (CellSet.ofList [h,i,j]) = true := check_triple [h,i,j] 896 (by decide +kernel) (by decide +kernel)

theorem checked_all : (BoardImages.blackWords.map CellSet.ofList).all checkFamily = true := by
  simp only [BoardImages.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    checked_abc, checked_abd, checked_abe, checked_abf, checked_abg, checked_abh, checked_abi, checked_abj, checked_acd, checked_ace, checked_acf, checked_acg, checked_ach, checked_aci, checked_acj, checked_ade, checked_adf, checked_adg, checked_adh, checked_adi, checked_adj, checked_aef, checked_aeg, checked_aeh, checked_aei, checked_aej, checked_afg, checked_afh, checked_afi, checked_afj, checked_agh, checked_agi, checked_agj, checked_ahi, checked_ahj, checked_aij, checked_bcd, checked_bce, checked_bcf, checked_bcg, checked_bch, checked_bci, checked_bcj, checked_bde, checked_bdf, checked_bdg, checked_bdh, checked_bdi, checked_bdj, checked_bef, checked_beg, checked_beh, checked_bei, checked_bej, checked_bfg, checked_bfh, checked_bfi, checked_bfj, checked_bgh, checked_bgi, checked_bgj, checked_bhi, checked_bhj, checked_bij, checked_cde, checked_cdf, checked_cdg, checked_cdh, checked_cdi, checked_cdj, checked_cef, checked_ceg, checked_ceh, checked_cei, checked_cej, checked_cfg, checked_cfh, checked_cfi, checked_cfj, checked_cgh, checked_cgi, checked_cgj, checked_chi, checked_chj, checked_cij, checked_def, checked_deg, checked_deh, checked_dei, checked_dej, checked_dfg, checked_dfh, checked_dfi, checked_dfj, checked_dgh, checked_dgi, checked_dgj, checked_dhi, checked_dhj, checked_dij, checked_efg, checked_efh, checked_efi, checked_efj, checked_egh, checked_egi, checked_egj, checked_ehi, checked_ehj, checked_eij, checked_fgh, checked_fgi, checked_fgj, checked_fhi, checked_fhj, checked_fij, checked_ghi, checked_ghj, checked_gij, checked_hij, Bool.true_and]

theorem checked_family (black : CellSet) (member : black ∈ XFoundation.triples) :
    checkFamily black = true := by
  have all : XFoundation.triples.all checkFamily = true := by
    rw [XFoundation.triples, BoardImages.tripleWords_eq]
    exact checked_all
  exact (List.all_eq_true.mp all) black member

end Abalone.RSourceCheck
