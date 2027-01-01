import Abalone.StructuralDNS

/-!
# S-CURRENT: every S loss of `L` is a structural S loss

`proofs/S_CURRENT_PLAYER_DEFENSE.md` shows that on an S position of Z the side to move does not
lose: the double threats are concessions (Q), and otherwise R's non-loss or one of the escapes of
the single exits holds. Read backwards: an S position of `L` is a concession or a copy of a deep
loss. This module proves that on every S board. An S position is a copy of a deep loss
(`deepLosses`), a concession, or kept (DN-S's `keeps`: a guard of DN-B, that is C0, a safe entry or a
source of R, or not lost at level 0 with a blocking move of E-DIRECT). It is computed for each of
the 56 black triples with one center of DN-S (`row_abe` ... `row_fij`).

Then an S position that is neither a concession nor a copy of a deep loss is not in `L`
(`s_not_L`), and every S position of `L` is a structural S loss (`s_of_L`). The prose's double
threats, the push classification and the seven single exits are not formalized; their rows are a
fixture. The non-loss is R's theorem `RColorNonloss.protected_nonloss`. Neither the chapter table
nor the level table enters; R's own certificates do.
-/

namespace Abalone.StructuralSCurrent
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralClasses (lossS)
open Abalone.StructuralArgument (onLive onLive_at)
open Abalone.StructuralDNB (lle_live)
open Abalone.StructuralDNS (keeps keep_not_L splitTriples split_cover)

/-- S-CURRENT at one board: a copy of a deep loss, a concession, or the side to move is kept. -/
def lCheck (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) || (orbits deepLosses).contains x || onLive concession x || onLive keeps x

/-- On every board with the given black triple. -/
def lRow (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn => lCheck ⟨bl, gr, tn⟩

/-! ## Fast 10-bit O(1) bitmask check (reusing `StructuralDNS` masks — 0 move-gen!) -/

open Abalone.StructuralEDirect (fastIdx10 boardOrbitMask orbitMask_testBit_iff swap_mem_orbits
  own_first opp_first own_second opp_second)
open Abalone.StructuralDNS (concMask10 keepsMask10 concession_eq_mask keeps_eq_mask)

private def deepLossesMask10 : Nat := 0x80000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem deepLosses_mask_eq :
    deepLossesMask10 = boardOrbitMask (orbits deepLosses) := by decide +kernel

private theorem deepLosses_live : (orbits deepLosses).all Rules.liveBoard = true := by decide +kernel

private theorem deepLosses_contains_eq (x : Board) (hlive : Rules.liveBoard x = true) :
    (orbits deepLosses).contains x =
      deepLossesMask10.testBit (fastIdx10 (Rules.own x).encode (Rules.opponent x).encode) := by
  rw [deepLosses_mask_eq, orbitMask_testBit_iff (orbits deepLosses) deepLosses_live (swap_mem_orbits deepLosses) x hlive]

private def checkLRow10 (bm : Nat) : Bool :=
  if !XFoundation.Fast10.oneCenter10 bm then true
  else
    XFoundation.Fast10.tripleMasks.all fun gm =>
      if !XFoundation.Fast10.oneCenter10 gm || !XFoundation.Fast10.live10 bm gm then true
      else
        let ok (own opp : Nat) : Bool :=
          let idx := fastIdx10 own opp
          deepLossesMask10.testBit idx || concMask10.testBit idx || keepsMask10.testBit idx
        ok bm gm && ok gm bm

private theorem lRow_check_all :
    XFoundation.Fast10.tripleMasks.all checkLRow10 = true := by
  decide +kernel

private theorem lRow_eq_fast (bl : CellSet) :
    lRow bl = checkLRow10 bl.encode := by
  have hkindS : ∀ (b g : CellSet) (tn : Player),
      kindS ⟨b, g, tn⟩ = (XFoundation.Fast10.oneCenter10 b.encode && XFoundation.Fast10.oneCenter10 g.encode) := by
    intro b g tn; unfold kindS; rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  unfold lRow checkLRow10
  cases hb1 : XFoundation.Fast10.oneCenter10 bl.encode with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    apply List.all_eq_true.mpr
    intro gr _
    simp only [List.all_cons, List.all_nil, lCheck, hkindS, hb1,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    have hstep : ∀ gm ∈ XFoundation.Fast10.tripleMasks,
        ([Player.first, Player.second].all fun tn => lCheck ⟨bl, CellSet.decode gm, tn⟩) =
        (if !XFoundation.Fast10.oneCenter10 gm || !XFoundation.Fast10.live10 bl.encode gm then true
         else
           let ok (own opp : Nat) : Bool :=
             let idx := fastIdx10 own opp
             deepLossesMask10.testBit idx || concMask10.testBit idx || keepsMask10.testBit idx
           ok bl.encode gm && ok gm bl.encode) := by
      intro gm hgm
      have hglt := XFoundation.Fast10.tripleMasks_lt hgm
      have hgenc := XFoundation.Fast10.encode_decode gm hglt
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      cases hg1 : XFoundation.Fast10.oneCenter10 gm with
      | false =>
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte, lCheck, hkindS, hgenc, hg1,
          Bool.and_false, Bool.false_and, Bool.and_self]
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        cases hl10 : XFoundation.Fast10.live10 bl.encode gm with
        | false =>
          have hdl1 : Rules.liveBoard ⟨bl, CellSet.decode gm, .first⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          have hdl2 : Rules.liveBoard ⟨bl, CellSet.decode gm, .second⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          simp only [Bool.not_false, ↓reduceIte, lCheck, hdl1, hdl2, Bool.and_false, Bool.true_or, Bool.and_self]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hl1 : Rules.liveBoard ⟨bl, CellSet.decode gm, .first⟩ = true := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          have hl2 : Rules.liveBoard ⟨bl, CellSet.decode gm, .second⟩ = true := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          have hk1 : kindS ⟨bl, CellSet.decode gm, .first⟩ = true := by rw [hkindS, hb1, hgenc, hg1]; rfl
          have hk2 : kindS ⟨bl, CellSet.decode gm, .second⟩ = true := by rw [hkindS, hb1, hgenc, hg1]; rfl
          let p1 : Rules.Position := StrongSolution.posOf ⟨bl, CellSet.decode gm, .first⟩ hl1
          let p2 : Rules.Position := StrongSolution.posOf ⟨bl, CellSet.decode gm, .second⟩ hl2
          have hp1v : p1.val = ⟨bl, CellSet.decode gm, .first⟩ := rfl
          have hp2v : p2.val = ⟨bl, CellSet.decode gm, .second⟩ := rfl
          have ho1 : ∀ P, onLive P ⟨bl, CellSet.decode gm, .first⟩ = P p1 := fun _ => by simp only [onLive, hl1, ↓reduceDIte, p1]
          have ho2 : ∀ P, onLive P ⟨bl, CellSet.decode gm, .second⟩ = P p2 := fun _ => by simp only [onLive, hl2, ↓reduceDIte, p2]
          unfold lCheck
          rw [hk1, hk2, hl1, hl2, ho1, ho1, ho2, ho2,
              deepLosses_contains_eq _ hl1, deepLosses_contains_eq _ hl2,
              concession_eq_mask p1 hl1, concession_eq_mask p2 hl2,
              keeps_eq_mask p1 hl1, keeps_eq_mask p2 hl2, hp1v, hp2v,
              own_first, opp_first, own_second, opp_second, hgenc]
          simp only [Bool.and_self, Bool.not_true, Bool.false_or]
    exact ⟨fun hall gm hgm => by rw [← hstep gm hgm]; exact hall gm hgm,
           fun hall gm hgm => by dsimp only [Function.comp_apply]; rw [hstep gm hgm]; exact hall gm hgm⟩

private theorem row_of_fast (cs : List Cell10)
    (hm : (CellSet.ofList cs).encode ∈ XFoundation.Fast10.tripleMasks) :
    lRow (CellSet.ofList cs) = true := by
  rw [lRow_eq_fast]
  exact List.all_eq_true.mp lRow_check_all _ hm

/-! ## The 56 rows -/
theorem row_abe : lRow (CellSet.ofList [a,b,e]) = true := row_of_fast [a,b,e] (by decide)
theorem row_abf : lRow (CellSet.ofList [a,b,f]) = true := row_of_fast [a,b,f] (by decide)
theorem row_ace : lRow (CellSet.ofList [a,c,e]) = true := row_of_fast [a,c,e] (by decide)
theorem row_acf : lRow (CellSet.ofList [a,c,f]) = true := row_of_fast [a,c,f] (by decide)
theorem row_ade : lRow (CellSet.ofList [a,d,e]) = true := row_of_fast [a,d,e] (by decide)
theorem row_adf : lRow (CellSet.ofList [a,d,f]) = true := row_of_fast [a,d,f] (by decide)
theorem row_aeg : lRow (CellSet.ofList [a,e,g]) = true := row_of_fast [a,e,g] (by decide)
theorem row_aeh : lRow (CellSet.ofList [a,e,h]) = true := row_of_fast [a,e,h] (by decide)
theorem row_aei : lRow (CellSet.ofList [a,e,i]) = true := row_of_fast [a,e,i] (by decide)
theorem row_aej : lRow (CellSet.ofList [a,e,j]) = true := row_of_fast [a,e,j] (by decide)
theorem row_afg : lRow (CellSet.ofList [a,f,g]) = true := row_of_fast [a,f,g] (by decide)
theorem row_afh : lRow (CellSet.ofList [a,f,h]) = true := row_of_fast [a,f,h] (by decide)
theorem row_afi : lRow (CellSet.ofList [a,f,i]) = true := row_of_fast [a,f,i] (by decide)
theorem row_afj : lRow (CellSet.ofList [a,f,j]) = true := row_of_fast [a,f,j] (by decide)
theorem row_bce : lRow (CellSet.ofList [b,c,e]) = true := row_of_fast [b,c,e] (by decide)
theorem row_bcf : lRow (CellSet.ofList [b,c,f]) = true := row_of_fast [b,c,f] (by decide)
theorem row_bde : lRow (CellSet.ofList [b,d,e]) = true := row_of_fast [b,d,e] (by decide)
theorem row_bdf : lRow (CellSet.ofList [b,d,f]) = true := row_of_fast [b,d,f] (by decide)
theorem row_beg : lRow (CellSet.ofList [b,e,g]) = true := row_of_fast [b,e,g] (by decide)
theorem row_beh : lRow (CellSet.ofList [b,e,h]) = true := row_of_fast [b,e,h] (by decide)
theorem row_bei : lRow (CellSet.ofList [b,e,i]) = true := row_of_fast [b,e,i] (by decide)
theorem row_bej : lRow (CellSet.ofList [b,e,j]) = true := row_of_fast [b,e,j] (by decide)
theorem row_bfg : lRow (CellSet.ofList [b,f,g]) = true := row_of_fast [b,f,g] (by decide)
theorem row_bfh : lRow (CellSet.ofList [b,f,h]) = true := row_of_fast [b,f,h] (by decide)
theorem row_bfi : lRow (CellSet.ofList [b,f,i]) = true := row_of_fast [b,f,i] (by decide)
theorem row_bfj : lRow (CellSet.ofList [b,f,j]) = true := row_of_fast [b,f,j] (by decide)
theorem row_cde : lRow (CellSet.ofList [c,d,e]) = true := row_of_fast [c,d,e] (by decide)
theorem row_cdf : lRow (CellSet.ofList [c,d,f]) = true := row_of_fast [c,d,f] (by decide)
theorem row_ceg : lRow (CellSet.ofList [c,e,g]) = true := row_of_fast [c,e,g] (by decide)
theorem row_ceh : lRow (CellSet.ofList [c,e,h]) = true := row_of_fast [c,e,h] (by decide)
theorem row_cei : lRow (CellSet.ofList [c,e,i]) = true := row_of_fast [c,e,i] (by decide)
theorem row_cej : lRow (CellSet.ofList [c,e,j]) = true := row_of_fast [c,e,j] (by decide)
theorem row_cfg : lRow (CellSet.ofList [c,f,g]) = true := row_of_fast [c,f,g] (by decide)
theorem row_cfh : lRow (CellSet.ofList [c,f,h]) = true := row_of_fast [c,f,h] (by decide)
theorem row_cfi : lRow (CellSet.ofList [c,f,i]) = true := row_of_fast [c,f,i] (by decide)
theorem row_cfj : lRow (CellSet.ofList [c,f,j]) = true := row_of_fast [c,f,j] (by decide)
theorem row_deg : lRow (CellSet.ofList [d,e,g]) = true := row_of_fast [d,e,g] (by decide)
theorem row_deh : lRow (CellSet.ofList [d,e,h]) = true := row_of_fast [d,e,h] (by decide)
theorem row_dei : lRow (CellSet.ofList [d,e,i]) = true := row_of_fast [d,e,i] (by decide)
theorem row_dej : lRow (CellSet.ofList [d,e,j]) = true := row_of_fast [d,e,j] (by decide)
theorem row_dfg : lRow (CellSet.ofList [d,f,g]) = true := row_of_fast [d,f,g] (by decide)
theorem row_dfh : lRow (CellSet.ofList [d,f,h]) = true := row_of_fast [d,f,h] (by decide)
theorem row_dfi : lRow (CellSet.ofList [d,f,i]) = true := row_of_fast [d,f,i] (by decide)
theorem row_dfj : lRow (CellSet.ofList [d,f,j]) = true := row_of_fast [d,f,j] (by decide)
theorem row_egh : lRow (CellSet.ofList [e,g,h]) = true := row_of_fast [e,g,h] (by decide)
theorem row_egi : lRow (CellSet.ofList [e,g,i]) = true := row_of_fast [e,g,i] (by decide)
theorem row_egj : lRow (CellSet.ofList [e,g,j]) = true := row_of_fast [e,g,j] (by decide)
theorem row_ehi : lRow (CellSet.ofList [e,h,i]) = true := row_of_fast [e,h,i] (by decide)
theorem row_ehj : lRow (CellSet.ofList [e,h,j]) = true := row_of_fast [e,h,j] (by decide)
theorem row_eij : lRow (CellSet.ofList [e,i,j]) = true := row_of_fast [e,i,j] (by decide)
theorem row_fgh : lRow (CellSet.ofList [f,g,h]) = true := row_of_fast [f,g,h] (by decide)
theorem row_fgi : lRow (CellSet.ofList [f,g,i]) = true := row_of_fast [f,g,i] (by decide)
theorem row_fgj : lRow (CellSet.ofList [f,g,j]) = true := row_of_fast [f,g,j] (by decide)
theorem row_fhi : lRow (CellSet.ofList [f,h,i]) = true := row_of_fast [f,h,i] (by decide)
theorem row_fhj : lRow (CellSet.ofList [f,h,j]) = true := row_of_fast [f,h,j] (by decide)
theorem row_fij : lRow (CellSet.ofList [f,i,j]) = true := row_of_fast [f,i,j] (by decide)

theorem all_rows : splitTriples.all lRow = true := by
  simp only [splitTriples, List.all_cons, List.all_nil, row_abe, row_abf, row_ace, row_acf, row_ade, row_adf, row_aeg, row_aeh, row_aei, row_aej, row_afg, row_afh, row_afi, row_afj, row_bce, row_bcf, row_bde, row_bdf, row_beg, row_beh, row_bei, row_bej, row_bfg, row_bfh, row_bfi, row_bfj, row_cde, row_cdf, row_ceg, row_ceh, row_cei, row_cej, row_cfg, row_cfh, row_cfi, row_cfj, row_deg, row_deh, row_dei, row_dej, row_dfg, row_dfh, row_dfi, row_dfj, row_egh, row_egi, row_egj, row_ehi, row_ehj, row_eij, row_fgh, row_fgi, row_fgj, row_fhi, row_fhj, row_fij, Bool.and_self]

theorem at_board (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true) :
    lCheck s.val = true := by
  have board := Rules.live_of_no_winner s live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have black := XFoundation.triple_cover s.val.black board.1.2
  have gray := XFoundation.triple_cover s.val.gray board.2
  have one : RMemory.oneCenter s.val.black = true := by
    simp only [kindS, Bool.and_eq_true] at kind
    exact kind.1
  have cover := List.all_eq_true.mp split_cover _ black
  simp only [one, Bool.not_true, Bool.false_or] at cover
  have row := List.all_eq_true.mp all_rows _ (List.contains_iff_mem.mp cover)
  simp only [lRow] at row
  have cell := List.all_eq_true.mp row _ gray
  rcases s with ⟨⟨bl, gr, tn⟩, _⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at cell
  cases tn
  · exact cell.1
  · exact cell.2

/-! ## S-CURRENT -/

/-- On an S position that is neither a concession nor a copy of a deep loss, the side to move is
not in `L`. -/
theorem s_not_L (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = false) (deep : (orbits deepLosses).contains s.val = false) : L s = false := by
  have row := at_board s live kind
  simp only [lCheck, Rules.live_of_no_winner s live, kind, deep, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true] at row
  rcases row with q | k
  · rw [onLive_at s live q] at conc
    cases conc
  · exact keep_not_L (onLive_at s live k)

/-- Every S position of `L` is a structural S loss: a concession or a copy of a deep loss. -/
theorem s_of_L (s : Rules.Position) (l : L s = true) (kind : kindS s.val = true) : lossS s = true := by
  have live := lle_live l
  simp only [lossS, kind, Bool.true_and, Bool.or_eq_true]
  by_cases q : concession s = true
  · exact Or.inl q
  by_cases d : (orbits deepLosses).contains s.val = true
  · exact Or.inr d
  rw [s_not_L s live kind (by simpa using q) (by simpa using d)] at l
  cases l

end Abalone.StructuralSCurrent
