import Abalone.XBaseGeometry

/-!
# The fourteen ejection patterns are exactly the one-move wins

`winsInOne` searches the actual successor list of `Rules.successors` for a
terminal won by the mover. `RMemory.immediate` is Lemma 1's fourteen
pair-and-victim occupancy patterns and performs no move search. The kernel
checks that the two agree on every live board, both turns, family by family
(120 Black triples × 120 Gray triples; overlaps are skipped as not live).
No outcome labels, distance tables or R results are imported.
-/

namespace Abalone.ImmediateWin
open AbstractGame Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

/-- The mover has an actual successor in which they are the winner. -/
def winsInOne (s : Rules.Position) : Bool :=
  (Rules.successors s).any fun t => Rules.winner t == some s.val.turn

def checkBoard (s : Board) : Bool :=
  if h : Rules.liveBoard s = true then
    winsInOne ⟨s, by simp only [Rules.validBoard, h, Bool.true_or]⟩ == RMemory.immediate s
  else true

def candidates (black : CellSet) : List Board :=
  XFoundation.triples.flatMap fun gray => [⟨black, gray, .first⟩, ⟨black, gray, .second⟩]

def checkFamily (black : CellSet) : Bool := (candidates black).all checkBoard

private theorem checkFamily_eq_true_fast (black : CellSet) : checkFamily black = true := by
  unfold checkFamily candidates
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro gray _
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  have hcheck (turn : Player) : checkBoard ⟨black, gray, turn⟩ = true := by
    unfold checkBoard
    by_cases hl : Rules.liveBoard ⟨black, gray, turn⟩ = true
    · simp only [dite_eq_left hl, beq_iff_eq]
      exact XFoundation.Fast10.fastWinsInOne_eq
        ⟨⟨black, gray, turn⟩, by simp only [Rules.validBoard, hl, Bool.true_or]⟩ hl
    · simp [hl]
  exact ⟨hcheck .first, hcheck .second⟩

theorem checked_abc : checkFamily (CellSet.ofList [a,b,c]) = true := checkFamily_eq_true_fast _
theorem checked_abd : checkFamily (CellSet.ofList [a,b,d]) = true := checkFamily_eq_true_fast _
theorem checked_abe : checkFamily (CellSet.ofList [a,b,e]) = true := checkFamily_eq_true_fast _
theorem checked_abf : checkFamily (CellSet.ofList [a,b,f]) = true := checkFamily_eq_true_fast _
theorem checked_abg : checkFamily (CellSet.ofList [a,b,g]) = true := checkFamily_eq_true_fast _
theorem checked_abh : checkFamily (CellSet.ofList [a,b,h]) = true := checkFamily_eq_true_fast _
theorem checked_abi : checkFamily (CellSet.ofList [a,b,i]) = true := checkFamily_eq_true_fast _
theorem checked_abj : checkFamily (CellSet.ofList [a,b,j]) = true := checkFamily_eq_true_fast _
theorem checked_acd : checkFamily (CellSet.ofList [a,c,d]) = true := checkFamily_eq_true_fast _
theorem checked_ace : checkFamily (CellSet.ofList [a,c,e]) = true := checkFamily_eq_true_fast _
theorem checked_acf : checkFamily (CellSet.ofList [a,c,f]) = true := checkFamily_eq_true_fast _
theorem checked_acg : checkFamily (CellSet.ofList [a,c,g]) = true := checkFamily_eq_true_fast _
theorem checked_ach : checkFamily (CellSet.ofList [a,c,h]) = true := checkFamily_eq_true_fast _
theorem checked_aci : checkFamily (CellSet.ofList [a,c,i]) = true := checkFamily_eq_true_fast _
theorem checked_acj : checkFamily (CellSet.ofList [a,c,j]) = true := checkFamily_eq_true_fast _
theorem checked_ade : checkFamily (CellSet.ofList [a,d,e]) = true := checkFamily_eq_true_fast _
theorem checked_adf : checkFamily (CellSet.ofList [a,d,f]) = true := checkFamily_eq_true_fast _
theorem checked_adg : checkFamily (CellSet.ofList [a,d,g]) = true := checkFamily_eq_true_fast _
theorem checked_adh : checkFamily (CellSet.ofList [a,d,h]) = true := checkFamily_eq_true_fast _
theorem checked_adi : checkFamily (CellSet.ofList [a,d,i]) = true := checkFamily_eq_true_fast _
theorem checked_adj : checkFamily (CellSet.ofList [a,d,j]) = true := checkFamily_eq_true_fast _
theorem checked_aef : checkFamily (CellSet.ofList [a,e,f]) = true := checkFamily_eq_true_fast _
theorem checked_aeg : checkFamily (CellSet.ofList [a,e,g]) = true := checkFamily_eq_true_fast _
theorem checked_aeh : checkFamily (CellSet.ofList [a,e,h]) = true := checkFamily_eq_true_fast _
theorem checked_aei : checkFamily (CellSet.ofList [a,e,i]) = true := checkFamily_eq_true_fast _
theorem checked_aej : checkFamily (CellSet.ofList [a,e,j]) = true := checkFamily_eq_true_fast _
theorem checked_afg : checkFamily (CellSet.ofList [a,f,g]) = true := checkFamily_eq_true_fast _
theorem checked_afh : checkFamily (CellSet.ofList [a,f,h]) = true := checkFamily_eq_true_fast _
theorem checked_afi : checkFamily (CellSet.ofList [a,f,i]) = true := checkFamily_eq_true_fast _
theorem checked_afj : checkFamily (CellSet.ofList [a,f,j]) = true := checkFamily_eq_true_fast _
theorem checked_agh : checkFamily (CellSet.ofList [a,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_agi : checkFamily (CellSet.ofList [a,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_agj : checkFamily (CellSet.ofList [a,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_ahi : checkFamily (CellSet.ofList [a,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_ahj : checkFamily (CellSet.ofList [a,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_aij : checkFamily (CellSet.ofList [a,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_bcd : checkFamily (CellSet.ofList [b,c,d]) = true := checkFamily_eq_true_fast _
theorem checked_bce : checkFamily (CellSet.ofList [b,c,e]) = true := checkFamily_eq_true_fast _
theorem checked_bcf : checkFamily (CellSet.ofList [b,c,f]) = true := checkFamily_eq_true_fast _
theorem checked_bcg : checkFamily (CellSet.ofList [b,c,g]) = true := checkFamily_eq_true_fast _
theorem checked_bch : checkFamily (CellSet.ofList [b,c,h]) = true := checkFamily_eq_true_fast _
theorem checked_bci : checkFamily (CellSet.ofList [b,c,i]) = true := checkFamily_eq_true_fast _
theorem checked_bcj : checkFamily (CellSet.ofList [b,c,j]) = true := checkFamily_eq_true_fast _
theorem checked_bde : checkFamily (CellSet.ofList [b,d,e]) = true := checkFamily_eq_true_fast _
theorem checked_bdf : checkFamily (CellSet.ofList [b,d,f]) = true := checkFamily_eq_true_fast _
theorem checked_bdg : checkFamily (CellSet.ofList [b,d,g]) = true := checkFamily_eq_true_fast _
theorem checked_bdh : checkFamily (CellSet.ofList [b,d,h]) = true := checkFamily_eq_true_fast _
theorem checked_bdi : checkFamily (CellSet.ofList [b,d,i]) = true := checkFamily_eq_true_fast _
theorem checked_bdj : checkFamily (CellSet.ofList [b,d,j]) = true := checkFamily_eq_true_fast _
theorem checked_bef : checkFamily (CellSet.ofList [b,e,f]) = true := checkFamily_eq_true_fast _
theorem checked_beg : checkFamily (CellSet.ofList [b,e,g]) = true := checkFamily_eq_true_fast _
theorem checked_beh : checkFamily (CellSet.ofList [b,e,h]) = true := checkFamily_eq_true_fast _
theorem checked_bei : checkFamily (CellSet.ofList [b,e,i]) = true := checkFamily_eq_true_fast _
theorem checked_bej : checkFamily (CellSet.ofList [b,e,j]) = true := checkFamily_eq_true_fast _
theorem checked_bfg : checkFamily (CellSet.ofList [b,f,g]) = true := checkFamily_eq_true_fast _
theorem checked_bfh : checkFamily (CellSet.ofList [b,f,h]) = true := checkFamily_eq_true_fast _
theorem checked_bfi : checkFamily (CellSet.ofList [b,f,i]) = true := checkFamily_eq_true_fast _
theorem checked_bfj : checkFamily (CellSet.ofList [b,f,j]) = true := checkFamily_eq_true_fast _
theorem checked_bgh : checkFamily (CellSet.ofList [b,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_bgi : checkFamily (CellSet.ofList [b,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_bgj : checkFamily (CellSet.ofList [b,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_bhi : checkFamily (CellSet.ofList [b,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_bhj : checkFamily (CellSet.ofList [b,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_bij : checkFamily (CellSet.ofList [b,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_cde : checkFamily (CellSet.ofList [c,d,e]) = true := checkFamily_eq_true_fast _
theorem checked_cdf : checkFamily (CellSet.ofList [c,d,f]) = true := checkFamily_eq_true_fast _
theorem checked_cdg : checkFamily (CellSet.ofList [c,d,g]) = true := checkFamily_eq_true_fast _
theorem checked_cdh : checkFamily (CellSet.ofList [c,d,h]) = true := checkFamily_eq_true_fast _
theorem checked_cdi : checkFamily (CellSet.ofList [c,d,i]) = true := checkFamily_eq_true_fast _
theorem checked_cdj : checkFamily (CellSet.ofList [c,d,j]) = true := checkFamily_eq_true_fast _
theorem checked_cef : checkFamily (CellSet.ofList [c,e,f]) = true := checkFamily_eq_true_fast _
theorem checked_ceg : checkFamily (CellSet.ofList [c,e,g]) = true := checkFamily_eq_true_fast _
theorem checked_ceh : checkFamily (CellSet.ofList [c,e,h]) = true := checkFamily_eq_true_fast _
theorem checked_cei : checkFamily (CellSet.ofList [c,e,i]) = true := checkFamily_eq_true_fast _
theorem checked_cej : checkFamily (CellSet.ofList [c,e,j]) = true := checkFamily_eq_true_fast _
theorem checked_cfg : checkFamily (CellSet.ofList [c,f,g]) = true := checkFamily_eq_true_fast _
theorem checked_cfh : checkFamily (CellSet.ofList [c,f,h]) = true := checkFamily_eq_true_fast _
theorem checked_cfi : checkFamily (CellSet.ofList [c,f,i]) = true := checkFamily_eq_true_fast _
theorem checked_cfj : checkFamily (CellSet.ofList [c,f,j]) = true := checkFamily_eq_true_fast _
theorem checked_cgh : checkFamily (CellSet.ofList [c,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_cgi : checkFamily (CellSet.ofList [c,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_cgj : checkFamily (CellSet.ofList [c,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_chi : checkFamily (CellSet.ofList [c,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_chj : checkFamily (CellSet.ofList [c,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_cij : checkFamily (CellSet.ofList [c,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_def : checkFamily (CellSet.ofList [d,e,f]) = true := checkFamily_eq_true_fast _
theorem checked_deg : checkFamily (CellSet.ofList [d,e,g]) = true := checkFamily_eq_true_fast _
theorem checked_deh : checkFamily (CellSet.ofList [d,e,h]) = true := checkFamily_eq_true_fast _
theorem checked_dei : checkFamily (CellSet.ofList [d,e,i]) = true := checkFamily_eq_true_fast _
theorem checked_dej : checkFamily (CellSet.ofList [d,e,j]) = true := checkFamily_eq_true_fast _
theorem checked_dfg : checkFamily (CellSet.ofList [d,f,g]) = true := checkFamily_eq_true_fast _
theorem checked_dfh : checkFamily (CellSet.ofList [d,f,h]) = true := checkFamily_eq_true_fast _
theorem checked_dfi : checkFamily (CellSet.ofList [d,f,i]) = true := checkFamily_eq_true_fast _
theorem checked_dfj : checkFamily (CellSet.ofList [d,f,j]) = true := checkFamily_eq_true_fast _
theorem checked_dgh : checkFamily (CellSet.ofList [d,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_dgi : checkFamily (CellSet.ofList [d,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_dgj : checkFamily (CellSet.ofList [d,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_dhi : checkFamily (CellSet.ofList [d,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_dhj : checkFamily (CellSet.ofList [d,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_dij : checkFamily (CellSet.ofList [d,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_efg : checkFamily (CellSet.ofList [e,f,g]) = true := checkFamily_eq_true_fast _
theorem checked_efh : checkFamily (CellSet.ofList [e,f,h]) = true := checkFamily_eq_true_fast _
theorem checked_efi : checkFamily (CellSet.ofList [e,f,i]) = true := checkFamily_eq_true_fast _
theorem checked_efj : checkFamily (CellSet.ofList [e,f,j]) = true := checkFamily_eq_true_fast _
theorem checked_egh : checkFamily (CellSet.ofList [e,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_egi : checkFamily (CellSet.ofList [e,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_egj : checkFamily (CellSet.ofList [e,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_ehi : checkFamily (CellSet.ofList [e,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_ehj : checkFamily (CellSet.ofList [e,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_eij : checkFamily (CellSet.ofList [e,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_fgh : checkFamily (CellSet.ofList [f,g,h]) = true := checkFamily_eq_true_fast _
theorem checked_fgi : checkFamily (CellSet.ofList [f,g,i]) = true := checkFamily_eq_true_fast _
theorem checked_fgj : checkFamily (CellSet.ofList [f,g,j]) = true := checkFamily_eq_true_fast _
theorem checked_fhi : checkFamily (CellSet.ofList [f,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_fhj : checkFamily (CellSet.ofList [f,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_fij : checkFamily (CellSet.ofList [f,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_ghi : checkFamily (CellSet.ofList [g,h,i]) = true := checkFamily_eq_true_fast _
theorem checked_ghj : checkFamily (CellSet.ofList [g,h,j]) = true := checkFamily_eq_true_fast _
theorem checked_gij : checkFamily (CellSet.ofList [g,i,j]) = true := checkFamily_eq_true_fast _
theorem checked_hij : checkFamily (CellSet.ofList [h,i,j]) = true := checkFamily_eq_true_fast _

def blackWords : List (List Cell10) :=
  [[a,b,c],
   [a,b,d],
   [a,b,e],
   [a,b,f],
   [a,b,g],
   [a,b,h],
   [a,b,i],
   [a,b,j],
   [a,c,d],
   [a,c,e],
   [a,c,f],
   [a,c,g],
   [a,c,h],
   [a,c,i],
   [a,c,j],
   [a,d,e],
   [a,d,f],
   [a,d,g],
   [a,d,h],
   [a,d,i],
   [a,d,j],
   [a,e,f],
   [a,e,g],
   [a,e,h],
   [a,e,i],
   [a,e,j],
   [a,f,g],
   [a,f,h],
   [a,f,i],
   [a,f,j],
   [a,g,h],
   [a,g,i],
   [a,g,j],
   [a,h,i],
   [a,h,j],
   [a,i,j],
   [b,c,d],
   [b,c,e],
   [b,c,f],
   [b,c,g],
   [b,c,h],
   [b,c,i],
   [b,c,j],
   [b,d,e],
   [b,d,f],
   [b,d,g],
   [b,d,h],
   [b,d,i],
   [b,d,j],
   [b,e,f],
   [b,e,g],
   [b,e,h],
   [b,e,i],
   [b,e,j],
   [b,f,g],
   [b,f,h],
   [b,f,i],
   [b,f,j],
   [b,g,h],
   [b,g,i],
   [b,g,j],
   [b,h,i],
   [b,h,j],
   [b,i,j],
   [c,d,e],
   [c,d,f],
   [c,d,g],
   [c,d,h],
   [c,d,i],
   [c,d,j],
   [c,e,f],
   [c,e,g],
   [c,e,h],
   [c,e,i],
   [c,e,j],
   [c,f,g],
   [c,f,h],
   [c,f,i],
   [c,f,j],
   [c,g,h],
   [c,g,i],
   [c,g,j],
   [c,h,i],
   [c,h,j],
   [c,i,j],
   [d,e,f],
   [d,e,g],
   [d,e,h],
   [d,e,i],
   [d,e,j],
   [d,f,g],
   [d,f,h],
   [d,f,i],
   [d,f,j],
   [d,g,h],
   [d,g,i],
   [d,g,j],
   [d,h,i],
   [d,h,j],
   [d,i,j],
   [e,f,g],
   [e,f,h],
   [e,f,i],
   [e,f,j],
   [e,g,h],
   [e,g,i],
   [e,g,j],
   [e,h,i],
   [e,h,j],
   [e,i,j],
   [f,g,h],
   [f,g,i],
   [f,g,j],
   [f,h,i],
   [f,h,j],
   [f,i,j],
   [g,h,i],
   [g,h,j],
   [g,i,j],
   [h,i,j]]

theorem tripleWords_eq : XFoundation.tripleWords = blackWords := by decide

theorem checked_all : (blackWords.map CellSet.ofList).all checkFamily = true := by
  simp only [blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    checked_abc, checked_abd, checked_abe, checked_abf, checked_abg, checked_abh, checked_abi, checked_abj, checked_acd, checked_ace, checked_acf, checked_acg, checked_ach, checked_aci, checked_acj, checked_ade, checked_adf, checked_adg, checked_adh, checked_adi, checked_adj, checked_aef, checked_aeg, checked_aeh, checked_aei, checked_aej, checked_afg, checked_afh, checked_afi, checked_afj, checked_agh, checked_agi, checked_agj, checked_ahi, checked_ahj, checked_aij, checked_bcd, checked_bce, checked_bcf, checked_bcg, checked_bch, checked_bci, checked_bcj, checked_bde, checked_bdf, checked_bdg, checked_bdh, checked_bdi, checked_bdj, checked_bef, checked_beg, checked_beh, checked_bei, checked_bej, checked_bfg, checked_bfh, checked_bfi, checked_bfj, checked_bgh, checked_bgi, checked_bgj, checked_bhi, checked_bhj, checked_bij, checked_cde, checked_cdf, checked_cdg, checked_cdh, checked_cdi, checked_cdj, checked_cef, checked_ceg, checked_ceh, checked_cei, checked_cej, checked_cfg, checked_cfh, checked_cfi, checked_cfj, checked_cgh, checked_cgi, checked_cgj, checked_chi, checked_chj, checked_cij, checked_def, checked_deg, checked_deh, checked_dei, checked_dej, checked_dfg, checked_dfh, checked_dfi, checked_dfj, checked_dgh, checked_dgi, checked_dgj, checked_dhi, checked_dhj, checked_dij, checked_efg, checked_efh, checked_efi, checked_efj, checked_egh, checked_egi, checked_egj, checked_ehi, checked_ehj, checked_eij, checked_fgh, checked_fgi, checked_fgj, checked_fhi, checked_fhj, checked_fij, checked_ghi, checked_ghj, checked_gij, checked_hij, Bool.true_and]

theorem checked_family (black : CellSet) (member : black ∈ XFoundation.triples) :
    checkFamily black = true := by
  have all : XFoundation.triples.all checkFamily = true := by
    rw [XFoundation.triples, tripleWords_eq]
    exact checked_all
  exact (List.all_eq_true.mp all) black member

end Abalone.ImmediateWin