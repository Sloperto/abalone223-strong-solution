import Abalone.LevelSymmetry

/-! Kernel check of the eight-image representative level certificate: at every
live board whose index is least among its eight images, the level table and the
base predicates are constant on its orbit (`orbitConst keyL`) and the one-step
level check holds. Only those boards generate successors. -/

namespace Abalone.LevelSymmetry
open AbstractGame Abalone.Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem lrep_abc : repFamilyL (CellSet.ofList [a,b,c]) = true := by decide +kernel
theorem lrep_abd : repFamilyL (CellSet.ofList [a,b,d]) = true := by decide +kernel
theorem lrep_abe : repFamilyL (CellSet.ofList [a,b,e]) = true := by decide +kernel
theorem lrep_abf : repFamilyL (CellSet.ofList [a,b,f]) = true := by decide +kernel
theorem lrep_abg : repFamilyL (CellSet.ofList [a,b,g]) = true := by decide +kernel
theorem lrep_abh : repFamilyL (CellSet.ofList [a,b,h]) = true := by decide +kernel
theorem lrep_abi : repFamilyL (CellSet.ofList [a,b,i]) = true := by decide +kernel
theorem lrep_abj : repFamilyL (CellSet.ofList [a,b,j]) = true := by decide +kernel
theorem lrep_acd : repFamilyL (CellSet.ofList [a,c,d]) = true := by decide +kernel
theorem lrep_ace : repFamilyL (CellSet.ofList [a,c,e]) = true := by decide +kernel
theorem lrep_acf : repFamilyL (CellSet.ofList [a,c,f]) = true := by decide +kernel
theorem lrep_acg : repFamilyL (CellSet.ofList [a,c,g]) = true := by decide +kernel
theorem lrep_ach : repFamilyL (CellSet.ofList [a,c,h]) = true := by decide +kernel
theorem lrep_aci : repFamilyL (CellSet.ofList [a,c,i]) = true := by decide +kernel
theorem lrep_acj : repFamilyL (CellSet.ofList [a,c,j]) = true := by decide +kernel
theorem lrep_ade : repFamilyL (CellSet.ofList [a,d,e]) = true := by decide +kernel
theorem lrep_adf : repFamilyL (CellSet.ofList [a,d,f]) = true := by decide +kernel
theorem lrep_adg : repFamilyL (CellSet.ofList [a,d,g]) = true := by decide +kernel
theorem lrep_adh : repFamilyL (CellSet.ofList [a,d,h]) = true := by decide +kernel
theorem lrep_adi : repFamilyL (CellSet.ofList [a,d,i]) = true := by decide +kernel
theorem lrep_adj : repFamilyL (CellSet.ofList [a,d,j]) = true := by decide +kernel
theorem lrep_aef : repFamilyL (CellSet.ofList [a,e,f]) = true := by decide +kernel
theorem lrep_aeg : repFamilyL (CellSet.ofList [a,e,g]) = true := by decide +kernel
theorem lrep_aeh : repFamilyL (CellSet.ofList [a,e,h]) = true := by decide +kernel
theorem lrep_aei : repFamilyL (CellSet.ofList [a,e,i]) = true := by decide +kernel
theorem lrep_aej : repFamilyL (CellSet.ofList [a,e,j]) = true := by decide +kernel
theorem lrep_afg : repFamilyL (CellSet.ofList [a,f,g]) = true := by decide +kernel
theorem lrep_afh : repFamilyL (CellSet.ofList [a,f,h]) = true := by decide +kernel
theorem lrep_afi : repFamilyL (CellSet.ofList [a,f,i]) = true := by decide +kernel
theorem lrep_afj : repFamilyL (CellSet.ofList [a,f,j]) = true := by decide +kernel
theorem lrep_agh : repFamilyL (CellSet.ofList [a,g,h]) = true := by decide +kernel
theorem lrep_agi : repFamilyL (CellSet.ofList [a,g,i]) = true := by decide +kernel
theorem lrep_agj : repFamilyL (CellSet.ofList [a,g,j]) = true := by decide +kernel
theorem lrep_ahi : repFamilyL (CellSet.ofList [a,h,i]) = true := by decide +kernel
theorem lrep_ahj : repFamilyL (CellSet.ofList [a,h,j]) = true := by decide +kernel
theorem lrep_aij : repFamilyL (CellSet.ofList [a,i,j]) = true := by decide +kernel
theorem lrep_bcd : repFamilyL (CellSet.ofList [b,c,d]) = true := by decide +kernel
theorem lrep_bce : repFamilyL (CellSet.ofList [b,c,e]) = true := by decide +kernel
theorem lrep_bcf : repFamilyL (CellSet.ofList [b,c,f]) = true := by decide +kernel
theorem lrep_bcg : repFamilyL (CellSet.ofList [b,c,g]) = true := by decide +kernel
theorem lrep_bch : repFamilyL (CellSet.ofList [b,c,h]) = true := by decide +kernel
theorem lrep_bci : repFamilyL (CellSet.ofList [b,c,i]) = true := by decide +kernel
theorem lrep_bcj : repFamilyL (CellSet.ofList [b,c,j]) = true := by decide +kernel
theorem lrep_bde : repFamilyL (CellSet.ofList [b,d,e]) = true := by decide +kernel
theorem lrep_bdf : repFamilyL (CellSet.ofList [b,d,f]) = true := by decide +kernel
theorem lrep_bdg : repFamilyL (CellSet.ofList [b,d,g]) = true := by decide +kernel
theorem lrep_bdh : repFamilyL (CellSet.ofList [b,d,h]) = true := by decide +kernel
theorem lrep_bdi : repFamilyL (CellSet.ofList [b,d,i]) = true := by decide +kernel
theorem lrep_bdj : repFamilyL (CellSet.ofList [b,d,j]) = true := by decide +kernel
theorem lrep_bef : repFamilyL (CellSet.ofList [b,e,f]) = true := by decide +kernel
theorem lrep_beg : repFamilyL (CellSet.ofList [b,e,g]) = true := by decide +kernel
theorem lrep_beh : repFamilyL (CellSet.ofList [b,e,h]) = true := by decide +kernel
theorem lrep_bei : repFamilyL (CellSet.ofList [b,e,i]) = true := by decide +kernel
theorem lrep_bej : repFamilyL (CellSet.ofList [b,e,j]) = true := by decide +kernel
theorem lrep_bfg : repFamilyL (CellSet.ofList [b,f,g]) = true := by decide +kernel
theorem lrep_bfh : repFamilyL (CellSet.ofList [b,f,h]) = true := by decide +kernel
theorem lrep_bfi : repFamilyL (CellSet.ofList [b,f,i]) = true := by decide +kernel
theorem lrep_bfj : repFamilyL (CellSet.ofList [b,f,j]) = true := by decide +kernel
theorem lrep_bgh : repFamilyL (CellSet.ofList [b,g,h]) = true := by decide +kernel
theorem lrep_bgi : repFamilyL (CellSet.ofList [b,g,i]) = true := by decide +kernel
theorem lrep_bgj : repFamilyL (CellSet.ofList [b,g,j]) = true := by decide +kernel
theorem lrep_bhi : repFamilyL (CellSet.ofList [b,h,i]) = true := by decide +kernel
theorem lrep_bhj : repFamilyL (CellSet.ofList [b,h,j]) = true := by decide +kernel
theorem lrep_bij : repFamilyL (CellSet.ofList [b,i,j]) = true := by decide +kernel
theorem lrep_cde : repFamilyL (CellSet.ofList [c,d,e]) = true := by decide +kernel
theorem lrep_cdf : repFamilyL (CellSet.ofList [c,d,f]) = true := by decide +kernel
theorem lrep_cdg : repFamilyL (CellSet.ofList [c,d,g]) = true := by decide +kernel
theorem lrep_cdh : repFamilyL (CellSet.ofList [c,d,h]) = true := by decide +kernel
theorem lrep_cdi : repFamilyL (CellSet.ofList [c,d,i]) = true := by decide +kernel
theorem lrep_cdj : repFamilyL (CellSet.ofList [c,d,j]) = true := by decide +kernel
theorem lrep_cef : repFamilyL (CellSet.ofList [c,e,f]) = true := by decide +kernel
theorem lrep_ceg : repFamilyL (CellSet.ofList [c,e,g]) = true := by decide +kernel
theorem lrep_ceh : repFamilyL (CellSet.ofList [c,e,h]) = true := by decide +kernel
theorem lrep_cei : repFamilyL (CellSet.ofList [c,e,i]) = true := by decide +kernel
theorem lrep_cej : repFamilyL (CellSet.ofList [c,e,j]) = true := by decide +kernel
theorem lrep_cfg : repFamilyL (CellSet.ofList [c,f,g]) = true := by decide +kernel
theorem lrep_cfh : repFamilyL (CellSet.ofList [c,f,h]) = true := by decide +kernel
theorem lrep_cfi : repFamilyL (CellSet.ofList [c,f,i]) = true := by decide +kernel
theorem lrep_cfj : repFamilyL (CellSet.ofList [c,f,j]) = true := by decide +kernel
theorem lrep_cgh : repFamilyL (CellSet.ofList [c,g,h]) = true := by decide +kernel
theorem lrep_cgi : repFamilyL (CellSet.ofList [c,g,i]) = true := by decide +kernel
theorem lrep_cgj : repFamilyL (CellSet.ofList [c,g,j]) = true := by decide +kernel
theorem lrep_chi : repFamilyL (CellSet.ofList [c,h,i]) = true := by decide +kernel
theorem lrep_chj : repFamilyL (CellSet.ofList [c,h,j]) = true := by decide +kernel
theorem lrep_cij : repFamilyL (CellSet.ofList [c,i,j]) = true := by decide +kernel
theorem lrep_def : repFamilyL (CellSet.ofList [d,e,f]) = true := by decide +kernel
theorem lrep_deg : repFamilyL (CellSet.ofList [d,e,g]) = true := by decide +kernel
theorem lrep_deh : repFamilyL (CellSet.ofList [d,e,h]) = true := by decide +kernel
theorem lrep_dei : repFamilyL (CellSet.ofList [d,e,i]) = true := by decide +kernel
theorem lrep_dej : repFamilyL (CellSet.ofList [d,e,j]) = true := by decide +kernel
theorem lrep_dfg : repFamilyL (CellSet.ofList [d,f,g]) = true := by decide +kernel
theorem lrep_dfh : repFamilyL (CellSet.ofList [d,f,h]) = true := by decide +kernel
theorem lrep_dfi : repFamilyL (CellSet.ofList [d,f,i]) = true := by decide +kernel
theorem lrep_dfj : repFamilyL (CellSet.ofList [d,f,j]) = true := by decide +kernel
theorem lrep_dgh : repFamilyL (CellSet.ofList [d,g,h]) = true := by decide +kernel
theorem lrep_dgi : repFamilyL (CellSet.ofList [d,g,i]) = true := by decide +kernel
theorem lrep_dgj : repFamilyL (CellSet.ofList [d,g,j]) = true := by decide +kernel
theorem lrep_dhi : repFamilyL (CellSet.ofList [d,h,i]) = true := by decide +kernel
theorem lrep_dhj : repFamilyL (CellSet.ofList [d,h,j]) = true := by decide +kernel
theorem lrep_dij : repFamilyL (CellSet.ofList [d,i,j]) = true := by decide +kernel
theorem lrep_efg : repFamilyL (CellSet.ofList [e,f,g]) = true := by decide +kernel
theorem lrep_efh : repFamilyL (CellSet.ofList [e,f,h]) = true := by decide +kernel
theorem lrep_efi : repFamilyL (CellSet.ofList [e,f,i]) = true := by decide +kernel
theorem lrep_efj : repFamilyL (CellSet.ofList [e,f,j]) = true := by decide +kernel
theorem lrep_egh : repFamilyL (CellSet.ofList [e,g,h]) = true := by decide +kernel
theorem lrep_egi : repFamilyL (CellSet.ofList [e,g,i]) = true := by decide +kernel
theorem lrep_egj : repFamilyL (CellSet.ofList [e,g,j]) = true := by decide +kernel
theorem lrep_ehi : repFamilyL (CellSet.ofList [e,h,i]) = true := by decide +kernel
theorem lrep_ehj : repFamilyL (CellSet.ofList [e,h,j]) = true := by decide +kernel
theorem lrep_eij : repFamilyL (CellSet.ofList [e,i,j]) = true := by decide +kernel
theorem lrep_fgh : repFamilyL (CellSet.ofList [f,g,h]) = true := by decide +kernel
theorem lrep_fgi : repFamilyL (CellSet.ofList [f,g,i]) = true := by decide +kernel
theorem lrep_fgj : repFamilyL (CellSet.ofList [f,g,j]) = true := by decide +kernel
theorem lrep_fhi : repFamilyL (CellSet.ofList [f,h,i]) = true := by decide +kernel
theorem lrep_fhj : repFamilyL (CellSet.ofList [f,h,j]) = true := by decide +kernel
theorem lrep_fij : repFamilyL (CellSet.ofList [f,i,j]) = true := by decide +kernel
theorem lrep_ghi : repFamilyL (CellSet.ofList [g,h,i]) = true := by decide +kernel
theorem lrep_ghj : repFamilyL (CellSet.ofList [g,h,j]) = true := by decide +kernel
theorem lrep_gij : repFamilyL (CellSet.ofList [g,i,j]) = true := by decide +kernel
theorem lrep_hij : repFamilyL (CellSet.ofList [h,i,j]) = true := by decide +kernel

theorem lrep_all : (BoardImages.blackWords.map CellSet.ofList).all repFamilyL = true := by
  simp only [BoardImages.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    lrep_abc, lrep_abd, lrep_abe, lrep_abf, lrep_abg, lrep_abh, lrep_abi, lrep_abj, lrep_acd, lrep_ace, lrep_acf, lrep_acg, lrep_ach, lrep_aci, lrep_acj, lrep_ade, lrep_adf, lrep_adg, lrep_adh, lrep_adi, lrep_adj, lrep_aef, lrep_aeg, lrep_aeh, lrep_aei, lrep_aej, lrep_afg, lrep_afh, lrep_afi, lrep_afj, lrep_agh, lrep_agi, lrep_agj, lrep_ahi, lrep_ahj, lrep_aij, lrep_bcd, lrep_bce, lrep_bcf, lrep_bcg, lrep_bch, lrep_bci, lrep_bcj, lrep_bde, lrep_bdf, lrep_bdg, lrep_bdh, lrep_bdi, lrep_bdj, lrep_bef, lrep_beg, lrep_beh, lrep_bei, lrep_bej, lrep_bfg, lrep_bfh, lrep_bfi, lrep_bfj, lrep_bgh, lrep_bgi, lrep_bgj, lrep_bhi, lrep_bhj, lrep_bij, lrep_cde, lrep_cdf, lrep_cdg, lrep_cdh, lrep_cdi, lrep_cdj, lrep_cef, lrep_ceg, lrep_ceh, lrep_cei, lrep_cej, lrep_cfg, lrep_cfh, lrep_cfi, lrep_cfj, lrep_cgh, lrep_cgi, lrep_cgj, lrep_chi, lrep_chj, lrep_cij, lrep_def, lrep_deg, lrep_deh, lrep_dei, lrep_dej, lrep_dfg, lrep_dfh, lrep_dfi, lrep_dfj, lrep_dgh, lrep_dgi, lrep_dgj, lrep_dhi, lrep_dhj, lrep_dij, lrep_efg, lrep_efh, lrep_efi, lrep_efj, lrep_egh, lrep_egi, lrep_egj, lrep_ehi, lrep_ehj, lrep_eij, lrep_fgh, lrep_fgi, lrep_fgj, lrep_fhi, lrep_fhj, lrep_fij, lrep_ghi, lrep_ghj, lrep_gij, lrep_hij, Bool.true_and]

theorem lrep_family (black : CellSet) (member : black ∈ XFoundation.triples) :
    repFamilyL black = true := by
  have all : XFoundation.triples.all repFamilyL = true := by
    rw [XFoundation.triples, BoardImages.tripleWords_eq]
    exact lrep_all
  exact (List.all_eq_true.mp all) black member

end Abalone.LevelSymmetry
