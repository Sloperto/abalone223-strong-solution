import Abalone.DistanceColorSymmetry

/-! Kernel check of the eight-image representative distance certificate: at every
live board whose index is least among its eight images, both tables are
constant on its orbit (`orbitOK`) and the one-step distance check holds. Only
those boards generate successors; every other board is only tested for being
a representative. -/

namespace Abalone.DistanceSymmetry
open AbstractGame Abalone.Cell10

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem orb_abc : repFamilyO (CellSet.ofList [a,b,c]) = true := by decide +kernel
theorem orb_abd : repFamilyO (CellSet.ofList [a,b,d]) = true := by decide +kernel
theorem orb_abe : repFamilyO (CellSet.ofList [a,b,e]) = true := by decide +kernel
theorem orb_abf : repFamilyO (CellSet.ofList [a,b,f]) = true := by decide +kernel
theorem orb_abg : repFamilyO (CellSet.ofList [a,b,g]) = true := by decide +kernel
theorem orb_abh : repFamilyO (CellSet.ofList [a,b,h]) = true := by decide +kernel
theorem orb_abi : repFamilyO (CellSet.ofList [a,b,i]) = true := by decide +kernel
theorem orb_abj : repFamilyO (CellSet.ofList [a,b,j]) = true := by decide +kernel
theorem orb_acd : repFamilyO (CellSet.ofList [a,c,d]) = true := by decide +kernel
theorem orb_ace : repFamilyO (CellSet.ofList [a,c,e]) = true := by decide +kernel
theorem orb_acf : repFamilyO (CellSet.ofList [a,c,f]) = true := by decide +kernel
theorem orb_acg : repFamilyO (CellSet.ofList [a,c,g]) = true := by decide +kernel
theorem orb_ach : repFamilyO (CellSet.ofList [a,c,h]) = true := by decide +kernel
theorem orb_aci : repFamilyO (CellSet.ofList [a,c,i]) = true := by decide +kernel
theorem orb_acj : repFamilyO (CellSet.ofList [a,c,j]) = true := by decide +kernel
theorem orb_ade : repFamilyO (CellSet.ofList [a,d,e]) = true := by decide +kernel
theorem orb_adf : repFamilyO (CellSet.ofList [a,d,f]) = true := by decide +kernel
theorem orb_adg : repFamilyO (CellSet.ofList [a,d,g]) = true := by decide +kernel
theorem orb_adh : repFamilyO (CellSet.ofList [a,d,h]) = true := by decide +kernel
theorem orb_adi : repFamilyO (CellSet.ofList [a,d,i]) = true := by decide +kernel
theorem orb_adj : repFamilyO (CellSet.ofList [a,d,j]) = true := by decide +kernel
theorem orb_aef : repFamilyO (CellSet.ofList [a,e,f]) = true := by decide +kernel
theorem orb_aeg : repFamilyO (CellSet.ofList [a,e,g]) = true := by decide +kernel
theorem orb_aeh : repFamilyO (CellSet.ofList [a,e,h]) = true := by decide +kernel
theorem orb_aei : repFamilyO (CellSet.ofList [a,e,i]) = true := by decide +kernel
theorem orb_aej : repFamilyO (CellSet.ofList [a,e,j]) = true := by decide +kernel
theorem orb_afg : repFamilyO (CellSet.ofList [a,f,g]) = true := by decide +kernel
theorem orb_afh : repFamilyO (CellSet.ofList [a,f,h]) = true := by decide +kernel
theorem orb_afi : repFamilyO (CellSet.ofList [a,f,i]) = true := by decide +kernel
theorem orb_afj : repFamilyO (CellSet.ofList [a,f,j]) = true := by decide +kernel
theorem orb_agh : repFamilyO (CellSet.ofList [a,g,h]) = true := by decide +kernel
theorem orb_agi : repFamilyO (CellSet.ofList [a,g,i]) = true := by decide +kernel
theorem orb_agj : repFamilyO (CellSet.ofList [a,g,j]) = true := by decide +kernel
theorem orb_ahi : repFamilyO (CellSet.ofList [a,h,i]) = true := by decide +kernel
theorem orb_ahj : repFamilyO (CellSet.ofList [a,h,j]) = true := by decide +kernel
theorem orb_aij : repFamilyO (CellSet.ofList [a,i,j]) = true := by decide +kernel
theorem orb_bcd : repFamilyO (CellSet.ofList [b,c,d]) = true := by decide +kernel
theorem orb_bce : repFamilyO (CellSet.ofList [b,c,e]) = true := by decide +kernel
theorem orb_bcf : repFamilyO (CellSet.ofList [b,c,f]) = true := by decide +kernel
theorem orb_bcg : repFamilyO (CellSet.ofList [b,c,g]) = true := by decide +kernel
theorem orb_bch : repFamilyO (CellSet.ofList [b,c,h]) = true := by decide +kernel
theorem orb_bci : repFamilyO (CellSet.ofList [b,c,i]) = true := by decide +kernel
theorem orb_bcj : repFamilyO (CellSet.ofList [b,c,j]) = true := by decide +kernel
theorem orb_bde : repFamilyO (CellSet.ofList [b,d,e]) = true := by decide +kernel
theorem orb_bdf : repFamilyO (CellSet.ofList [b,d,f]) = true := by decide +kernel
theorem orb_bdg : repFamilyO (CellSet.ofList [b,d,g]) = true := by decide +kernel
theorem orb_bdh : repFamilyO (CellSet.ofList [b,d,h]) = true := by decide +kernel
theorem orb_bdi : repFamilyO (CellSet.ofList [b,d,i]) = true := by decide +kernel
theorem orb_bdj : repFamilyO (CellSet.ofList [b,d,j]) = true := by decide +kernel
theorem orb_bef : repFamilyO (CellSet.ofList [b,e,f]) = true := by decide +kernel
theorem orb_beg : repFamilyO (CellSet.ofList [b,e,g]) = true := by decide +kernel
theorem orb_beh : repFamilyO (CellSet.ofList [b,e,h]) = true := by decide +kernel
theorem orb_bei : repFamilyO (CellSet.ofList [b,e,i]) = true := by decide +kernel
theorem orb_bej : repFamilyO (CellSet.ofList [b,e,j]) = true := by decide +kernel
theorem orb_bfg : repFamilyO (CellSet.ofList [b,f,g]) = true := by decide +kernel
theorem orb_bfh : repFamilyO (CellSet.ofList [b,f,h]) = true := by decide +kernel
theorem orb_bfi : repFamilyO (CellSet.ofList [b,f,i]) = true := by decide +kernel
theorem orb_bfj : repFamilyO (CellSet.ofList [b,f,j]) = true := by decide +kernel
theorem orb_bgh : repFamilyO (CellSet.ofList [b,g,h]) = true := by decide +kernel
theorem orb_bgi : repFamilyO (CellSet.ofList [b,g,i]) = true := by decide +kernel
theorem orb_bgj : repFamilyO (CellSet.ofList [b,g,j]) = true := by decide +kernel
theorem orb_bhi : repFamilyO (CellSet.ofList [b,h,i]) = true := by decide +kernel
theorem orb_bhj : repFamilyO (CellSet.ofList [b,h,j]) = true := by decide +kernel
theorem orb_bij : repFamilyO (CellSet.ofList [b,i,j]) = true := by decide +kernel
theorem orb_cde : repFamilyO (CellSet.ofList [c,d,e]) = true := by decide +kernel
theorem orb_cdf : repFamilyO (CellSet.ofList [c,d,f]) = true := by decide +kernel
theorem orb_cdg : repFamilyO (CellSet.ofList [c,d,g]) = true := by decide +kernel
theorem orb_cdh : repFamilyO (CellSet.ofList [c,d,h]) = true := by decide +kernel
theorem orb_cdi : repFamilyO (CellSet.ofList [c,d,i]) = true := by decide +kernel
theorem orb_cdj : repFamilyO (CellSet.ofList [c,d,j]) = true := by decide +kernel
theorem orb_cef : repFamilyO (CellSet.ofList [c,e,f]) = true := by decide +kernel
theorem orb_ceg : repFamilyO (CellSet.ofList [c,e,g]) = true := by decide +kernel
theorem orb_ceh : repFamilyO (CellSet.ofList [c,e,h]) = true := by decide +kernel
theorem orb_cei : repFamilyO (CellSet.ofList [c,e,i]) = true := by decide +kernel
theorem orb_cej : repFamilyO (CellSet.ofList [c,e,j]) = true := by decide +kernel
theorem orb_cfg : repFamilyO (CellSet.ofList [c,f,g]) = true := by decide +kernel
theorem orb_cfh : repFamilyO (CellSet.ofList [c,f,h]) = true := by decide +kernel
theorem orb_cfi : repFamilyO (CellSet.ofList [c,f,i]) = true := by decide +kernel
theorem orb_cfj : repFamilyO (CellSet.ofList [c,f,j]) = true := by decide +kernel
theorem orb_cgh : repFamilyO (CellSet.ofList [c,g,h]) = true := by decide +kernel
theorem orb_cgi : repFamilyO (CellSet.ofList [c,g,i]) = true := by decide +kernel
theorem orb_cgj : repFamilyO (CellSet.ofList [c,g,j]) = true := by decide +kernel
theorem orb_chi : repFamilyO (CellSet.ofList [c,h,i]) = true := by decide +kernel
theorem orb_chj : repFamilyO (CellSet.ofList [c,h,j]) = true := by decide +kernel
theorem orb_cij : repFamilyO (CellSet.ofList [c,i,j]) = true := by decide +kernel
theorem orb_def : repFamilyO (CellSet.ofList [d,e,f]) = true := by decide +kernel
theorem orb_deg : repFamilyO (CellSet.ofList [d,e,g]) = true := by decide +kernel
theorem orb_deh : repFamilyO (CellSet.ofList [d,e,h]) = true := by decide +kernel
theorem orb_dei : repFamilyO (CellSet.ofList [d,e,i]) = true := by decide +kernel
theorem orb_dej : repFamilyO (CellSet.ofList [d,e,j]) = true := by decide +kernel
theorem orb_dfg : repFamilyO (CellSet.ofList [d,f,g]) = true := by decide +kernel
theorem orb_dfh : repFamilyO (CellSet.ofList [d,f,h]) = true := by decide +kernel
theorem orb_dfi : repFamilyO (CellSet.ofList [d,f,i]) = true := by decide +kernel
theorem orb_dfj : repFamilyO (CellSet.ofList [d,f,j]) = true := by decide +kernel
theorem orb_dgh : repFamilyO (CellSet.ofList [d,g,h]) = true := by decide +kernel
theorem orb_dgi : repFamilyO (CellSet.ofList [d,g,i]) = true := by decide +kernel
theorem orb_dgj : repFamilyO (CellSet.ofList [d,g,j]) = true := by decide +kernel
theorem orb_dhi : repFamilyO (CellSet.ofList [d,h,i]) = true := by decide +kernel
theorem orb_dhj : repFamilyO (CellSet.ofList [d,h,j]) = true := by decide +kernel
theorem orb_dij : repFamilyO (CellSet.ofList [d,i,j]) = true := by decide +kernel
theorem orb_efg : repFamilyO (CellSet.ofList [e,f,g]) = true := by decide +kernel
theorem orb_efh : repFamilyO (CellSet.ofList [e,f,h]) = true := by decide +kernel
theorem orb_efi : repFamilyO (CellSet.ofList [e,f,i]) = true := by decide +kernel
theorem orb_efj : repFamilyO (CellSet.ofList [e,f,j]) = true := by decide +kernel
theorem orb_egh : repFamilyO (CellSet.ofList [e,g,h]) = true := by decide +kernel
theorem orb_egi : repFamilyO (CellSet.ofList [e,g,i]) = true := by decide +kernel
theorem orb_egj : repFamilyO (CellSet.ofList [e,g,j]) = true := by decide +kernel
theorem orb_ehi : repFamilyO (CellSet.ofList [e,h,i]) = true := by decide +kernel
theorem orb_ehj : repFamilyO (CellSet.ofList [e,h,j]) = true := by decide +kernel
theorem orb_eij : repFamilyO (CellSet.ofList [e,i,j]) = true := by decide +kernel
theorem orb_fgh : repFamilyO (CellSet.ofList [f,g,h]) = true := by decide +kernel
theorem orb_fgi : repFamilyO (CellSet.ofList [f,g,i]) = true := by decide +kernel
theorem orb_fgj : repFamilyO (CellSet.ofList [f,g,j]) = true := by decide +kernel
theorem orb_fhi : repFamilyO (CellSet.ofList [f,h,i]) = true := by decide +kernel
theorem orb_fhj : repFamilyO (CellSet.ofList [f,h,j]) = true := by decide +kernel
theorem orb_fij : repFamilyO (CellSet.ofList [f,i,j]) = true := by decide +kernel
theorem orb_ghi : repFamilyO (CellSet.ofList [g,h,i]) = true := by decide +kernel
theorem orb_ghj : repFamilyO (CellSet.ofList [g,h,j]) = true := by decide +kernel
theorem orb_gij : repFamilyO (CellSet.ofList [g,i,j]) = true := by decide +kernel
theorem orb_hij : repFamilyO (CellSet.ofList [h,i,j]) = true := by decide +kernel

theorem orb_all : (BoardImages.blackWords.map CellSet.ofList).all repFamilyO = true := by
  simp only [BoardImages.blackWords, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    orb_abc, orb_abd, orb_abe, orb_abf, orb_abg, orb_abh, orb_abi, orb_abj, orb_acd, orb_ace, orb_acf, orb_acg, orb_ach, orb_aci, orb_acj, orb_ade, orb_adf, orb_adg, orb_adh, orb_adi, orb_adj, orb_aef, orb_aeg, orb_aeh, orb_aei, orb_aej, orb_afg, orb_afh, orb_afi, orb_afj, orb_agh, orb_agi, orb_agj, orb_ahi, orb_ahj, orb_aij, orb_bcd, orb_bce, orb_bcf, orb_bcg, orb_bch, orb_bci, orb_bcj, orb_bde, orb_bdf, orb_bdg, orb_bdh, orb_bdi, orb_bdj, orb_bef, orb_beg, orb_beh, orb_bei, orb_bej, orb_bfg, orb_bfh, orb_bfi, orb_bfj, orb_bgh, orb_bgi, orb_bgj, orb_bhi, orb_bhj, orb_bij, orb_cde, orb_cdf, orb_cdg, orb_cdh, orb_cdi, orb_cdj, orb_cef, orb_ceg, orb_ceh, orb_cei, orb_cej, orb_cfg, orb_cfh, orb_cfi, orb_cfj, orb_cgh, orb_cgi, orb_cgj, orb_chi, orb_chj, orb_cij, orb_def, orb_deg, orb_deh, orb_dei, orb_dej, orb_dfg, orb_dfh, orb_dfi, orb_dfj, orb_dgh, orb_dgi, orb_dgj, orb_dhi, orb_dhj, orb_dij, orb_efg, orb_efh, orb_efi, orb_efj, orb_egh, orb_egi, orb_egj, orb_ehi, orb_ehj, orb_eij, orb_fgh, orb_fgi, orb_fgj, orb_fhi, orb_fhj, orb_fij, orb_ghi, orb_ghj, orb_gij, orb_hij, Bool.true_and]

theorem orb_family (black : CellSet) (member : black ∈ XFoundation.triples) :
    repFamilyO black = true := by
  have all : XFoundation.triples.all repFamilyO = true := by
    rw [XFoundation.triples, BoardImages.tripleWords_eq]
    exact orb_all
  exact (List.all_eq_true.mp all) black member

end Abalone.DistanceSymmetry
