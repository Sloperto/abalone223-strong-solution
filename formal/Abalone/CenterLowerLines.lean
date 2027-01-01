import Abalone.CenterLowerPairs
open AbstractGame Abalone Abalone.Cell10

/-! Black's immediate exit is a pattern on the board (2026-11-10).

On a live board with Black to move, Black ends the game at once exactly when two
Black marbles stand on a line behind a Gray marble at the edge: one of the
fourteen directed lines x-y-z of `edgeLines` (the seven lines a-b-c, a-e-i,
b-f-j, b-e-h, c-f-i, h-i-j and d-e-f-g, both ways; on d-e-f-g only the end cells
d and g can be pushed off). `noExit_iff` computes this on all 4,200 such boards.
With it, each row of the eight 3-ply tables of appendix C whose boundary is "no
immediate exit" is a check of the pattern on the row's board (`rows_clear`,
`row_good`). Eight Gray formations admit no exit at all (`safe_iff`,
`safe_noExit`). The pairs of `CenterLowerPairs` are the lines ending on Gray b, c,
i and b, c, f (`pairs_are_lines`). -/

namespace Abalone.CenterLowerLines
open Abalone.CenterLowerMap (Row Boundary noExit good1 t_bef_aci t_def_abi t_deg_afj t_dfg_bej
  t_egi_bdj t_fgh_bcj t_fgi_bej t_ghi_abf)

/-- Directed lines x-y-z with nothing beyond z: Black on x and y pushes Gray on z off. -/
def edgeLines : List (Cell10 × Cell10 × Cell10) :=
  [(a,b,c), (c,b,a), (a,e,i), (i,e,a), (b,f,j), (j,f,b), (b,e,h), (h,e,b),
   (c,f,i), (i,f,c), (e,f,g), (f,e,d), (h,i,j), (j,i,h)]

/-- The same lines read off the board: three cells in a direction, the fourth off the board. -/
def geomLines : List (Cell10 × Cell10 × Cell10) :=
  Cell10.all.flatMap fun x => Rules.directions.filterMap fun dir =>
    match Rules.neighbor x dir with
    | none => none
    | some y => match Rules.neighbor y dir with
      | none => none
      | some z => if (Rules.neighbor z dir).isNone then some (x, y, z) else none

theorem edgeLines_geom : ((edgeLines.all fun l => geomLines.contains l) &&
    (geomLines.all fun l => edgeLines.contains l) && edgeLines.length == geomLines.length) = true := by
  decide +kernel

/-- Black holds the two back cells of an edge line whose end is Gray. -/
def lineThreat (bl gr : CellSet) : Bool :=
  edgeLines.any fun (x, y, z) => bl.has x && bl.has y && gr.has z

/-! ## The scan -/

/-- For this Gray set, every live board with Black to move has no exit exactly without a line. -/
def scanRow (gr : CellSet) : Bool := XFoundation.triples.all fun bl =>
  if hv : Rules.validBoard ⟨bl, gr, .first⟩ = true then
    !Rules.liveBoard ⟨bl, gr, .first⟩ || noExit ⟨⟨bl, gr, .first⟩, hv⟩ == !lineThreat bl gr
  else true

def part (k : Nat) : List CellSet := (XFoundation.triples.drop (12 * k)).take 12

theorem parts : XFoundation.triples = part 0 ++ part 1 ++ part 2 ++ part 3 ++ part 4 ++ part 5 ++ part 6 ++ part 7 ++ part 8 ++ part 9 := by decide +kernel

private def edgeLines10 : List (Nat × Nat) :=
  [(3, 4), (6, 1), (17, 256), (272, 1), (34, 512), (544, 2), (18, 128),
   (144, 2), (36, 256), (288, 4), (48, 64), (48, 8), (384, 512), (768, 128)]

private theorem edgeLines10_eq :
    edgeLines.map (fun (x, y, z) => (XFoundation.Fast10.cellsMask [x, y], 1 <<< z.index)) =
      edgeLines10 := by
  decide

private def lineThreat10 (bm gm : Nat) : Bool :=
  edgeLines10.any fun (pm, zm) => (bm &&& pm == pm) && (gm &&& zm != 0)

private theorem lineThreat_eq (bl gr : CellSet) :
    lineThreat bl gr = lineThreat10 bl.encode gr.encode := by
  unfold lineThreat lineThreat10
  rw [← edgeLines10_eq, List.any_map]
  apply List.any_congr rfl
  rintro ⟨x, y, z⟩
  change (bl.has x && bl.has y && gr.has z) =
    ((bl.encode &&& XFoundation.Fast10.cellsMask [x, y] == XFoundation.Fast10.cellsMask [x, y]) &&
      (gr.encode &&& (1 <<< z.index) != 0))
  have hxy := XFoundation.Fast10.and_mask_eq_mask bl [x, y]
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hxy
  rw [hxy, XFoundation.Fast10.hasCell10_eq gr z]; rfl

private theorem enc_dec_count_loc :
    (List.range 1024).all (fun n =>
      (CellSet.decode n).encode == n &&
      Rules.count (CellSet.decode n) == XFoundation.Fast10.popcount10 n) = true := by
  decide +kernel

private theorem encode_decode_loc (n : Nat) (hn : n < 1024) : (CellSet.decode n).encode = n := by
  have h := List.all_eq_true.mp enc_dec_count_loc n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem count_decode_loc (n : Nat) (hn : n < 1024) :
    Rules.count (CellSet.decode n) = XFoundation.Fast10.popcount10 n := by
  have h := List.all_eq_true.mp enc_dec_count_loc n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem count_eq_loc (s : CellSet) : Rules.count s = XFoundation.Fast10.popcount10 s.encode := by
  have heq : CellSet.decode s.encode = s :=
    CellSet.encode_injective (encode_decode_loc s.encode (CellSet.encode_lt s))
  have h := count_decode_loc s.encode (CellSet.encode_lt s)
  rwa [heq] at h

private theorem liveBoard_eq_loc (s : Board) :
    Rules.liveBoard s = XFoundation.Fast10.live10 s.black.encode s.gray.encode := by
  unfold Rules.liveBoard XFoundation.Fast10.live10
  rw [XFoundation.Fast10.disjoint_eq, count_eq_loc, count_eq_loc]
  unfold XFoundation.Fast10.disjoint10
  rfl

private def stepValid10 (p : Nat × Nat × Bool) : Bool :=
  decide (p.1 < 1024) && decide (p.2.1 < 1024) && (p.1 &&& p.2.1 == 0) &&
    (XFoundation.Fast10.popcount10 p.1 == 3) &&
    (XFoundation.Fast10.popcount10 p.2.1 == 3 || XFoundation.Fast10.popcount10 p.2.1 == 2)

private def scanRow10 (gm : Nat) : Bool :=
  XFoundation.Fast10.tripleMasks.all fun bm =>
    !XFoundation.Fast10.live10 bm gm ||
      let ps := XFoundation.Fast10.rawSuccs10 bm gm
      ps.all stepValid10 &&
        (ps.all (fun p => XFoundation.Fast10.popcount10 p.2.1 == 3) == !lineThreat10 bm gm)

private theorem noExit_of_raw10 (bl gr : CellSet) (hv : Rules.validBoard ⟨bl, gr, .first⟩ = true)
    (hl : Rules.liveBoard ⟨bl, gr, .first⟩ = true)
    (hval : (XFoundation.Fast10.rawSuccs10 bl.encode gr.encode).all stepValid10 = true)
    (hex : (XFoundation.Fast10.rawSuccs10 bl.encode gr.encode).all
      (fun p => XFoundation.Fast10.popcount10 p.2.1 == 3) = !lineThreat10 bl.encode gr.encode) :
    noExit ⟨⟨bl, gr, .first⟩, hv⟩ = !lineThreat bl gr := by
  let s : Rules.Position := ⟨⟨bl, gr, .first⟩, hv⟩
  have hnw : Rules.winner s = none := Rules.live_board_no_winner s.val hl
  have hraw : Rules.rawTargets s.val =
      (XFoundation.Fast10.rawSuccs10 bl.encode gr.encode).map (XFoundation.Fast10.decodeNext .first) :=
    XFoundation.Fast10.rawTargets_eq_fast s.val hl
  have hstep : ∀ p ∈ XFoundation.Fast10.rawSuccs10 bl.encode gr.encode,
      Rules.validBoard (XFoundation.Fast10.decodeNext .first p) = true ∧
      (Rules.boardWinner (XFoundation.Fast10.decodeNext .first p) != some .first) =
        (XFoundation.Fast10.popcount10 p.2.1 == 3) := by
    intro p hp
    have hsv := List.all_eq_true.mp hval p hp
    simp only [stepValid10, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsv
    obtain ⟨⟨⟨⟨hb1, hg1⟩, hd⟩, hc1⟩, hc2⟩ := hsv
    have hcb : Rules.count (CellSet.decode p.1) = 3 := by rw [count_decode_loc p.1 hb1, hc1]
    have hcg : Rules.count (CellSet.decode p.2.1) = XFoundation.Fast10.popcount10 p.2.1 :=
      count_decode_loc p.2.1 hg1
    have hdj : Rules.disjoint { black := CellSet.decode p.1, gray := CellSet.decode p.2.1, turn := .second } = true := by
      rw [XFoundation.Fast10.disjoint_eq]
      unfold XFoundation.Fast10.disjoint10
      rw [encode_decode_loc p.1 hb1, encode_decode_loc p.2.1 hg1, hd]; rfl
    constructor
    · unfold Rules.validBoard
      rcases hc2 with h3 | h2
      · simp [Rules.liveBoard, hdj, XFoundation.Fast10.decodeNext, hcb, hcg, h3]
      · simp [hdj, XFoundation.Fast10.decodeNext, hcb, hcg, h2]
    · unfold Rules.boardWinner
      dsimp only [XFoundation.Fast10.decodeNext]
      simp only [hcb, hcg]
      rcases hc2 with h3 | h2
      · simp [h3]
      · simp [h2]
  have hphys_all : (Rules.physicalTargets s).all (fun v => Rules.winner v != some .first) =
      (XFoundation.Fast10.rawSuccs10 bl.encode gr.encode).all (fun p => XFoundation.Fast10.popcount10 p.2.1 == 3) := by
    unfold Rules.physicalTargets
    rw [hraw]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_filterMap, List.mem_map]
    constructor
    · intro h p hp
      obtain ⟨hvp, hwp⟩ := hstep p hp
      have hv_ok := h ⟨XFoundation.Fast10.decodeNext .first p, hvp⟩
        ⟨XFoundation.Fast10.decodeNext .first p, ⟨p, hp, rfl⟩, by simp [hvp]⟩
      change (Rules.boardWinner (XFoundation.Fast10.decodeNext .first p) != some .first) = true at hv_ok
      rw [← hwp]; exact hv_ok
    · rintro h v ⟨t, ⟨p, hp, rfl⟩, hft⟩
      obtain ⟨hvp, hwp⟩ := hstep p hp
      simp only [hvp, ↓reduceDIte, Option.some.injEq] at hft
      subst hft
      change (Rules.boardWinner (XFoundation.Fast10.decodeNext .first p) != some .first) = true
      rw [hwp]; exact h p hp
  unfold noExit
  rw [hnw, beq_self_eq_true, Bool.true_and, lineThreat_eq, ← hex]
  unfold Rules.successors
  rw [dite_eq_left hnw]
  cases hpt : Rules.physicalTargets s with
  | nil =>
    have hnone : XFoundation.Fast10.rawSuccs10 bl.encode gr.encode = [] := by
      cases hr : XFoundation.Fast10.rawSuccs10 bl.encode gr.encode with
      | nil => rfl
      | cons p ps =>
        have hvp := (hstep p (by simp [hr])).1
        have hmem : (⟨XFoundation.Fast10.decodeNext .first p, hvp⟩ : Rules.Position) ∈ Rules.physicalTargets s := by
          unfold Rules.physicalTargets; rw [hraw, hr]
          exact List.mem_filterMap.mpr ⟨XFoundation.Fast10.decodeNext .first p, by simp, by simp [hvp]⟩
        rw [hpt] at hmem; cases hmem
    have hpass : Rules.winner (Rules.passPosition ⟨⟨bl, gr, .first⟩, hv⟩ hnw) = none := by
      have hl' := hl
      simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at hl'
      unfold Rules.winner Rules.passPosition Rules.boardWinner Rules.flipBoard
      dsimp only
      simp [hl'.1.2, hl'.2]
    simp [hnone, hpass]
  | cons hd tl =>
    rw [← hphys_all, hpt]

private theorem scanRow_of_scanRow10 (gm : Nat) (hgm : gm < 1024) (h : scanRow10 gm = true) :
    scanRow (CellSet.decode gm) = true := by
  have hge : (CellSet.decode gm).encode = gm := encode_decode_loc gm hgm
  unfold scanRow
  rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
  apply List.all_eq_true.mpr
  intro bm hm
  have hbm_lt : bm < 1024 := XFoundation.Fast10.tripleMasks_lt hm
  have hbe : (CellSet.decode bm).encode = bm := encode_decode_loc bm hbm_lt
  have hrow := List.all_eq_true.mp h bm hm
  dsimp only [Function.comp_apply]
  by_cases hv : Rules.validBoard ⟨CellSet.decode bm, CellSet.decode gm, .first⟩ = true
  · simp only [hv, ↓reduceDIte]
    cases hl : Rules.liveBoard ⟨CellSet.decode bm, CellSet.decode gm, .first⟩ with
    | false => rfl
    | true =>
      have hl10 : XFoundation.Fast10.live10 bm gm = true := by
        have := liveBoard_eq_loc ⟨CellSet.decode bm, CellSet.decode gm, .first⟩
        dsimp only at this; rw [hbe, hge] at this; exact this.symm.trans hl
      simp only [hl10, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hrow
      have hne := noExit_of_raw10 (CellSet.decode bm) (CellSet.decode gm) hv hl
        (by rw [hbe, hge]; exact hrow.1) (by rw [hbe, hge]; exact hrow.2)
      simp [hne]
  · simp only [hv, Bool.false_eq_true, ↓reduceDIte]

private theorem part_of_10 (k : Nat)
    (h : ((XFoundation.Fast10.tripleMasks.drop (12 * k)).take 12).all scanRow10 = true) :
    (part k).all scanRow = true := by
  unfold part
  rw [XFoundation.Fast10.triples_eq_decode, ← List.map_drop, ← List.map_take, List.all_map]
  apply List.all_eq_true.mpr
  intro gm hm
  have hgm : gm ∈ XFoundation.Fast10.tripleMasks :=
    List.mem_of_mem_drop (List.mem_of_mem_take hm)
  exact scanRow_of_scanRow10 gm (XFoundation.Fast10.tripleMasks_lt hgm) (List.all_eq_true.mp h gm hm)

theorem part0 : (part 0).all scanRow = true := part_of_10 0 (by decide +kernel)
theorem part1 : (part 1).all scanRow = true := part_of_10 1 (by decide +kernel)
theorem part2 : (part 2).all scanRow = true := part_of_10 2 (by decide +kernel)
theorem part3 : (part 3).all scanRow = true := part_of_10 3 (by decide +kernel)
theorem part4 : (part 4).all scanRow = true := part_of_10 4 (by decide +kernel)
theorem part5 : (part 5).all scanRow = true := part_of_10 5 (by decide +kernel)
theorem part6 : (part 6).all scanRow = true := part_of_10 6 (by decide +kernel)
theorem part7 : (part 7).all scanRow = true := part_of_10 7 (by decide +kernel)
theorem part8 : (part 8).all scanRow = true := part_of_10 8 (by decide +kernel)
theorem part9 : (part 9).all scanRow = true := part_of_10 9 (by decide +kernel)

theorem all_rows : XFoundation.triples.all scanRow = true := by
  rw [parts]
  simp only [List.all_append, part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, Bool.and_self]

/-- Black to move on a live board: no immediate exit iff no edge line with Black behind Gray. -/
theorem noExit_iff (u : Rules.Position) (turn : u.val.turn = .first) (live : Rules.winner u = none) :
    noExit u = !lineThreat u.val.black u.val.gray := by
  have board := Rules.live_of_no_winner u live
  have three := board
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at three
  have row := List.all_eq_true.mp all_rows _ (XFoundation.triple_cover _ three.2)
  unfold scanRow at row
  have cell := List.all_eq_true.mp row _ (XFoundation.triple_cover _ three.1.2)
  rcases u with ⟨⟨bl, gr, tn⟩, hv⟩
  simp only at turn board cell ⊢
  subst turn
  simp only [hv, ↓reduceDIte, board, Bool.not_true, Bool.false_or, beq_iff_eq] at cell
  exact cell

/-! ## Formations without an exit -/

/-- Gray formations against which Black never has an immediate exit. -/
def safeGray : List CellSet :=
  [CellSet.ofList [a,c,i], CellSet.ofList [b,e,f], CellSet.ofList [b,h,j], CellSet.ofList [d,e,f],
   CellSet.ofList [d,e,g], CellSet.ofList [d,f,g], CellSet.ofList [e,f,g], CellSet.ofList [e,f,i]]

/-- Exactly these eight: every edge line ending on Gray has Gray on one of its two back cells. -/
theorem safe_iff : XFoundation.triples.all (fun gr => safeGray.contains gr ==
    edgeLines.all fun (x, y, z) => !gr.has z || gr.has x || gr.has y) = true := by decide +kernel

theorem safe_clear : XFoundation.triples.all (fun bl => safeGray.all fun gr =>
    !Rules.disjoint ⟨bl, gr, .first⟩ || !lineThreat bl gr) = true := by decide +kernel

theorem safe_noExit (u : Rules.Position) (turn : u.val.turn = .first) (live : Rules.winner u = none)
    (safe : u.val.gray ∈ safeGray) : noExit u = true := by
  rw [noExit_iff u turn live]
  have board := Rules.live_of_no_winner u live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have row := List.all_eq_true.mp safe_clear _ (XFoundation.triple_cover _ board.1.2)
  have cell := List.all_eq_true.mp row _ safe
  rcases u with ⟨⟨bl, gr, tn⟩, hv⟩
  simp only at turn board cell ⊢
  subst turn
  simp only [board.1.1, Bool.not_true, Bool.false_or] at cell
  simpa using cell

/-! ## The 3-ply tables of appendix C -/

def threePly : List (List Row) :=
  [t_bef_aci, t_def_abi, t_deg_afj, t_dfg_bej, t_egi_bdj, t_fgh_bcj, t_fgi_bej, t_ghi_abf]

/-- Every row with the boundary "no immediate exit" is a live board without a line. -/
theorem rows_clear : threePly.all (fun t => t.all fun r => !decide (r.boundary = .noExit) ||
    (Rules.liveBoard ⟨r.black, r.gray, .first⟩ && !lineThreat r.black r.gray)) = true := by
  decide +kernel

/-- So the row's boundary holds on its board by the pattern alone. -/
theorem row_good (t : List Row) (mt : t ∈ threePly) (r : Row) (mr : r ∈ t) (nb : r.boundary = .noExit)
    (u : Rules.Position) (hb : u.val.black = r.black) (hg : u.val.gray = r.gray)
    (turn : u.val.turn = .first) : good1 r u = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp rows_clear t mt) r mr
  simp only [nb, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at row
  have live : Rules.winner u = none := by
    rcases u with ⟨⟨bl, gr, tn⟩, hv⟩
    simp only at hb hg turn
    subst hb hg turn
    exact Rules.live_board_no_winner _ row.1
  unfold good1
  rw [nb, noExit_iff u turn live, hb, hg, row.2]
  rfl

/-! ## The pairs of `CenterLowerPairs` -/

theorem pairs_are_lines : XFoundation.triples.all (fun x =>
    (!Rules.disjoint ⟨x, CellSet.ofList [b,c,i], .first⟩ ||
      CenterLowerPairs.threatI x == lineThreat x (CellSet.ofList [b,c,i])) &&
    (!Rules.disjoint ⟨x, CellSet.ofList [b,c,f], .first⟩ ||
      CenterLowerPairs.threatF x == lineThreat x (CellSet.ofList [b,c,f]))) = true := by
  decide +kernel

end Abalone.CenterLowerLines
