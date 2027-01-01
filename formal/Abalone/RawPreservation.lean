import Abalone.RawGeometry

/-!
Structural preservation for the unchanged raw generator. Occupancies remain
symbolic, and preservation is proved directly from coordinate injectivity,
directional monotonicity, `scan`, and `replace` without expanding all 37×6
segment-direction pairs. No solved labels, tablebase, external computation
oracle, or 8,400-position enumeration is used.
-/

namespace Abalone.Rules
open AbstractGame

private def ofCoord (xy : Int × Int) : Option Cell10 :=
  Cell10.all.find? fun cell => cell.coord == xy

private theorem ofCoord_coord (cell : Cell10) : ofCoord cell.coord = some cell := by
  cases cell <;> rfl

private theorem coord_inj {u v : Cell10} (heq : u.coord = v.coord) : u = v := by
  have h' := congrArg ofCoord heq
  rw [ofCoord_coord, ofCoord_coord] at h'
  exact Option.some.inj h'

private theorem mem_all (cell : Cell10) : cell ∈ Cell10.all := by
  cases cell <;> decide

private theorem nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨(fun hm => by cases hm), List.nodup_nil⟩

private theorem neighbor_coord {u v : Cell10} {dir : Int × Int}
    (hn : neighbor u dir = some v) :
    v.coord = (u.coord.1 + dir.1, u.coord.2 + dir.2) := by
  unfold neighbor at hn
  have hp := List.find?_some hn
  exact eq_of_beq hp

private theorem int_add_right_cancel {x y d : Int} (heq : x + d = y + d) : x = y := by
  have hsub := congrArg (fun z => z - d) heq
  rw [Int.add_sub_cancel, Int.add_sub_cancel] at hsub
  exact hsub

private theorem neighbor_inj {u₁ u₂ y : Cell10} {dir : Int × Int}
    (h₁ : neighbor u₁ dir = some y) (h₂ : neighbor u₂ dir = some y) : u₁ = u₂ := by
  have heq := (neighbor_coord h₁).symm.trans (neighbor_coord h₂)
  have ⟨hx, hy⟩ := Prod.mk.inj heq
  exact coord_inj (Prod.ext (int_add_right_cancel hx) (int_add_right_cancel hy))

private def proj (dir : Int × Int) (cell : Cell10) : Int :=
  dir.1 * cell.coord.1 + dir.2 * cell.coord.2

private theorem dir_sq_pos :
    ∀ dir ∈ directions, 0 < dir.1 * dir.1 + dir.2 * dir.2 := by
  decide

private theorem segments_nodup :
    ∀ seg ∈ segments, seg.cells.Nodup := by
  decide

private theorem proj_neighbor_lt {dir : Int × Int}
    (hdir : 0 < dir.1 * dir.1 + dir.2 * dir.2)
    {u v : Cell10} (hn : neighbor u dir = some v) :
    proj dir u < proj dir v := by
  have hc := neighbor_coord hn
  unfold proj
  rw [hc]
  dsimp only
  rw [Int.mul_add, Int.mul_add, Int.add_assoc,
    ← Int.add_assoc (dir.1 * dir.1) (dir.2 * u.coord.2) (dir.2 * dir.2),
    Int.add_comm (dir.1 * dir.1) (dir.2 * u.coord.2),
    Int.add_assoc (dir.2 * u.coord.2) (dir.1 * dir.1) (dir.2 * dir.2),
    ← Int.add_assoc]
  have hlt := Int.add_lt_add_left hdir (dir.1 * u.coord.1 + dir.2 * u.coord.2)
  rw [Int.add_zero] at hlt
  exact hlt

private theorem mapM_neighbor_props {dir : Int × Int} {xs ys : List Cell10}
    (hnd : xs.Nodup) (hm : xs.mapM (fun cell => neighbor cell dir) = some ys) :
    ys.length = xs.length ∧ ys.Nodup ∧ ∀ y ∈ ys, ∃ x ∈ xs, neighbor x dir = some y := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil] at hm
    rw [← Option.some.inj hm]
    exact ⟨rfl, List.nodup_nil, fun _ hy => nomatch hy⟩
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mapM_cons] at hm
    obtain ⟨y, hx, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨ys', hrest, hm⟩ := Option.bind_eq_some_iff.mp hm
    rw [← Option.some.inj hm]
    obtain ⟨hlen', hnd', hmem'⟩ := ih hnd.2 hrest
    refine ⟨congrArg Nat.succ hlen', List.nodup_cons.mpr ⟨?_, hnd'⟩, ?_⟩
    · intro hy
      obtain ⟨x', hx', hnx'⟩ := hmem' y hy
      rw [neighbor_inj hx hnx'] at hnd
      exact hnd.1 hx'
    · intro z hz
      cases hz with
      | head => exact ⟨x, List.Mem.head _, hx⟩
      | tail _ hz' =>
        obtain ⟨x', hx', hnx'⟩ := hmem' z hz'
        exact ⟨x', List.Mem.tail _ hx', hnx'⟩

private structure ScanRes (w : CellSet) (dir : Int × Int)
    (start : Option Cell10) (pushed : List Cell10) (last : Option Cell10) : Prop where
  all_w : ∀ cell ∈ pushed, w.has cell = true
  last_not_w : ∀ l, last = some l → w.has l = false
  nodup : pushed.Nodup
  push_ge : ∀ cell, start = some cell → ∀ x ∈ pushed, proj dir cell ≤ proj dir x
  last_ge : ∀ cell l, start = some cell → last = some l → proj dir cell ≤ proj dir l
  lt_last : ∀ x ∈ pushed, ∀ l, last = some l → proj dir x < proj dir l
  of_nil : pushed = [] → last = start
  of_none : start = none → pushed = []
  of_cons : ∀ cell hd tail, start = some cell → pushed = hd :: tail →
    hd = cell ∧ (hd :: tail).filterMap (fun x => neighbor x dir) = tail ++ last.toList

private theorem scan_spec {w : CellSet} {dir : Int × Int}
    (hstep : ∀ u v, neighbor u dir = some v → proj dir u < proj dir v)
    (fuel : Nat) (start : Option Cell10) (pushed : List Cell10) (last : Option Cell10)
    (hscan : scan w dir fuel start = some (pushed, last)) :
    ScanRes w dir start pushed last := by
  induction fuel generalizing start pushed last with
  | zero => cases hscan
  | succ fuel ih =>
    cases start with
    | none =>
      have ⟨hp, hl⟩ := Prod.mk.inj (Option.some.inj hscan)
      rw [← hp, ← hl]
      exact ⟨(fun _ hx => by cases hx), (fun _ hl => by cases hl), List.nodup_nil,
        (fun _ hc => by cases hc), (fun _ _ hc => by cases hc), (fun _ hx => by cases hx),
        (fun _ => rfl), (fun _ => rfl), (fun _ _ _ hc => by cases hc)⟩
    | some cell =>
      unfold scan at hscan
      cases hw : w.has cell with
      | false =>
        rw [hw] at hscan
        have ⟨hp, hl⟩ := Prod.mk.inj (Option.some.inj hscan)
        rw [← hp, ← hl]
        refine ⟨(fun _ hx => by cases hx), ?_, List.nodup_nil,
          (fun _ _ _ hx => by cases hx), ?_, (fun _ hx => by cases hx),
          (fun _ => rfl), (fun hc => by cases hc), (fun _ _ _ _ hp => by cases hp)⟩
        · intro l hl
          rw [← Option.some.inj hl]
          exact hw
        · intro cell₀ l hc₀ hl
          rw [← Option.some.inj hc₀, ← Option.some.inj hl]
          exact Int.le_refl _
      | true =>
        rw [hw] at hscan
        obtain ⟨pair, hrec, heq⟩ := Option.map_eq_some_iff.mp hscan
        cases pair with
        | mk xs last' =>
          have ⟨hp, hl⟩ := Prod.mk.inj heq
          rw [← hp, ← hl]
          have ho := ih (neighbor cell dir) xs last' hrec
          have hlt_xs : ∀ x ∈ xs, proj dir cell < proj dir x := by
            intro x hx
            cases hn : neighbor cell dir with
            | none =>
              rw [ho.of_none hn] at hx
              cases hx
            | some nxt =>
              exact Int.lt_of_lt_of_le (hstep cell nxt hn) (ho.push_ge nxt hn x hx)
          have hlt_last : ∀ l, last' = some l → proj dir cell < proj dir l := by
            intro l hl
            cases hn : neighbor cell dir with
            | none =>
              have hln := ho.of_nil (ho.of_none hn)
              rw [hn] at hln
              rw [hln] at hl
              cases hl
            | some nxt =>
              exact Int.lt_of_lt_of_le (hstep cell nxt hn) (ho.last_ge nxt l hn hl)
          refine ⟨?_, ho.last_not_w,
            List.nodup_cons.mpr ⟨fun hc => Int.lt_irrefl _ (hlt_xs cell hc), ho.nodup⟩,
            ?_, ?_, ?_, (fun hn => by cases hn), (fun hc => by cases hc), ?_⟩
          · intro x hx
            cases hx with
            | head => exact hw
            | tail _ hx' => exact ho.all_w x hx'
          · intro cell₀ hc₀ x hx
            rw [← Option.some.inj hc₀]
            cases hx with
            | head => exact Int.le_refl _
            | tail _ hx' => exact Int.le_of_lt (hlt_xs x hx')
          · intro cell₀ l hc₀ hl
            rw [← Option.some.inj hc₀]
            exact Int.le_of_lt (hlt_last l hl)
          · intro x hx l hl
            cases hx with
            | head => exact hlt_last l hl
            | tail _ hx' => exact ho.lt_last x hx' l hl
          · intro cell₀ hd tail hc₀ hpeq
            have ⟨hhd, htl⟩ := List.cons.inj hpeq
            rw [← Option.some.inj hc₀, ← hhd, ← htl]
            refine ⟨rfl, ?_⟩
            cases xs with
            | nil =>
              rw [ho.of_nil rfl]
              cases hn : neighbor cell dir with
              | none => rw [List.filterMap_cons, hn]; rfl
              | some nxt => rw [List.filterMap_cons, hn]; rfl
            | cons y ys =>
              cases hn : neighbor cell dir with
              | none => cases ho.of_none hn
              | some nxt =>
                have ⟨hy, hfm⟩ := ho.of_cons nxt y ys hn rfl
                rw [List.filterMap_cons, hn]
                dsimp only
                rw [← hy, hfm]
                rfl

private theorem filter_congr {α : Type} (l : List α) (f g : α → Bool)
    (heq : ∀ x ∈ l, f x = g x) : l.filter f = l.filter g := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.filter_cons, List.filter_cons, heq hd (List.Mem.head _)]
    rw [ih (fun x hx => heq x (List.Mem.tail _ hx))]

private theorem filter_disjoint_or {α : Type} (l : List α) (f g : α → Bool)
    (hdisj : ∀ x ∈ l, (!(f x && g x)) = true) :
    (l.filter (fun x => f x || g x)).length =
      (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hdisj hd (List.Mem.head _)
    have ih' := ih (fun x hx => hdisj x (List.Mem.tail _ hx))
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases hf : f hd with
    | false =>
      cases hg : g hd with
      | false =>
        change (tl.filter _).length = (tl.filter f).length + (tl.filter g).length
        exact ih'
      | true =>
        change (hd :: tl.filter _).length = (tl.filter f).length + (hd :: tl.filter g).length
        rw [List.length_cons, List.length_cons, ih', Nat.add_assoc]
    | true =>
      cases hg : g hd with
      | false =>
        change (hd :: tl.filter _).length = (hd :: tl.filter f).length + (tl.filter g).length
        rw [List.length_cons, List.length_cons, ih', Nat.add_right_comm]
      | true =>
        rw [hf, hg] at hhd
        cases hhd

private theorem filter_beq_all (x : Cell10) :
    (Cell10.all.filter (fun cell => cell == x)).length = 1 := by
  cases x <;> rfl

private theorem contains_cons_eq (x : Cell10) (xs : List Cell10) (cell : Cell10) :
    (x :: xs).contains cell = ((cell == x) || xs.contains cell) := by
  change (match cell == x with | true => true | false => xs.contains cell) = _
  cases cell == x <;> rfl

private theorem filter_contains_all {xs : List Cell10} (hnd : xs.Nodup) :
    (Cell10.all.filter (fun cell => xs.contains cell)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnd
    have hcongr : Cell10.all.filter (fun cell => (x :: xs').contains cell) =
        Cell10.all.filter (fun cell => (cell == x) || xs'.contains cell) :=
      filter_congr Cell10.all _ _ (fun cell _ => contains_cons_eq x xs' cell)
    rw [hcongr, filter_disjoint_or]
    · rw [filter_beq_all, ih hnd.2, Nat.add_comm]
      rfl
    · intro cell _
      cases hcx : (cell == x) with
      | false => rfl
      | true =>
        cases hmem : xs'.contains cell with
        | false => rfl
        | true =>
          rw [eq_of_beq hcx] at hmem
          exact False.elim (hnd.1 (List.contains_iff_mem.mp hmem))

private theorem count_replace_general (s : CellSet) (xs ys : List Cell10)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hall : ∀ cell ∈ xs, s.has cell = true)
    (hfree : ∀ cell ∈ ys, cell ∉ xs → s.has cell = false) :
    count (replace s xs ys) + xs.length = count s + ys.length := by
  let rem : Cell10 → Bool := fun cell => s.has cell && !xs.contains cell
  have hp_eq : Cell10.all.filter s.has =
      Cell10.all.filter (fun cell => rem cell || xs.contains cell) := by
    apply filter_congr
    intro cell _
    dsimp only [rem]
    cases hxc : xs.contains cell with
    | false => rw [Bool.not_false, Bool.and_true, Bool.or_false]
    | true => rw [hall cell (List.contains_iff_mem.mp hxc), Bool.or_true]
  have hp_disj : ∀ cell ∈ Cell10.all, (!(rem cell && xs.contains cell)) = true := by
    intro cell _
    dsimp only [rem]
    cases hxc : xs.contains cell with
    | false => rw [Bool.and_false]; rfl
    | true => rw [Bool.not_true, Bool.and_false]; rfl
  have hcount_s : count s = (Cell10.all.filter rem).length + xs.length := by
    unfold count
    rw [hp_eq, filter_disjoint_or _ _ _ hp_disj, filter_contains_all hxs]
  have hq_eq : Cell10.all.filter (replace s xs ys).has =
      Cell10.all.filter (fun cell => rem cell || ys.contains cell) :=
    filter_congr Cell10.all _ _ (fun cell _ => CellSet.has_ofFunction _ cell)
  have hq_disj : ∀ cell ∈ Cell10.all, (!(rem cell && ys.contains cell)) = true := by
    intro cell _
    dsimp only [rem]
    cases hyc : ys.contains cell with
    | false => rw [Bool.and_false]; rfl
    | true =>
      cases hxc : xs.contains cell with
      | true => rw [Bool.not_true, Bool.and_false]; rfl
      | false =>
        have hcnot : cell ∉ xs := fun hm => by
          rw [List.contains_iff_mem.mpr hm] at hxc
          cases hxc
        rw [hfree cell (List.contains_iff_mem.mp hyc) hcnot]
        rfl
  have hcount_q : count (replace s xs ys) = (Cell10.all.filter rem).length + ys.length := by
    unfold count
    rw [hq_eq, filter_disjoint_or _ _ _ hq_disj, filter_contains_all hys]
  rw [hcount_q, hcount_s, Nat.add_assoc, Nat.add_comm ys.length xs.length, ← Nat.add_assoc]

private theorem disjoint_iff (p w : CellSet) (t : Player) :
    disjoint ⟨p, w, t⟩ = true ↔ ∀ cell : Cell10, (!(p.has cell && w.has cell)) = true := by
  unfold disjoint
  rw [List.all_eq_true]
  exact ⟨fun hd cell => hd cell (mem_all cell), fun hd cell _ => hd cell⟩

private theorem if_none_eq_some {α : Type} {b : Bool} {t : Option α} {v : α}
    (h : (if b = true then none else t) = some v) : b = false ∧ t = some v := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem if_not_none_eq_some {α : Type} {b : Bool} {t : Option α} {v : α}
    (h : (if (!b) = true then none else t) = some v) : b = true ∧ t = some v := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem if_not_some_else {α : Type} {b : Bool} {x : α} {t : Option α} {v : α}
    (h : (if (!b) = true then some x else t) = some v) :
    (b = false ∧ v = x) ∨ (b = true ∧ t = some v) := by
  cases b with
  | false => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | true => exact Or.inr ⟨rfl, h⟩

private theorem free_entering {p : CellSet} {cells dest : List Cell10}
    (hent_p : (dest.filter fun cell => !cells.contains cell).any p.has = false) :
    ∀ cell ∈ dest, cell ∉ cells → p.has cell = false := by
  intro cell hcd hcg
  cases hpc : p.has cell with
  | false => rfl
  | true =>
    have hnot : cells.contains cell = false := by
      cases hg : cells.contains cell with
      | false => rfl
      | true => exact False.elim (hcg (List.contains_iff_mem.mp hg))
    have hcent : cell ∈ dest.filter (fun x => !cells.contains x) :=
      List.mem_filter.mpr ⟨hcd, by rw [hnot]; rfl⟩
    have hany : (dest.filter fun x => !cells.contains x).any p.has = true :=
      List.any_eq_true.mpr ⟨cell, hcent, hpc⟩
    rw [hent_p] at hany
    cases hany

private theorem own_count_preserved {p : CellSet} {cells dest : List Cell10} {dir : Int × Int}
    (hnd_g : cells.Nodup)
    (hall_b : cells.all p.has = true)
    (hmap : cells.mapM (fun cell => neighbor cell dir) = some dest)
    (hent_p : (dest.filter fun cell => !cells.contains cell).any p.has = false) :
    count (replace p cells dest) = count p := by
  obtain ⟨hlen_d, hnd_d, _⟩ := mapM_neighbor_props hnd_g hmap
  have hcr := count_replace_general p cells dest hnd_g hnd_d
    (List.all_eq_true.mp hall_b) (free_entering hent_p)
  rw [hlen_d] at hcr
  exact Nat.add_right_cancel hcr

private theorem slide_disjoint {p w : CellSet} {cells dest : List Cell10}
    (hsep : ∀ cell : Cell10, (!(p.has cell && w.has cell)) = true)
    (hall : ∀ cell ∈ cells, p.has cell = true)
    (hent_w : (dest.filter fun cell => !cells.contains cell).any w.has = false) :
    disjoint ⟨replace p cells dest, w, .second⟩ = true := by
  rw [disjoint_iff]
  intro cell
  cases hwc : w.has cell with
  | false => rw [Bool.and_false]; rfl
  | true =>
    have hpc : p.has cell = false := by
      have hsc := hsep cell
      rw [hwc] at hsc
      cases hpx : p.has cell with
      | false => rfl
      | true => rw [hpx] at hsc; cases hsc
    have hdc : dest.contains cell = false := by
      cases hd : dest.contains cell with
      | false => rfl
      | true =>
        have hcd : cell ∈ dest := List.contains_iff_mem.mp hd
        cases hg : cells.contains cell with
        | true =>
          have hp_true := hall cell (List.contains_iff_mem.mp hg)
          rw [hpc] at hp_true
          cases hp_true
        | false =>
          have hcent : cell ∈ dest.filter (fun x => !cells.contains x) :=
            List.mem_filter.mpr ⟨hcd, by rw [hg]; rfl⟩
          have hany : (dest.filter fun x => !cells.contains x).any w.has = true :=
            List.any_eq_true.mpr ⟨cell, hcent, hwc⟩
          rw [hent_w] at hany
          cases hany
    rw [replace, CellSet.has_ofFunction, hpc, hdc]
    rfl

private theorem push_count_w {w : CellSet} {dir : Int × Int}
    {front : Cell10} {tail : List Cell10} {last : Option Cell10}
    (hw_push : ∀ cell ∈ front :: tail, w.has cell = true)
    (hw_last : ∀ l, last = some l → w.has l = false)
    (hnd_push : (front :: tail).Nodup)
    (hproj_lt : ∀ x ∈ front :: tail, ∀ l, last = some l → proj dir x < proj dir l) :
    count (replace w (front :: tail) (tail ++ last.toList)) = count w ∨
    count (replace w (front :: tail) (tail ++ last.toList)) + 1 = count w := by
  have hnd_tail : tail.Nodup := (List.nodup_cons.mp hnd_push).2
  have hnd_shifted : (tail ++ last.toList).Nodup := by
    cases last with
    | none =>
      rw [Option.toList_none, List.append_nil]
      exact hnd_tail
    | some l =>
      rw [Option.toList_some, List.nodup_append]
      refine ⟨hnd_tail, nodup_singleton l, ?_⟩
      intro x hx y hy hxy
      have hxl : x = l := hxy.trans (List.mem_singleton.mp hy)
      rw [← hxl] at hproj_lt
      exact Int.lt_irrefl _ (hproj_lt x (List.Mem.tail _ hx) x rfl)
  have hfree_w : ∀ cell ∈ tail ++ last.toList, cell ∉ front :: tail → w.has cell = false := by
    intro cell hcm hnot
    rcases List.mem_append.mp hcm with hct | hcl
    · exact False.elim (hnot (List.Mem.tail _ hct))
    · cases last with
      | none => cases hcl
      | some l =>
        rw [List.mem_singleton.mp hcl]
        exact hw_last l rfl
  have hcr := count_replace_general w (front :: tail) (tail ++ last.toList)
    hnd_push hnd_shifted hw_push hfree_w
  cases last with
  | none =>
    rw [Option.toList_none, List.append_nil] at hcr ⊢
    rw [List.length_cons, Nat.add_comm tail.length 1, ← Nat.add_assoc] at hcr
    exact Or.inr (Nat.add_right_cancel hcr)
  | some l =>
    rw [Option.toList_some] at hcr ⊢
    have hlen : (tail ++ [l]).length = (front :: tail).length := by
      rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
    rw [hlen] at hcr
    exact Or.inl (Nat.add_right_cancel hcr)

private theorem push_disjoint {p w : CellSet} {dir : Int × Int}
    {cells dest tail : List Cell10} {front : Cell10} {last : Option Cell10}
    (hsep : ∀ cell : Cell10, (!(p.has cell && w.has cell)) = true)
    (hall : ∀ cell ∈ cells, p.has cell = true)
    (hent_eq : dest.filter (fun cell => !cells.contains cell) = [front])
    (hw_push : ∀ cell ∈ front :: tail, w.has cell = true)
    (hfront_not_tail : front ∉ tail)
    (hproj_lt : ∀ x ∈ front :: tail, ∀ l, last = some l → proj dir x < proj dir l)
    (hlast_p : last.any p.has = false) :
    disjoint ⟨replace p cells dest, replace w (front :: tail) (tail ++ last.toList), .second⟩ = true := by
  rw [disjoint_iff]
  intro cell
  cases hP : (replace p cells dest).has cell with
  | false => rfl
  | true =>
    have hP_cases : p.has cell = true ∨ cell = front := by
      rw [replace, CellSet.has_ofFunction] at hP
      rcases Bool.or_eq_true_iff.mp hP with hp1 | hdc
      · exact Or.inl (Bool.and_eq_true_iff.mp hp1).1
      · have hcd : cell ∈ dest := List.contains_iff_mem.mp hdc
        cases hg : cells.contains cell with
        | true => exact Or.inl (hall cell (List.contains_iff_mem.mp hg))
        | false =>
          have hcent : cell ∈ dest.filter (fun x => !cells.contains x) :=
            List.mem_filter.mpr ⟨hcd, by rw [hg]; rfl⟩
          rw [hent_eq] at hcent
          exact Or.inr (List.mem_singleton.mp hcent)
    cases hW : (replace w (front :: tail) (tail ++ last.toList)).has cell with
    | false => rfl
    | true =>
      exfalso
      rw [replace, CellSet.has_ofFunction] at hW
      rcases Bool.or_eq_true_iff.mp hW with hw1 | hsh
      · have ⟨hwc, hnot_push⟩ := Bool.and_eq_true_iff.mp hw1
        rcases hP_cases with hpc | hcf
        · have hsc := hsep cell
          rw [hpc, hwc] at hsc
          cases hsc
        · have hmem : (front :: tail).contains front = true :=
            List.contains_iff_mem.mpr (List.Mem.head _)
          rw [hcf, hmem] at hnot_push
          cases hnot_push
      · rcases List.mem_append.mp (List.contains_iff_mem.mp hsh) with hct | hcl
        · rcases hP_cases with hpc | hcf
          · have hwc := hw_push cell (List.Mem.tail _ hct)
            have hsc := hsep cell
            rw [hpc, hwc] at hsc
            cases hsc
          · rw [hcf] at hct
            exact hfront_not_tail hct
        · cases last with
          | none => cases hcl
          | some l =>
            have hcl' : cell = l := List.mem_singleton.mp hcl
            rcases hP_cases with hpc | hcf
            · rw [hcl'] at hpc
              change p.has l = false at hlast_p
              rw [hpc] at hlast_p
              cases hlast_p
            · have hfl : front = l := hcf.symm.trans hcl'
              rw [← hfl] at hproj_lt
              exact Int.lt_irrefl _ (hproj_lt front (List.Mem.head _) front rfl)

private theorem push_preserves {p w : CellSet} {cells dest pushed : List Cell10}
    {dir : Int × Int} {front : Cell10} {last : Option Cell10}
    (unit : dir ∈ directions)
    (hsep : ∀ cell : Cell10, (!(p.has cell && w.has cell)) = true)
    (hnd_g : cells.Nodup)
    (hall_b : cells.all p.has = true)
    (hmap : cells.mapM (fun cell => neighbor cell dir) = some dest)
    (hent_p : (dest.filter fun cell => !cells.contains cell).any p.has = false)
    (hent_eq : dest.filter (fun cell => !cells.contains cell) = [front])
    (hscan : scan w dir 10 (some front) = some (pushed, last))
    (hnot_empty : pushed.isEmpty = false)
    (hlast_p : last.any p.has = false) :
    disjoint ⟨replace p cells dest, replace w pushed (pushed.filterMap fun cell => neighbor cell dir), .second⟩ = true ∧
    count (replace p cells dest) = count p ∧
    (count (replace w pushed (pushed.filterMap fun cell => neighbor cell dir)) = count w ∨
     count (replace w pushed (pushed.filterMap fun cell => neighbor cell dir)) + 1 = count w) := by
  have hstep : ∀ u v, neighbor u dir = some v → proj dir u < proj dir v :=
    fun _ _ hn => proj_neighbor_lt (dir_sq_pos dir unit) hn
  have ho := scan_spec hstep 10 (some front) pushed last hscan
  cases pushed with
  | nil => cases hnot_empty
  | cons hd tail =>
    have ⟨hfd, hshifted⟩ := ho.of_cons front hd tail rfl rfl
    rw [hshifted]
    rw [hfd] at ho ⊢
    exact ⟨push_disjoint hsep (List.all_eq_true.mp hall_b) hent_eq ho.all_w
        (List.nodup_cons.mp ho.nodup).1 ho.lt_last hlast_p,
      own_count_preserved hnd_g hall_b hmap hent_p,
      push_count_w ho.all_w ho.last_not_w ho.nodup ho.lt_last⟩

/-- For either slides or pushes, the mover's count is unchanged and the
opponent's count is unchanged or drops by exactly one. The result is disjoint.
This stronger local statement requires no 3/3 cardinality assumption. -/
theorem applySegment_first_preserves (p w outP outW : CellSet)
    (group : Segment) (dir : Int × Int)
    (member : group ∈ segments) (unit : dir ∈ directions)
    (sep : disjoint ⟨p,w,.first⟩ = true)
    (result : applySegment ⟨p,w,.first⟩ group dir = some (outP,outW)) :
    disjoint ⟨outP,outW,.second⟩ = true ∧ count outP = count p ∧
    (count outW = count w ∨ count outW + 1 = count w) := by
  have hsep : ∀ cell : Cell10, (!(p.has cell && w.has cell)) = true :=
    (disjoint_iff p w .first).mp sep
  have hnd_g : group.cells.Nodup := segments_nodup group member
  change (if (!group.cells.all p.has) = true then none else
    (group.cells.mapM fun cell => neighbor cell dir).bind fun dest =>
    let entering := dest.filter fun cell => !group.cells.contains cell
    if entering.any p.has = true then none else
    let own' := replace p group.cells dest
    if (!entering.any w.has) = true then some (own', w) else
      group.axis.bind fun axis =>
      if (!(dir == axis || dir == (-axis.1, -axis.2))) = true then none else
      match entering with
      | [front] =>
        (scan w dir 10 (some front)).bind fun pair =>
        if (pair.1.isEmpty || decide (pair.1.length ≥ group.cells.length)) = true then none else
        if pair.2.any p.has = true then none else
          some (own', replace w pair.1 (pair.1.filterMap fun cell => neighbor cell dir))
      | _ => none) = some (outP, outW) at result
  obtain ⟨hall_b, result⟩ := if_not_none_eq_some result
  obtain ⟨dest, hmap, result⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨hent_p, result⟩ := if_none_eq_some result
  rcases if_not_some_else result with ⟨hent_w, heq⟩ | ⟨_, result⟩
  · have ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [h1, h2]
    exact ⟨slide_disjoint hsep (List.all_eq_true.mp hall_b) hent_w,
      own_count_preserved hnd_g hall_b hmap hent_p, Or.inl rfl⟩
  · obtain ⟨axis, _, result⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨_, result⟩ := if_not_none_eq_some result
    cases hent_eq : (dest.filter fun cell => !group.cells.contains cell) with
    | nil =>
      rw [hent_eq] at result
      cases result
    | cons front rest =>
      cases rest with
      | cons _ _ =>
        rw [hent_eq] at result
        cases result
      | nil =>
        rw [hent_eq] at result
        dsimp only at result
        obtain ⟨pair, hscan, result⟩ := Option.bind_eq_some_iff.mp result
        cases pair with
        | mk pushed last =>
          obtain ⟨hbad, result⟩ := if_none_eq_some result
          obtain ⟨hlast_p, heq⟩ := if_none_eq_some result
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj heq)
          rw [← h1, ← h2]
          have hnot_empty : pushed.isEmpty = false := by
            cases he : pushed.isEmpty with
            | false => rfl
            | true =>
              rw [he] at hbad
              cases hbad
          exact push_preserves unit hsep hnd_g hall_b hmap hent_p hent_eq hscan hnot_empty hlast_p

end Abalone.Rules
