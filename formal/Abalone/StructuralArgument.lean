import Abalone.StructuralChapter
import Abalone.RuleEquivalence

/-!
# The DB-G chapter's arguments

`StructuralChapter` proves the chapter's statements from a table and exhaustive scans.
This module mostly takes the chapter's route and does not use that table. A move is read
through `MoveSpec` and reversed on the mover's three marbles (`origin`); the resulting
lists are checked by `decide`. Some steps go another way or compute on concrete boards:
`plain_rows_ok`, `corner_not_q`, `star_is_slow`, `xstar_slow`, `qp1_fast`, `q_b_rows`.
-/

namespace Abalone.StructuralArgument
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.RuleEquivalence

/-! ## Reading a move -/

/-- A straight group, a direction, and where the group lands. No marbles are involved. -/
structure Mv where
  sel : List Cell10
  axis : Option MoveSpec.Vector
  dir : MoveSpec.Vector
  landed : List Cell10
  deriving DecidableEq, Repr

def catalogue : List Mv :=
  Rules.segments.flatMap fun gr => Rules.directions.filterMap fun dr =>
    (gr.cells.mapM fun x => Rules.neighbor x dr).map fun l => ⟨gr.cells, gr.axis, dr, l⟩

def Mv.entries (m : Mv) : List Cell10 := MoveSpec.entries m.sel m.landed

/-- The mover's marbles before `m`, given those after it. -/
def origin (m : Mv) (r : CellSet) : CellSet :=
  CellSet.ofFunction fun x => m.sel.contains x || (!m.landed.contains x && r.has x)

/-- `m` can end on `r`. -/
def fits (m : Mv) (r : CellSet) : Bool := Rules.replace (origin m r) m.sel m.landed == r

theorem set_ext {x y : CellSet} (eq : ∀ z, x.has z = y.has z) : x = y := by
  cases x
  cases y
  simp only [CellSet.mk.injEq]
  exact ⟨eq .a, eq .b, eq .c, eq .d, eq .e, eq .f, eq .g, eq .h, eq .i, eq .j⟩

/-- Every marble move is a catalogue entry on the mover's marbles, quiet or a push. -/
theorem anatomy {s t : Board} (legal : MoveSpec.LegalMove s t) :
    ∃ m ∈ catalogue, MoveSpec.AllOwn (RMemory.own s) m.sel ∧
      MoveSpec.Vacant (RMemory.own s) m.entries ∧
      RMemory.other t = Rules.replace (RMemory.own s) m.sel m.landed ∧
      ((MoveSpec.Vacant (RMemory.other s) m.entries ∧ RMemory.own t = RMemory.other s) ∨
        MoveSpec.Push (RMemory.own s) (RMemory.other s) m.sel m.axis m.dir m.landed (RMemory.own t)) := by
  obtain ⟨_, turn, sel, axis, dir, ownR, otherR, form, unit, ⟨landed, allOwn, trans, vac, rear, branch⟩, res⟩ := legal
  refine ⟨⟨sel, axis, dir, landed⟩, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨⟨sel, axis⟩, (formation_iff ⟨sel, axis⟩).mp form, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨dir, (unit_iff dir).mp unit, ?_⟩
    simp only [translate_sound trans, Option.map_some]
  · rcases s with ⟨bs, gs, ts⟩
    rcases t with ⟨bt, gt, tt⟩
    cases ts <;> simp only [AbstractGame.Player.other] at turn <;> subst turn <;>
      simp only [MoveSpec.Result] at res <;> obtain ⟨rfl, rfl⟩ := res <;>
      exact ⟨allOwn, vac, (rearrange_iff _ _ _ _).mp rear, branch⟩

/-- Reversing a move recovers the mover's marbles. -/
theorem own_eq_origin {o r : CellSet} {m : Mv} (all : MoveSpec.AllOwn o m.sel)
    (vac : MoveSpec.Vacant o m.entries) (eq : r = Rules.replace o m.sel m.landed) :
    o = origin m r ∧ fits m r = true := by
  have same : o = origin m r := by
    apply set_ext
    intro x
    simp only [origin, CellSet.has_ofFunction]
    by_cases inSel : x ∈ m.sel
    · simp [inSel, all x inSel]
    · by_cases inLanded : x ∈ m.landed
      · have : x ∈ m.entries := by simp [Mv.entries, MoveSpec.entries, inLanded, inSel]
        simp [inSel, inLanded, vac x this]
      · simp [inSel, inLanded, eq, Rules.replace]
  refine ⟨same, ?_⟩
  simp only [fits, ← same, ← eq, beq_self_eq_true]

theorem move_or_pass (s t : Rules.Position) (live : Rules.winner s = none) (mem : t ∈ Rules.successors s) :
    MoveSpec.LegalMove s.val t.val ∨
      (RMemory.other t.val = RMemory.own s.val ∧ RMemory.own t.val = RMemory.other s.val) := by
  rcases (game_move_iff s t).mp ⟨live, mem⟩ with legal | ⟨_, _, black, gray, turn⟩
  · exact Or.inl legal
  · refine Or.inr ?_
    rcases hs : s.val with ⟨bs, gs, ts⟩
    rcases ht : t.val with ⟨bt, gt, tt⟩
    rw [hs, ht] at black gray turn
    simp only at black gray turn
    subst black gray
    cases ts <;> simp only [AbstractGame.Player.other] at turn <;> subst turn <;>
      exact ⟨rfl, rfl⟩

theorem moving_eq_own (x : Board) : MoveSpec.moving x = RMemory.own x := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

theorem opposing_eq_other (x : Board) : MoveSpec.opposing x = RMemory.other x := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

/-- A catalogue entry on own marbles into vacant cells is a legal quiet move. -/
theorem quiet_successor (s : Rules.Position) (live : Rules.winner s = none) {m : Mv} (mem : m ∈ catalogue)
    (all : MoveSpec.AllOwn (RMemory.own s.val) m.sel)
    (vacOwn : MoveSpec.Vacant (RMemory.own s.val) m.entries)
    (vacOther : MoveSpec.Vacant (RMemory.other s.val) m.entries) :
    ∃ t ∈ Rules.successors s, RMemory.other t.val = Rules.replace (RMemory.own s.val) m.sel m.landed ∧
      RMemory.own t.val = RMemory.other s.val := by
  obtain ⟨gr, inSeg, inner⟩ := List.mem_flatMap.mp mem
  obtain ⟨dir, unit, eq⟩ := List.mem_filterMap.mp inner
  obtain ⟨landed, mapped, eq⟩ := Option.map_eq_some_iff.mp eq
  subst eq
  have form : MoveSpec.Formation gr.cells gr.axis := (formation_iff gr).mpr inSeg
  have trans := translate_complete dir gr.cells landed mapped
  have allOwn : MoveSpec.AllOwn (MoveSpec.moving s.val) gr.cells := by
    rw [moving_eq_own]; exact all
  have vacO : MoveSpec.Vacant (MoveSpec.moving s.val) (MoveSpec.entries gr.cells landed) := by
    rw [moving_eq_own]; exact vacOwn
  have vacW : MoveSpec.Vacant (MoveSpec.opposing s.val) (MoveSpec.entries gr.cells landed) := by
    rw [opposing_eq_other]; exact vacOther
  have rear : MoveSpec.Rearrange (MoveSpec.moving s.val) gr.cells landed
      (Rules.replace (RMemory.own s.val) gr.cells landed) := by
    rw [moving_eq_own]; exact (rearrange_iff _ _ _ _).mpr rfl
  have action : MoveSpec.Action (MoveSpec.moving s.val) (MoveSpec.opposing s.val) gr.cells gr.axis dir
      (Rules.replace (RMemory.own s.val) gr.cells landed) (MoveSpec.opposing s.val) :=
    ⟨landed, allOwn, trans, vacO, rear, Or.inl ⟨vacW, rfl⟩⟩
  have src := (source_live_iff s).mpr live
  rcases s with ⟨⟨bs, gs, tn⟩, valid⟩
  cases tn
  · have legal : MoveSpec.LegalMove ⟨bs, gs, .first⟩
        ⟨Rules.replace bs gr.cells landed, gs, .second⟩ :=
      ⟨src, rfl, _, _, dir, _, _, form, (unit_iff dir).mpr unit, action, rfl, rfl⟩
    let t : Rules.Position := ⟨_, legal_preserves_valid legal⟩
    have phys : t ∈ Rules.physicalTargets ⟨⟨bs, gs, .first⟩, valid⟩ := (physical_iff_spec _ t).mpr legal
    have blocked : Rules.physicalTargets ⟨⟨bs, gs, .first⟩, valid⟩ ≠ [] := fun empty => by
      simp [empty] at phys
    exact ⟨t, by rw [Rules.no_added_pass live blocked]; exact phys, rfl, rfl⟩
  · have legal : MoveSpec.LegalMove ⟨bs, gs, .second⟩
        ⟨bs, Rules.replace gs gr.cells landed, .first⟩ :=
      ⟨src, rfl, _, _, dir, _, _, form, (unit_iff dir).mpr unit, action, rfl, rfl⟩
    let t : Rules.Position := ⟨_, legal_preserves_valid legal⟩
    have phys : t ∈ Rules.physicalTargets ⟨⟨bs, gs, .second⟩, valid⟩ := (physical_iff_spec _ t).mpr legal
    have blocked : Rules.physicalTargets ⟨⟨bs, gs, .second⟩, valid⟩ ≠ [] := fun empty => by
      simp [empty] at phys
    exact ⟨t, by rw [Rules.no_added_pass live blocked]; exact phys, rfl, rfl⟩

/-- A push needs the cell behind the pushed marble free of the pusher's marbles. -/
theorem push_next_free {o w : CellSet} {dir : MoveSpec.Vector} {front : Cell10} {pushed : List Cell10}
    {last : Option Cell10} (run : MoveSpec.Run w dir (some front) pushed last) (ne : pushed ≠ [])
    (free : MoveSpec.EndpointFree o last) (disj : ∀ z, ¬ (o.has z = true ∧ w.has z = true)) :
    (Rules.neighbor front dir).any o.has = false := by
  cases run with
  | empty => exact False.elim (ne rfl)
  | stone _ _ next advance tail =>
    rw [(advance_iff front dir next).mp advance]
    cases next with
    | none => rfl
    | some n =>
      simp only [Option.any_some]
      apply Bool.eq_false_iff.mpr
      intro own
      cases tail with
      | empty => exact absurd own (by simp [free n rfl])
      | stone _ occupied _ _ _ => exact disj n ⟨own, occupied⟩

/-! ## Safe entries -/

theorem own_other_disjoint (x : Rules.Position) (live : Rules.winner x = none) (z : Cell10) :
    ¬ ((RMemory.own x.val).has z = true ∧ (RMemory.other x.val).has z = true) := by
  have board := (live_iff x.val).mpr (Rules.live_of_no_winner x live)
  have sep := board.1 z
  rcases hx : x.val with ⟨bx, gx, tn⟩
  rw [hx] at sep
  cases tn
  · exact sep
  · exact fun both => sep ⟨both.2, both.1⟩

theorem counts (x : Rules.Position) (live : Rules.winner x = none) :
    Rules.count (RMemory.own x.val) = 3 ∧ Rules.count (RMemory.other x.val) = 3 := by
  have board := (live_iff x.val).mpr (Rules.live_of_no_winner x live)
  have black := board.2.1
  have gray := board.2.2
  rcases hx : x.val with ⟨bx, gx, tn⟩
  rw [hx] at black gray
  cases tn
  · exact ⟨black, gray⟩
  · exact ⟨gray, black⟩

theorem winner_none_of_counts (x : Rules.Position) (own : Rules.count (RMemory.own x.val) = 3)
    (other : Rules.count (RMemory.other x.val) = 3) : Rules.winner x = none := by
  rcases x with ⟨⟨bx, gx, tn⟩, valid⟩
  cases tn <;> simp_all [Rules.winner, Rules.boardWinner, RMemory.own, RMemory.other]

theorem kappa_of_safe (t : Rules.Position) (safe : safeEntry t = true) :
    kappa t.val = tableOf (RMemory.other t.val) + 1 := by
  simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe
  obtain ⟨live, both, quiet⟩ := safe
  have notOwn : RMemory.bothCenters (RMemory.own t.val) = false := by
    apply Bool.eq_false_iff.mpr
    intro own
    simp only [RMemory.bothCenters, Bool.and_eq_true] at own both
    exact own_other_disjoint t live .e ⟨own.1, both.1⟩
  have both' : RMemory.bothCenters (RMemory.other t.val) = true := both
  simp [kappa, quiet, notOwn, both']

/-- A slow arrival: both centers and no third marble outside `d`, `g`. -/
theorem slow_arrival (r : CellSet) (both : RMemory.bothCenters r = true) (slow : 6 ≤ tableOf r)
    (three : Rules.count r = 3) :
    r = CellSet.ofList [d, e, f] ∨ r = CellSet.ofList [e, f, g] := by
  rcases r with ⟨ra, rb, rc, rd, re, rf, rg, rh, ri, rj⟩
  simp only [RMemory.bothCenters, CellSet.has, Bool.and_eq_true] at both
  obtain ⟨rfl, rfl⟩ := both
  have outer : ra = false ∧ rb = false ∧ rc = false ∧ rh = false ∧ ri = false ∧ rj = false := by
    revert slow
    cases ra <;> cases rb <;> cases rc <;> cases rh <;> cases ri <;> cases rj <;>
      simp [tableOf, CellSet.has]
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := outer
  cases rd <;> cases rg <;> first | (exfalso; revert three; decide) | decide

/-- The ejection patterns against `r` that do not use a center. -/
def unguarded (r : CellSet) : List (List Cell10 × Cell10) :=
  RMemory.ejectionPairs.filter fun p => r.has p.2 && !p.1.contains e && !p.1.contains f

/-- Holding no center, the side to move can only eject through an unguarded pattern. -/
theorem immediate_unguarded {x : Board} (noc : noCenter (RMemory.own x) = true)
    (imm : RMemory.immediate x = true) :
    ∃ p ∈ unguarded (RMemory.other x), RMemory.hasAll (RMemory.own x) p.1 = true := by
  obtain ⟨p, inPairs, hit⟩ := List.any_eq_true.mp imm
  simp only [Bool.and_eq_true] at hit
  simp only [noCenter, Bool.and_eq_true, Bool.not_eq_true'] at noc
  have absent (z : Cell10) (no : (RMemory.own x).has z = false) : p.1.contains z = false := by
    apply Bool.eq_false_iff.mpr
    intro inside
    have := List.all_eq_true.mp hit.1 z (by simpa using inside)
    simp [no] at this
  refine ⟨p, List.mem_filter.mpr ⟨inPairs, ?_⟩, hit.1⟩
  simp only [hit.2, absent .e noc.1, absent .f noc.2, Bool.not_false, Bool.and_self]

/-- A quiet entry to `r`, with no center left to the other side, is safe or meets an
unguarded pattern. Its cost is `tableOf r + 2`. -/
theorem entry_or_threat (s : Rules.Position) (live : Rules.winner s = none) (notC0 : c0 s.val = false)
    {m : Mv} (mem : m ∈ catalogue) (all : MoveSpec.AllOwn (RMemory.own s.val) m.sel)
    (vacOwn : MoveSpec.Vacant (RMemory.own s.val) m.entries)
    (vacOther : MoveSpec.Vacant (RMemory.other s.val) m.entries)
    {r : CellSet} (eq : r = Rules.replace (RMemory.own s.val) m.sel m.landed)
    (both : RMemory.bothCenters r = true) (three : Rules.count r = 3)
    (noc : noCenter (RMemory.other s.val) = true) {n : Nat} (le : tableOf r + 2 ≤ n) :
    baseLe n s = true ∨ ∃ p ∈ unguarded r, RMemory.hasAll (RMemory.other s.val) p.1 = true := by
  obtain ⟨t, inSucc, otherT, ownT⟩ := quiet_successor s live mem all vacOwn vacOther
  rw [← eq] at otherT
  by_cases imm : RMemory.immediate t.val = true
  · right
    have noc' : noCenter (RMemory.own t.val) = true := by rw [ownT]; exact noc
    have := immediate_unguarded noc' imm
    rwa [otherT, ownT] at this
  · left
    have tLive : Rules.winner t = none := winner_none_of_counts t
      (by rw [ownT]; exact (counts s live).2) (by rw [otherT]; exact three)
    have safe : safeEntry t = true := by
      have both' : RMemory.bothCenters (RMemory.other t.val) = true := by rw [otherT]; exact both
      simp [safeEntry, safeArrival, tLive, both', imm]
    simp only [baseLe, notC0, Bool.false_eq_true, ↓reduceIte]
    apply List.any_eq_true.mpr
    refine ⟨t, inSucc, ?_⟩
    have cost : kappa t.val + 1 ≤ n := by
      rw [kappa_of_safe t safe, otherT]
      omega
    simp [safe, cost]

/-! ## The slow C1 lemma

The chapter lists the shapes by reversing the entry into `def` or `efg`: single moves,
pairs arriving on `ef`, and a pair moving sideways onto `de` or `fg` beside a center
already held (`abf`, `fhi`, `bce`, `eij`). The last four have a faster entry like `bdf`
and are listed in `fastRows`. -/

def set (xs : List Cell10) : CellSet := CellSet.ofList xs

def mv (sel : List Cell10) (dir : MoveSpec.Vector) : Mv :=
  (catalogue.find? fun m => m.sel == sel && m.dir == dir).getD ⟨[], none, (0, 0), []⟩

def east : MoveSpec.Vector := (1, 0)
def west : MoveSpec.Vector := (-1, 0)
def se : MoveSpec.Vector := (0, 1)
def sw : MoveSpec.Vector := (-1, 1)
def ne : MoveSpec.Vector := (1, -1)
def nw : MoveSpec.Vector := (0, -1)

/-- The shapes that remain: `adf`, `deg` and their copies. -/
def keptRows : List CellSet :=
  [set [a, d, f], set [c, e, g], set [d, f, h], set [e, g, j], set [d, e, g], set [d, f, g]]

/-- The excluded shapes, each with its entry of cost 7: `bdf`, `bfg` and the reversal's four more. -/
def fastRows : List (CellSet × Mv) :=
  [(set [b, d, f], mv [d] east), (set [b, e, g], mv [g] west),
   (set [d, f, i], mv [d] east), (set [e, g, i], mv [g] west),
   (set [b, f, g], mv [f, g] west), (set [b, d, e], mv [d, e] east),
   (set [f, g, i], mv [f, g] west), (set [d, e, i], mv [d, e] east),
   (set [a, b, f], mv [a] se), (set [f, h, i], mv [h] ne),
   (set [b, c, e], mv [c] sw), (set [e, i, j], mv [j] nw)]

/-- `afg` and its copies, with the entry of cost 5 leaving a corner. -/
def cornerRows : List (CellSet × Mv) :=
  [(set [a, f, g], mv [f, g] west), (set [c, d, e], mv [d, e] east),
   (set [f, g, h], mv [f, g] west), (set [d, e, j], mv [d, e] east)]

def slowOrigins : List CellSet := keptRows ++ fastRows.map Prod.fst ++ cornerRows.map Prod.fst

/-- A reversed entry: its shape is listed, a push is blocked by the third marble,
and the center it lacks is entered. -/
def entryFact (m : Mv) (o : CellSet) : Bool :=
  slowOrigins.contains o &&
    (m.sel.length == 1 || match m.entries with
      | [front] => (Rules.neighbor front m.dir).any o.has
      | _ => true) &&
    (o.has e || m.entries.contains e) && (o.has f || m.entries.contains f)

theorem entry_facts_ok :
    (catalogue.all fun m => [set [d, e, f], set [e, f, g]].all fun r =>
      !fits m r || !RMemory.oneCenter (origin m r) || entryFact m (origin m r)) = true := by
  decide +kernel

/-- The row's move is a quiet entry into the missing center, ending on both centers. -/
def rowMoveOk (row : CellSet × Mv) : Bool :=
  let r := Rules.replace row.1 row.2.sel row.2.landed
  catalogue.contains row.2 && row.2.sel.all row.1.has &&
    row.2.entries.all (fun x => !row.1.has x && (x == e || x == f)) &&
    RMemory.bothCenters r && Rules.count r == 3

theorem fast_rows_ok : (fastRows.all fun row =>
    rowMoveOk row && decide (tableOf (Rules.replace row.1 row.2.sel row.2.landed) + 2 ≤ 7) &&
      (unguarded (Rules.replace row.1 row.2.sel row.2.landed)).isEmpty) = true := by
  decide +kernel

def slowFirst (o : CellSet) : Bool :=
  Frame4.all.any fun fr => o.transform fr == set [a, d, f] || o.transform fr == set [a, f, g] ||
    o.transform fr == set [d, e, g]

theorem kept_rows_ok : (keptRows.all fun o =>
    slowFirst o && Frame4.all.all fun fr => o.transform fr != set [a, f, g]) = true := by
  decide +kernel

/-- The only pattern against the corner is the row's copy of `bc`. -/
theorem corner_rows_ok : (cornerRows.all fun row =>
    rowMoveOk row && decide (tableOf (Rules.replace row.1 row.2.sel row.2.landed) + 2 ≤ 7) &&
      slowFirst row.1 &&
      (unguarded (Rules.replace row.1 row.2.sel row.2.landed)).all fun p =>
        Frame4.all.all fun fr => row.1.transform fr != set [a, f, g] ||
          (p.1.contains (frameCell fr b) && p.1.contains (frameCell fr c))) = true := by
  decide +kernel

theorem own_transform (fr : Frame4) (x : Board) :
    RMemory.own (transform fr x) = (RMemory.own x).transform fr := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

theorem other_transform (fr : Frame4) (x : Board) :
    RMemory.other (transform fr x) = (RMemory.other x).transform fr := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

theorem slowShape_of (x : Board) (first : slowFirst (RMemory.own x) = true)
    (second : ∀ fr, (RMemory.own x).transform fr = set [a, f, g] →
      (RMemory.other x).has (frameCell fr b) = true ∧ (RMemory.other x).has (frameCell fr c) = true) :
    slowShape x = true := by
  have hasFrame (z : Cell10) (fr : Frame4) :
      ((RMemory.other x).transform fr).has z = (RMemory.other x).has (frameCell fr z) := by
    simp [CellSet.transform]
  simp only [slowShape, Bool.and_eq_true]
  constructor
  · simp only [slowFirst, set] at first
    simpa only [own_transform] using first
  · apply List.all_eq_true.mpr
    intro fr _
    simp only [own_transform, other_transform, hasFrame]
    by_cases shape : (RMemory.own x).transform fr = set [a, f, g]
    · have := second fr shape
      simp [this.1, this.2]
    · have : ((RMemory.own x).transform fr != CellSet.ofList [a, f, g]) = true := by
        simpa [set] using shape
      simp [this]

/-- **Slow C1**, by the chapter's route: the third marble of a slow entry stays on `d` or
`g`; reversing the entry lists the shapes; the third marble blocks a push, so the other
center is empty; `bdf`-like shapes enter for 7; `afg` enters for 5 unless the other side
has `bc`. The theorem does not use the table. -/
theorem slow_c1 (s : Rules.Position) (live : Rules.winner s = none)
    (one : RMemory.oneCenter (RMemory.own s.val) = true) (notC0 : c0 s.val = false)
    (nine : baseLe 9 s = true) (slow : baseLe 7 s = false) :
    noCenter (RMemory.other s.val) = true ∧ slowShape s.val = true := by
  simp only [baseLe, notC0, Bool.false_eq_true, ↓reduceIte] at nine slow
  obtain ⟨t, inSucc, hit⟩ := List.any_eq_true.mp nine
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨safe, cost⟩ := hit
  have tooSlow := List.any_eq_false.mp slow t inSucc
  simp only [safe, Bool.true_and, decide_eq_true_eq] at tooSlow
  rw [kappa_of_safe t safe] at tooSlow
  have safe' := safe
  simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe'
  obtain ⟨tLive, both, _⟩ := safe'
  have arrival := slow_arrival (RMemory.other t.val) both (by omega) (counts t tLive).2
  rcases move_or_pass s t live inSucc with legal | ⟨same, _⟩
  rotate_left
  · rw [same] at both
    simp [c0, both] at notC0
  obtain ⟨m, inCat, all, vac, eq, branch⟩ := anatomy legal
  obtain ⟨sameOwn, fit⟩ := own_eq_origin all vac eq
  have fact : entryFact m (RMemory.own s.val) = true := by
    have row := List.all_eq_true.mp entry_facts_ok m inCat
    have inRow := List.all_eq_true.mp row (RMemory.other t.val) (by
      rcases arrival with h | h <;> simp [h, set])
    rw [← sameOwn] at inRow
    simpa [← sameOwn, fit, one] using inRow
  simp only [entryFact, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at fact
  obtain ⟨⟨⟨listed, block⟩, hasE⟩, hasF⟩ := fact
  have disj := own_other_disjoint s live
  have quiet : MoveSpec.Vacant (RMemory.other s.val) m.entries := by
    rcases branch with ⟨vacant, _⟩ | ⟨_, front, pushed, last, _, _, _, ent, run, nonempty, short, free, _, _⟩
    · exact vacant
    · exfalso
      have next := push_next_free run nonempty free disj
      have len : pushed.length ≠ 0 := by simpa using nonempty
      rcases block with single | blocked
      · omega
      · have entries' : m.entries = [front] := ent
        rw [entries'] at blocked
        simp [next] at blocked
  have center (z : Cell10) (held : (RMemory.own s.val).has z = true ∨ z ∈ m.entries) :
      (RMemory.other s.val).has z = false := by
    apply Bool.eq_false_iff.mpr
    intro inOther
    rcases held with own | entered
    · exact disj z ⟨own, inOther⟩
    · simp [quiet z entered] at inOther
  have noc : noCenter (RMemory.other s.val) = true := by
    simp only [noCenter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨center .e (by simpa using hasE), center .f (by simpa using hasF)⟩
  refine ⟨noc, ?_⟩
  simp only [slowOrigins, List.contains_iff_mem, List.mem_append, List.mem_map] at listed
  have vacOf {row : CellSet × Mv} (rowEq : row.1 = RMemory.own s.val) (ok : rowMoveOk row = true) :
      MoveSpec.Vacant (RMemory.other s.val) row.2.entries := by
    simp only [rowMoveOk, Bool.and_eq_true] at ok
    intro x inEntries
    have := List.all_eq_true.mp ok.1.1.2 x inEntries
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    simp only [noCenter, Bool.and_eq_true, Bool.not_eq_true'] at noc
    rcases this.2 with rfl | rfl
    · exact noc.1
    · exact noc.2
  have entryOf {row : CellSet × Mv} (rowEq : row.1 = RMemory.own s.val) (ok : rowMoveOk row = true)
      {n : Nat} (le : tableOf (Rules.replace row.1 row.2.sel row.2.landed) + 2 ≤ n) :
      baseLe n s = true ∨ ∃ p ∈ unguarded (Rules.replace row.1 row.2.sel row.2.landed),
        RMemory.hasAll (RMemory.other s.val) p.1 = true := by
    have vacant := vacOf rowEq ok
    simp only [rowMoveOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    obtain ⟨⟨⟨⟨inC, sel⟩, entries⟩, bothR⟩, threeR⟩ := ok
    rw [rowEq] at sel entries bothR threeR le ⊢
    exact entry_or_threat s live notC0 inC (fun x inSel => List.all_eq_true.mp sel x inSel)
      (fun x inE => by
        have := List.all_eq_true.mp entries x inE
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1)
      vacant rfl bothR threeR noc le
  have notSeven : baseLe 7 s = true → False := by
    intro fast
    simp only [baseLe, notC0, Bool.false_eq_true, ↓reduceIte] at fast
    rw [slow] at fast
    cases fast
  rcases listed with (kept | ⟨row, inRows, rowEq⟩) | ⟨row, inRows, rowEq⟩
  · have ok := List.all_eq_true.mp kept_rows_ok _ kept
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    refine slowShape_of s.val ok.1 fun fr shape => ?_
    have := ok.2 fr (by cases fr <;> decide)
    simp [shape] at this
  · exfalso
    have ok := List.all_eq_true.mp fast_rows_ok row inRows
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
    rcases entryOf rowEq ok.1.1 ok.1.2 with fast | ⟨p, inP, _⟩
    · exact notSeven fast
    · rw [ok.2] at inP
      simp at inP
  · have ok := List.all_eq_true.mp corner_rows_ok row inRows
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨rowOk, le⟩, first⟩, patterns⟩ := ok
    rw [rowEq] at first
    refine slowShape_of s.val first fun fr shape => ?_
    rcases entryOf rowEq rowOk le with fast | ⟨p, inP, held⟩
    · exact False.elim (notSeven fast)
    · have pat := patterns p inP fr (by cases fr <;> decide)
      rw [rowEq] at pat
      simp only [shape, Bool.or_eq_true, bne_iff_ne, ne_eq, not_true_eq_false, false_or,
        Bool.and_eq_true] at pat
      exact ⟨List.all_eq_true.mp held _ (by simpa using pat.1),
        List.all_eq_true.mp held _ (by simpa using pat.2)⟩

/-! ## Reversal tables

The chapter fixes the other side's marbles and reverses the mover's. A push changes the
other side, so it is ruled out separately: the pushed marble must land, and the mover needs
two marbles in line. A forced pass is ruled out because the position has a move. -/

theorem filter_length_le {x y : Cell10 → Bool} (sub : ∀ z, x z = true → y z = true) (l : List Cell10) :
    (l.filter x).length ≤ (l.filter y).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons z l ih =>
    by_cases hx : x z = true
    · simp [hx, sub z hx]
      exact ih
    · by_cases hy : y z = true
      · simp [hx, hy]
        omega
      · simp [hx, hy]
        exact ih

theorem filter_length_lt {x y : Cell10 → Bool} (sub : ∀ z, x z = true → y z = true) {l : List Cell10}
    {z : Cell10} (mem : z ∈ l) (yes : y z = true) (no : x z = false) :
    (l.filter x).length < (l.filter y).length := by
  induction l with
  | nil => cases mem
  | cons u l ih =>
    by_cases same : u = z
    · subst same
      simp only [List.filter_cons, yes, no, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (filter_length_le sub l)
    · have tail : z ∈ l := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h.symm same
        · exact h
      have lt := ih tail
      by_cases hx : x u = true
      · simp [hx, sub u hx]
        omega
      · by_cases hy : y u = true
        · simp [hx, hy]
          omega
        · simp [hx, hy]
          exact lt

/-- A live result of a push: the pushed marble lands on the next cell. -/
theorem push_lands {w w' : CellSet} {dir : MoveSpec.Vector} {front : Cell10} {pushed shifted : List Cell10}
    {last : Option Cell10} (run : MoveSpec.Run w dir (some front) pushed last) (ne : pushed ≠ [])
    (trans : MoveSpec.Transport dir pushed shifted) (rear : MoveSpec.Rearrange w pushed shifted w')
    (three : Rules.count w = 3) (three' : Rules.count w' = 3) :
    (Rules.neighbor front dir).any w'.has = true := by
  cases run with
  | empty => exact False.elim (ne rfl)
  | stone _ occupied next advance tail =>
    cases trans with
    | inside _ target adjacent _ =>
      rw [(neighbor_some_iff front target dir).mpr adjacent]
      simp only [Option.any_some]
      exact (rear target).mpr (Or.inr (by simp))
    | outside _ off rest =>
      exfalso
      have none : next = none := by
        cases next with
        | none => rfl
        | some n => exact False.elim (off n advance)
      subst none
      cases tail
      cases rest
      have lt : Rules.count w' < Rules.count w := by
        apply filter_length_lt (z := front) (fun z hz => ?_) (by simp) occupied
        · apply Bool.eq_false_iff.mpr
          intro inside
          have := (rear front).mp inside
          simp at this
        · rcases (rear z).mp hz with kept | added
          · exact kept.1
          · cases added
      omega

/-- The board with the given mover to play. -/
def before (mover : Player) (o w : CellSet) : Board :=
  match mover with
  | .first => ⟨o, w, .first⟩
  | .second => ⟨w, o, .second⟩

theorem board_eq_before (x : Board) : x = before x.turn (RMemory.own x) (RMemory.other x) := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> rfl

/-- `m` could be a push ending with the other side on `w'`. -/
def pushPossible (m : Mv) (w' : CellSet) : Bool :=
  decide (2 ≤ m.sel.length) && match m.entries with
    | [front] => (Rules.neighbor front m.dir).any w'.has
    | _ => false

def disjointSets (x y : CellSet) : Bool := Cell10.all.all fun z => !(x.has z && y.has z)

/-- The reversal of `target`: every move into it from a mover satisfying `pred` is a row. -/
def preCheck (rows : List (Board × Board)) (target : Board) (pred : CellSet → Bool) : Bool :=
  let r := RMemory.other target
  let w' := RMemory.own target
  let mover := target.turn.other
  (!pred r || !(Rules.rawTargets (before mover r w')).isEmpty) &&
  catalogue.all fun m =>
    let o := origin m r
    !fits m r || !pred o ||
      (!pushPossible m w' &&
        (!(disjointSets o w' && m.entries.all fun x => !w'.has x) ||
          rows.contains (before mover o w', target)))

theorem pre_of_check {rows : List (Board × Board)} {target : Board} {pred : CellSet → Bool}
    (check : preCheck rows target pred = true) (s t : Rules.Position) (live : Rules.winner s = none)
    (mem : t ∈ Rules.successors s) (same : t.val = target) (holds : pred (RMemory.own s.val) = true)
    (tLive : Rules.winner t = none) :
    (s.val, t.val) ∈ rows := by
  subst same
  have turnEq : s.val.turn = t.val.turn.other := by
    have := Rules.move_turn (s := s) (t := t) ⟨live, mem⟩
    simp only [Rules.game_turn] at this
    rw [this, AbstractGame.Player.other_other]
  simp only [preCheck, Bool.and_eq_true] at check
  obtain ⟨passCheck, moves⟩ := check
  have disj := own_other_disjoint s live
  rcases (game_move_iff s t).mp ⟨live, mem⟩ with legal | pass
  · obtain ⟨m, inCat, all, vac, eq, branch⟩ := anatomy legal
    obtain ⟨sameOwn, fit⟩ := own_eq_origin all vac eq
    have row := List.all_eq_true.mp moves m inCat
    simp only [← sameOwn, fit, holds, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at row
    obtain ⟨noPush, quietRow⟩ := row
    rcases branch with ⟨vacant, sameOther⟩ | ⟨_, front, pushed, last, shifted, _, _, ent, run, nonempty, short, _, trans, rear⟩
    · rcases quietRow with blocked | listed
      · exfalso
        have okDisjoint : disjointSets (RMemory.own s.val) (RMemory.own t.val) = true := by
          apply List.all_eq_true.mpr
          intro z _
          rw [sameOther]
          have no := disj z
          cases h1 : (RMemory.own s.val).has z <;> cases h2 : (RMemory.other s.val).has z <;>
            first | rfl | exact absurd ⟨h1, h2⟩ no
        have okEntries : (m.entries.all fun x => !(RMemory.own t.val).has x) = true := by
          apply List.all_eq_true.mpr
          intro x inE
          rw [sameOther, vacant x inE]
          rfl
        simp [okDisjoint, okEntries] at blocked
      · have boardS : s.val = before t.val.turn.other (RMemory.own s.val) (RMemory.own t.val) := by
          rw [sameOther, ← turnEq]
          exact board_eq_before s.val
        rw [boardS]
        simpa using listed
    · exfalso
      have len : pushed.length ≠ 0 := by simpa using nonempty
      have lands := push_lands run nonempty trans rear (counts s live).2 (counts t tLive).1
      have entries' : m.entries = [front] := ent
      have possible : pushPossible m (RMemory.own t.val) = true := by
        simp only [pushPossible, entries', lands, Bool.and_true, decide_eq_true_eq]
        omega
      simp [possible] at noPush
  · obtain ⟨_, absent, black, gray, turn⟩ := pass
    exfalso
    have rawEmpty := (raw_empty_iff_no_legal s.val).mpr absent
    have ownEq : RMemory.other t.val = RMemory.own s.val ∧ RMemory.own t.val = RMemory.other s.val := by
      rcases hs : s.val with ⟨bs, gs, ts⟩
      rcases ht : t.val with ⟨bt, gt, tt⟩
      rw [hs, ht] at black gray turn
      simp only at black gray turn
      subst black gray
      cases ts <;> simp only [AbstractGame.Player.other] at turn <;> subst turn <;> exact ⟨rfl, rfl⟩
    have boardS : s.val = before t.val.turn.other (RMemory.other t.val) (RMemory.own t.val) := by
      rw [ownEq.1, ownEq.2, ← turnEq]
      exact board_eq_before s.val
    rw [ownEq.1] at passCheck
    simp only [holds, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff] at passCheck
    rw [ownEq.2, ← turnEq, ← board_eq_before] at passCheck
    exact passCheck rawEmpty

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

private theorem conceded_raw_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (c0 s.val || (Rules.successors s).any safeEntry) =
      conceded10 (Rules.own s.val).encode (Rules.opponent s.val).encode := by
  unfold conceded10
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
    simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, conceded_raw_eq10 t htl, hto, htw]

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

private theorem successors_length_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    (Rules.successors s).length =
      (XFoundation.Fast10.succs10 (Rules.own s.val).encode (Rules.opponent s.val).encode).length := by
  have h := congrArg List.length (XFoundation.Fast10.successors_map_val s hl)
  simpa only [List.length_map] using h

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
  let src := before mover r w'
  (!pred r || (XFoundation.Fast10.live10 src.black.encode src.gray.encode &&
    !(XFoundation.Fast10.rawSuccs10 (Rules.own src).encode (Rules.opponent src).encode).isEmpty)) &&
  catalogue.all fun m =>
    let o := origin m r
    !fits m r || !pred o ||
      (!pushPossible m w' &&
        (!(disjointSets o w' && m.entries.all fun x => !w'.has x) ||
          rows.contains (before mover o w', target)))

private theorem preCheck_eq10 (rows : List (Board × Board)) (target : Board) (pred : CellSet → Bool) :
    preCheck rows target pred = preCheck10 rows target pred := by
  unfold preCheck preCheck10
  dsimp only
  rw [rawTargets_isEmpty_eq10]
  cases XFoundation.Fast10.live10 _ _ <;> simp

/-- Each row is a real move. With `pre_of_check`, the rows are exactly the moves in. -/
theorem rows_are_moves : ((qpRows ++ npRows ++ nxRows ++ ebRows).all fun r =>
    if h : Rules.liveBoard r.1 = true then
      (Rules.successors (StrongSolution.posOf r.1 h)).any fun t => t.val == r.2
    else false) = true := by
  have heq : ∀ (r : Board × Board),
      (if h : Rules.liveBoard r.1 = true then
        (Rules.successors (StrongSolution.posOf r.1 h)).any fun t => t.val == r.2
      else false) =
      (XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).any fun p =>
          XFoundation.Fast10.decodeNext r.1.turn p == r.2) := by
    intro r
    by_cases h : Rules.liveBoard r.1 = true
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      exact XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf r.1 h) h
        (fun x => x == r.2) (fun p => XFoundation.Fast10.decodeNext r.1.turn p == r.2)
        (fun _ _ => rfl)
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

def noCenterSet (x : CellSet) : Bool := noCenter x

theorem qp_check : preCheck qpRows qStar RMemory.oneCenter = true := by
  rw [preCheck_eq10]; decide +kernel
theorem nx_check : preCheck nxRows xStar noCenterSet = true := by
  rw [preCheck_eq10]; decide +kernel
theorem np_check : ((deepWinsB ++ [deepWinS]).all fun x => preCheck npRows x noCenterSet) = true := by
  simp only [preCheck_eq10]; decide +kernel
theorem eb_check : (longLosses.all fun x => preCheck ebRows x noCenterSet) = true := by
  simp only [preCheck_eq10]; decide +kernel

theorem own_one_of_kindS (x : Board) (kind : kindS x = true) : RMemory.oneCenter (RMemory.own x) = true := by
  rcases x with ⟨_, _, tn⟩
  simp only [kindS, Bool.and_eq_true] at kind
  cases tn
  · exact kind.1
  · exact kind.2

theorem own_none_of_kindE (x : Board) (kind : kindE x = true) : noCenterSet (RMemory.own x) = true := by
  rcases x with ⟨_, _, tn⟩
  simp only [kindE, Bool.and_eq_true] at kind
  cases tn
  · exact kind.1
  · exact kind.2

theorem own_none_of_kindN (x : Board) (kind : kindN x = true) : noCenterSet (RMemory.own x) = true :=
  (Bool.and_eq_true _ _ ▸ kind).1

theorem target_live (t : Rules.Position) (eq : Rules.liveBoard t.val = true) : Rules.winner t = none :=
  Rules.live_board_no_winner t.val eq

/-- The two S entries into Q*, by reversing `afg`. -/
theorem qstar_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val = qStar) : (s.val, t.val) ∈ qpRows :=
  pre_of_check qp_check s t live mem target (own_one_of_kindS _ kind)
    (target_live t (by rw [target]; decide +kernel))

/-- The four N entries into X*: `f` must arrive, from `b`, `c`, `i` or `j`. -/
theorem n_xstar_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val = xStar) : (s.val, t.val) ∈ nxRows :=
  pre_of_check nx_check s t live mem target (own_none_of_kindN _ kind)
    (target_live t (by rw [target]; decide +kernel))

/-- The seven N entries into the deep wins. -/
theorem n_deep_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindN s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ deepWinsB ++ [deepWinS]) : (s.val, t.val) ∈ npRows := by
  have live' : Rules.liveBoard t.val = true := by
    revert target
    generalize t.val = x
    intro target
    have every : ((deepWinsB ++ [deepWinS]).all Rules.liveBoard) = true := by decide +kernel
    exact List.all_eq_true.mp every x target
  exact pre_of_check (List.all_eq_true.mp np_check _ target) s t live mem rfl (own_none_of_kindN _ kind)
    (target_live t live')

/-- The three E entries into T1, T2. -/
theorem e_long_pre (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true)
    (mem : t ∈ Rules.successors s) (target : t.val ∈ longLosses) : (s.val, t.val) ∈ ebRows := by
  have live' : Rules.liveBoard t.val = true := by
    revert target
    generalize t.val = x
    intro target
    have every : (longLosses.all Rules.liveBoard) = true := by decide +kernel
    exact List.all_eq_true.mp every x target
  exact pre_of_check (List.all_eq_true.mp eb_check _ target) s t live mem rfl (own_none_of_kindE _ kind)
    (target_live t live')

/-! ## Lemma Q8

If `q > 8` then some reply leaves the attacker in slow C1. A push from S is `de` or `fg`
and hands over both centers, so that reply is quiet: the attacker keeps its marbles and
the defender gives up its center. The slow shapes are then treated one at a time. -/

theorem tableOf_le (o : CellSet) : tableOf o ≤ 7 := by
  unfold tableOf
  split
  · omega
  · split <;> omega

theorem kappa_of_c0 (x : Board) (h : c0 x = true) : kappa x ≤ 7 := by
  have bound := tableOf_le (RMemory.own x)
  simp only [c0, Bool.or_eq_true] at h
  unfold kappa
  by_cases imm : RMemory.immediate x = true
  · simp [imm]
  · have both : RMemory.bothCenters (RMemory.own x) = true := by
      rcases h with h | h
      · exact absurd h imm
      · exact h
    simp [imm, both, bound]

theorem base_of_c0 {n : Nat} (x : Rules.Position) (h : c0 x.val = true) (le : 7 ≤ n) : baseLe n x = true := by
  have := kappa_of_c0 x.val h
  simp only [baseLe, h, ↓reduceIte, decide_eq_true_eq]
  omega

/-- After a concession, every reply is within 9. -/
theorem base_nine (t : Rules.Position) (reply : (c0 t.val || (Rules.successors t).any safeEntry) = true) :
    baseLe 9 t = true := by
  by_cases h : c0 t.val = true
  · exact base_of_c0 t h (by omega)
  · have h' : c0 t.val = false := by simpa using h
    simp only [h', Bool.false_or] at reply
    obtain ⟨v, inV, safe⟩ := List.any_eq_true.mp reply
    simp only [baseLe, h', Bool.false_eq_true, ↓reduceIte]
    apply List.any_eq_true.mpr
    refine ⟨v, inV, ?_⟩
    have cost : kappa v.val + 1 ≤ 9 := by
      have := tableOf_le (RMemory.other v.val)
      rw [kappa_of_safe v safe]
      omega
    simp [safe, cost]

/-- The two pushes that do not eject: `de` to the right and `fg` to the left. -/
theorem pushes_take_both : (catalogue.all fun m =>
    !(decide (2 ≤ m.sel.length) && match m.entries with
      | [front] => (Rules.neighbor front m.dir).isSome
      | _ => false) ||
      (m.landed.contains e && m.landed.contains f)) = true := by
  decide +kernel

theorem any_isSome {o : Option Cell10} {p : Cell10 → Bool} (h : o.any p = true) : o.isSome = true := by
  cases o with
  | none => cases h
  | some _ => rfl

/-- A side without a center cannot reach both centers while the other side holds them. -/
theorem no_arrival_against_both (u v : Rules.Position) (live : Rules.winner u = none)
    (mem : v ∈ Rules.successors u) (both : RMemory.bothCenters (RMemory.other u.val) = true) :
    RMemory.bothCenters (RMemory.other v.val) = false := by
  apply Bool.eq_false_iff.mpr
  intro bothV
  simp only [RMemory.bothCenters, Bool.and_eq_true] at both bothV
  have disj := own_other_disjoint u live
  have noOwn (z : Cell10) (held : (RMemory.other u.val).has z = true) : (RMemory.own u.val).has z = false := by
    apply Bool.eq_false_iff.mpr
    exact fun own => disj z ⟨own, held⟩
  rcases move_or_pass u v live mem with legal | ⟨same, _⟩
  · obtain ⟨m, _, all, _, eq, branch⟩ := anatomy legal
    have enters (z : Cell10) (held : (RMemory.other u.val).has z = true)
        (arrives : (RMemory.other v.val).has z = true) : z ∈ m.entries := by
      rw [eq] at arrives
      simp only [Rules.replace, CellSet.has_ofFunction, noOwn z held, Bool.false_and, Bool.false_or] at arrives
      have landed : z ∈ m.landed := by simpa using arrives
      have notSel : z ∉ m.sel := fun inSel => by
        have := all z inSel
        rw [noOwn z held] at this
        cases this
      simp [Mv.entries, MoveSpec.entries, landed, notSel]
    have inE := enters .e both.1 bothV.1
    have inF := enters .f both.2 bothV.2
    rcases branch with ⟨vacant, _⟩ | ⟨_, front, _, _, _, _, _, ent, _⟩
    · have := vacant .e inE
      rw [both.1] at this
      cases this
    · have entries' : m.entries = [front] := ent
      rw [entries'] at inE inF
      have one := List.mem_singleton.mp inE
      have two := List.mem_singleton.mp inF
      exact absurd (one.trans two.symm) (by decide)
  · rw [same] at bothV
    have := noOwn .e both.1
    rw [bothV.1] at this
    cases this

theorem no_entry_against_both (u v : Rules.Position) (live : Rules.winner u = none)
    (mem : v ∈ Rules.successors u) (both : RMemory.bothCenters (RMemory.other u.val) = true) :
    safeEntry v = false := by
  apply Bool.eq_false_iff.mpr
  intro safe
  simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe
  rw [no_arrival_against_both u v live mem both] at safe
  cases safe.2.1

def immediateSets (o w : CellSet) : Bool :=
  RMemory.ejectionPairs.any fun p => RMemory.hasAll o p.1 && w.has p.2

/-- `A` cannot push a marble off the center `x`. -/
def noPushOf (A : CellSet) (x : Cell10) : Bool :=
  catalogue.all fun m => !(m.sel.all A.has) || decide (m.sel.length < 2) || m.entries != [x] ||
    (Rules.neighbor x m.dir).any A.has

/-- If the other side keeps a center and it cannot be pushed, there is no safe entry. -/
theorem no_safe_entry (u v : Rules.Position) (live : Rules.winner u = none) (mem : v ∈ Rules.successors u)
    {x : Cell10} (center : x = .e ∨ x = .f) (kept : (RMemory.other u.val).has x = true)
    (stuck : noPushOf (RMemory.own u.val) x = true) : safeEntry v = false := by
  apply Bool.eq_false_iff.mpr
  intro safe
  simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe
  obtain ⟨_, bothV, _⟩ := safe
  simp only [RMemory.bothCenters, Bool.and_eq_true] at bothV
  have arrives : (RMemory.other v.val).has x = true := by
    rcases center with rfl | rfl
    · exact bothV.1
    · exact bothV.2
  have disj := own_other_disjoint u live
  have noOwn : (RMemory.own u.val).has x = false :=
    Bool.eq_false_iff.mpr fun own => disj x ⟨own, kept⟩
  rcases move_or_pass u v live mem with legal | ⟨same, _⟩
  · obtain ⟨m, inCat, all, _, eq, branch⟩ := anatomy legal
    rw [eq] at arrives
    simp only [Rules.replace, CellSet.has_ofFunction, noOwn, Bool.false_and, Bool.false_or] at arrives
    have landed : x ∈ m.landed := by simpa using arrives
    have notSel : x ∉ m.sel := fun inSel => by
      have := all x inSel
      rw [noOwn] at this
      cases this
    have inE : x ∈ m.entries := by simp [Mv.entries, MoveSpec.entries, landed, notSel]
    rcases branch with ⟨vacant, _⟩ | ⟨_, front, pushed, last, _, _, _, ent, run, nonempty, short, free, _⟩
    · have := vacant x inE
      rw [kept] at this
      cases this
    · have entries' : m.entries = [front] := ent
      rw [entries'] at inE
      have same := List.mem_singleton.mp inE
      subst same
      have next := push_next_free run nonempty free disj
      have len : pushed.length ≠ 0 := by simpa using nonempty
      have row := List.all_eq_true.mp stuck m inCat
      have sels : m.sel.all (RMemory.own u.val).has = true := List.all_eq_true.mpr all
      have long : decide (m.sel.length < 2) = false := by
        apply decide_eq_false
        omega
      simp [sels, long, entries', next] at row
  · rw [same, noOwn] at arrives
    cases arrives

/-- A quiet reply of the defender: `x` stays, no ejection opens up. -/
def replyOk (A D : CellSet) (x : Cell10) (m : Mv) : Bool :=
  let after := Rules.replace D m.sel m.landed
  m.sel.all D.has && m.entries.all (fun z => !D.has z && !A.has z) && after.has x && !immediateSets A after

/-- Attackers `adf`, `deg` and copies, with the defender's center `x` and their own `y`. -/
def plainRows : List (CellSet × Cell10 × Cell10) :=
  [(set [a, d, f], e, f), (set [c, e, g], f, e), (set [d, f, h], e, f), (set [e, g, j], f, e),
   (set [d, e, g], f, e), (set [d, f, g], e, f)]

def plainDefenders (A : CellSet) (x : Cell10) : List CellSet :=
  XFoundation.triples.filter fun D => D.has x && disjointSets A D

/-- For each defender some reply keeps `x` and opens no ejection. The chapter argues this from the path. -/
theorem plain_rows_ok : (plainRows.all fun row =>
    let A := row.1
    let x := row.2.1
    let y := row.2.2
    A.has y && !A.has x && noPushOf A x &&
      ((x == e && y == f) || (x == f && y == e)) &&
      (plainDefenders A x).all fun D => catalogue.any (replyOk A D x)) = true := by
  decide +kernel

/-- Attacker `afg` in frame `fr`, with the defender's center and the pair the slow lemma requires. -/
def cornerA (fr : Frame4) : CellSet := (set [a, f, g]).transform fr
def cornerX (fr : Frame4) : Cell10 := frameCell fr e
def cornerY (fr : Frame4) : Cell10 := frameCell fr f
def notQDefenders (fr : Frame4) : List CellSet :=
  [(set [c, d, e]).transform fr, (set [c, e, h]).transform fr, (set [c, e, i]).transform fr,
   (set [b, c, e]).transform fr]
def starDefender (fr : Frame4) : CellSet := (set [c, e, j]).transform fr

/-- Reversing the defender's move: to hold `bc` afterwards it must have been one of four. -/
theorem corner_rows_reverse : (Frame4.all.all fun fr =>
    XFoundation.triples.all fun after =>
      !(after.has (frameCell fr b) && after.has (frameCell fr c) && noCenter after &&
          disjointSets (cornerA fr) after) ||
        catalogue.all fun m =>
          let D := origin m after
          !fits m after || !D.has (cornerX fr) || !disjointSets (cornerA fr) D ||
            (notQDefenders fr).contains D || D == starDefender fr) = true := by
  decide +kernel

/-- The defenders other than `cej` do not concede. -/
theorem corner_not_q : (Frame4.all.all fun fr => [Player.first, Player.second].all fun mover =>
    (notQDefenders fr).all fun D =>
      if h : Rules.liveBoard (before mover D (cornerA fr)) = true then
        !concession (StrongSolution.posOf _ h) else false) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then !concession (StrongSolution.posOf x h) else false) =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !concession10 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        concession_eq10 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem corner_star : (Frame4.all.all fun fr => [Player.first, Player.second].all fun mover =>
    (orbit qStar).contains (before mover (starDefender fr) (cornerA fr))) = true := by
  decide +kernel

/-- Q* itself is slow. -/
theorem star_is_slow : ((orbit qStar).all fun x =>
    if h : Rules.liveBoard x = true then !qLe 8 (StrongSolution.posOf x h) else false) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then !qLe 8 (StrongSolution.posOf x h) else false) =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !qLe10 8 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        qLe_eq10 8 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

/-- The slow shapes are the two kinds of rows. -/
theorem slow_rows_cover : (XFoundation.triples.all fun A =>
    !slowFirst A || plainRows.any (fun row => row.1 == A) || Frame4.all.any fun fr => cornerA fr == A) = true := by
  decide +kernel

theorem slowFirst_of_shape (x : Board) (shape : slowShape x = true) : slowFirst (RMemory.own x) = true := by
  simp only [slowShape, Bool.and_eq_true, own_transform] at shape
  simpa only [slowFirst, set] using shape.1

theorem slow_pair (x : Board) (shape : slowShape x = true) (fr : Frame4)
    (own : (RMemory.own x).transform fr = set [a, f, g]) :
    (RMemory.other x).has (frameCell fr b) = true ∧ (RMemory.other x).has (frameCell fr c) = true := by
  simp only [slowShape, Bool.and_eq_true, own_transform, other_transform] at shape
  have row := List.all_eq_true.mp shape.2 fr (by cases fr <;> decide)
  have asList : (RMemory.own x).transform fr = CellSet.ofList [a, f, g] := own
  simp only [asList, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at row
  simpa [CellSet.transform] using row

theorem disjoint_sets_of (u : Rules.Position) (live : Rules.winner u = none) :
    disjointSets (RMemory.other u.val) (RMemory.own u.val) = true := by
  apply List.all_eq_true.mpr
  intro z _
  have no := own_other_disjoint u live z
  cases h1 : (RMemory.other u.val).has z <;> cases h2 : (RMemory.own u.val).has z <;>
    first | rfl | exact absurd ⟨h2, h1⟩ no

theorem triple_of (o : CellSet) (three : Rules.count o = 3) : o ∈ XFoundation.triples :=
  XFoundation.triple_cover o three

/-- The defender's half of Q8. -/
theorem slow_concession_is_star (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = true) (slow : qLe 8 s = false) : s.val ∈ orbit qStar := by
  have oneD := own_one_of_kindS _ kind
  have oneA : RMemory.oneCenter (RMemory.other s.val) = true := by
    rcases hs : s.val with ⟨_, _, tn⟩
    rw [hs] at kind
    simp only [kindS, Bool.and_eq_true] at kind
    cases tn
    · exact kind.2
    · exact kind.1
  simp only [concession, Bool.and_eq_true, Bool.not_eq_true'] at conc
  obtain ⟨notC0, replies⟩ := conc
  have conc' : concession s = true := by
    simp only [concession, notC0, Bool.not_false, Bool.true_and]
    exact replies
  simp only [qLe, conc', Bool.true_and] at slow
  obtain ⟨t, inT, slowT⟩ := List.all_eq_false.mp slow
  have slowT' : baseLe 7 t = false := by simpa using slowT
  have reply := List.all_eq_true.mp replies t inT
  simp only [Bool.and_eq_true, beq_iff_eq] at reply
  obtain ⟨tLive, answer⟩ := reply
  have tNotC0 : c0 t.val = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [base_of_c0 t yes (by omega)] at slowT'
    cases slowT'
  have nine := base_nine t answer
  have attacker : RMemory.own t.val = RMemory.other s.val ∧
      ∃ m ∈ catalogue, RMemory.other t.val = Rules.replace (RMemory.own s.val) m.sel m.landed ∧
        MoveSpec.AllOwn (RMemory.own s.val) m.sel ∧ MoveSpec.Vacant (RMemory.own s.val) m.entries := by
    rcases move_or_pass s t live inT with legal | ⟨same, sameOwn⟩
    · obtain ⟨m, inCat, all, vac, eq, branch⟩ := anatomy legal
      rcases branch with ⟨_, sameOther⟩ | ⟨_, front, pushed, last, shifted, _, _, ent, run, nonempty, short, _, trans, rear⟩
      · exact ⟨sameOther, m, inCat, eq, all, vac⟩
      · exfalso
        have lands := push_lands run nonempty trans rear (counts s live).2 (counts t tLive).1
        have len : pushed.length ≠ 0 := by simpa using nonempty
        have entries' : m.entries = [front] := ent
        have row := List.all_eq_true.mp pushes_take_both m inCat
        have long : decide (2 ≤ m.sel.length) = true := by
          apply decide_eq_true
          omega
        simp only [long, entries', any_isSome lands, Bool.and_true, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at row
        have both : RMemory.bothCenters (RMemory.other t.val) = true := by
          have notSelE : ∀ z, z ∈ m.landed → (RMemory.other t.val).has z = true := fun z inL => by
            rw [eq]
            simp [Rules.replace, inL]
          simp only [RMemory.bothCenters, Bool.and_eq_true]
          exact ⟨notSelE .e (by simpa using row.1), notSelE .f (by simpa using row.2)⟩
        simp only [tNotC0, Bool.false_or] at answer
        obtain ⟨v, inV, safe⟩ := List.any_eq_true.mp answer
        rw [no_entry_against_both t v tLive inV both] at safe
        cases safe
    · exfalso
      have notOwn : RMemory.oneCenter (RMemory.own t.val) = true := by rw [sameOwn]; exact oneA
      have := (slow_c1 t tLive notOwn tNotC0 nine slowT').1
      rw [same] at this
      revert oneD this
      simp only [RMemory.oneCenter, noCenter]
      cases (RMemory.own s.val).has e <;> cases (RMemory.own s.val).has f <;> decide
  obtain ⟨ownT, m, inCat, otherT, all, vac⟩ := attacker
  have oneT : RMemory.oneCenter (RMemory.own t.val) = true := by rw [ownT]; exact oneA
  obtain ⟨nocT, shape⟩ := slow_c1 t tLive oneT tNotC0 nine slowT'
  have firstT := slowFirst_of_shape _ shape
  rw [ownT] at firstT
  have cover := List.all_eq_true.mp slow_rows_cover _ (triple_of _ (counts s live).2)
  simp only [firstT, Bool.not_true, Bool.false_or, Bool.or_eq_true] at cover
  have disjAD := disjoint_sets_of s live
  rcases cover with plain | corner
  · exfalso
    obtain ⟨row, inRows, rowEq⟩ := List.any_eq_true.mp plain
    have rowEq' : row.1 = RMemory.other s.val := by simpa using rowEq
    have ok := List.all_eq_true.mp plain_rows_ok row inRows
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨hasY, noX⟩, stuck⟩, centers⟩, defenders⟩ := ok
    rw [rowEq'] at hasY noX stuck defenders
    have noY : (RMemory.own s.val).has row.2.2 = false :=
      Bool.eq_false_iff.mpr fun own => own_other_disjoint s live _ ⟨own, hasY⟩
    have hasX : (RMemory.own s.val).has row.2.1 = true := by
      revert oneD noY
      rcases centers with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> simp only [RMemory.oneCenter] <;>
        cases (RMemory.own s.val).has e <;> cases (RMemory.own s.val).has f <;> decide
    have inDefenders : RMemory.own s.val ∈ plainDefenders (RMemory.other s.val) row.2.1 :=
      List.mem_filter.mpr ⟨triple_of _ (counts s live).1, by simp [hasX, disjAD]⟩
    obtain ⟨m', inCat', replyGood⟩ := List.any_eq_true.mp (List.all_eq_true.mp defenders _ inDefenders)
    simp only [replyOk, Bool.and_eq_true, Bool.not_eq_true'] at replyGood
    obtain ⟨⟨⟨sels, entries⟩, keeps⟩, noEject⟩ := replyGood
    have vacBoth (z : Cell10) (inE : z ∈ m'.entries) :
        (RMemory.own s.val).has z = false ∧ (RMemory.other s.val).has z = false := by
      have := List.all_eq_true.mp entries z inE
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this
    obtain ⟨u, inU, otherU, ownU⟩ := quiet_successor s live inCat'
      (fun z inSel => List.all_eq_true.mp sels z inSel) (fun z inE => (vacBoth z inE).1)
      (fun z inE => (vacBoth z inE).2)
    have replyU := List.all_eq_true.mp replies u inU
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at replyU
    obtain ⟨uLive, uAnswer⟩ := replyU
    have keptU : (RMemory.other u.val).has row.2.1 = true := by rw [otherU]; exact keeps
    have center : row.2.1 = .e ∨ row.2.1 = .f := by
      rcases centers with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact Or.inl hx
      · exact Or.inr hx
    rcases uAnswer with yes | entry
    · simp only [c0, Bool.or_eq_true] at yes
      rcases yes with imm | both
      · have same : RMemory.immediate u.val = immediateSets (RMemory.other s.val)
            (Rules.replace (RMemory.own s.val) m'.sel m'.landed) := by
          rw [← otherU, ← ownU]
          rfl
        rw [same, noEject] at imm
        cases imm
      · rw [ownU] at both
        revert oneA both
        simp only [RMemory.oneCenter, RMemory.bothCenters]
        cases (RMemory.other s.val).has e <;> cases (RMemory.other s.val).has f <;> decide
    · obtain ⟨v, inV, safe⟩ := List.any_eq_true.mp entry
      rw [no_safe_entry u v uLive inV center keptU (by rw [ownU]; exact stuck)] at safe
      cases safe
  · obtain ⟨fr, inFr, frEq⟩ := List.any_eq_true.mp corner
    have frEq' : cornerA fr = RMemory.other s.val := by simpa using frEq
    have shapeFr : (RMemory.own t.val).transform fr = set [a, f, g] := by
      rw [ownT, ← frEq', cornerA, CellSet.transform_involution]
    obtain ⟨hasB, hasC⟩ := slow_pair t.val shape fr shapeFr
    obtain ⟨sameD, fit⟩ := own_eq_origin all vac otherT
    have noY : (RMemory.own s.val).has (cornerY fr) = false := by
      apply Bool.eq_false_iff.mpr
      intro own
      apply own_other_disjoint s live (cornerY fr) ⟨own, ?_⟩
      rw [← frEq']
      cases fr <;> rfl
    have hasX : (RMemory.own s.val).has (cornerX fr) = true := by
      revert oneD noY
      cases fr <;> simp only [cornerX, cornerY, frameCell, RMemory.oneCenter] <;>
        cases (RMemory.own s.val).has e <;> cases (RMemory.own s.val).has f <;> decide
    have rows := List.all_eq_true.mp (List.all_eq_true.mp corner_rows_reverse fr inFr) _
      (triple_of _ (counts t tLive).2)
    have disjAfter : disjointSets (cornerA fr) (RMemory.other t.val) = true := by
      rw [frEq', ← ownT]
      apply List.all_eq_true.mpr
      intro z _
      have no := own_other_disjoint t tLive z
      cases h1 : (RMemory.own t.val).has z <;> cases h2 : (RMemory.other t.val).has z <;>
        first | rfl | exact absurd ⟨h1, h2⟩ no
    simp only [hasB, hasC, nocT, disjAfter, Bool.and_self, Bool.not_true, Bool.false_or] at rows
    have row := List.all_eq_true.mp rows m inCat
    rw [← sameD] at row
    simp only [fit, hasX, frEq', disjAD, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at row
    have boardS := board_eq_before s.val
    rw [← frEq'] at boardS
    rcases row with notQ | star
    · exfalso
      have check := List.all_eq_true.mp (List.all_eq_true.mp corner_not_q fr inFr) s.val.turn
        (by cases s.val.turn <;> simp)
      have one := List.all_eq_true.mp check _ (by simpa using notQ)
      rw [← boardS] at one
      have liveS := Rules.live_of_no_winner s live
      simp only [liveS, ↓reduceDIte, Bool.not_eq_true'] at one
      have sameS : StrongSolution.posOf s.val liveS = s := rfl
      rw [sameS] at one
      rw [conc'] at one
      cases one
    · have check := List.all_eq_true.mp (List.all_eq_true.mp corner_star fr inFr) s.val.turn
        (by cases s.val.turn <;> simp)
      rw [← star, ← boardS] at check
      simpa using check

/-- **Q8.** A concession in S is within 10, and above 8 exactly on the copies of Q*.
The chapter states one direction; both are proved here. -/
theorem q8 (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = true) :
    qLe 10 s = true ∧ (qLe 8 s = false ↔ s.val ∈ orbit qStar) := by
  refine ⟨?_, slow_concession_is_star s live kind conc, ?_⟩
  · have conc' := conc
    simp only [concession, Bool.and_eq_true] at conc'
    simp only [qLe, conc, Bool.true_and]
    apply List.all_eq_true.mpr
    intro t inT
    have reply := List.all_eq_true.mp conc'.2 t inT
    simp only [Bool.and_eq_true] at reply
    exact base_nine t reply.2
  · intro inOrbit
    have one := List.all_eq_true.mp star_is_slow _ inOrbit
    have liveS := Rules.live_of_no_winner s live
    simp only [liveS, ↓reduceDIte, Bool.not_eq_true'] at one
    exact one

/-! ## Lemma W9

An arrival on Q costs at most 8 unless it is a copy of Q*. Reversing Q* leaves two rows:
QP1 enters for 7, QP2 is X*. On A the attacker already holds both centers. The chapter takes
B from BX7; here an attacker without a center must move a pair or a triple onto both centers,
so a cost of 9 needs one of ten shapes, and those boards are computed (`q_b_rows`). -/

/-- Every concession is within 10. -/
theorem q_ten (s : Rules.Position) (conc : concession s = true) : qLe 10 s = true := by
  have conc' := conc
  simp only [concession, Bool.and_eq_true] at conc'
  simp only [qLe, conc, Bool.true_and]
  apply List.all_eq_true.mpr
  intro t inT
  have reply := List.all_eq_true.mp conc'.2 t inT
  simp only [Bool.and_eq_true] at reply
  exact base_nine t reply.2

theorem qLe_concession {n : Nat} {s : Rules.Position} (h : qLe n s = true) : concession s = true := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [qLe, Bool.and_eq_true] at h
    exact h.1

/-- A reply in S keeps the attacker's marbles, or is a push that takes both centers. -/
theorem s_reply_cases (s t : Rules.Position) (live : Rules.winner s = none) (tLive : Rules.winner t = none)
    (mem : t ∈ Rules.successors s) :
    RMemory.own t.val = RMemory.other s.val ∨ RMemory.bothCenters (RMemory.other t.val) = true := by
  rcases move_or_pass s t live mem with legal | ⟨_, same⟩
  · obtain ⟨m, inCat, _, _, eq, branch⟩ := anatomy legal
    rcases branch with ⟨_, sameOther⟩ | ⟨_, front, pushed, _, _, _, _, ent, run, nonempty, short, _, trans, rear⟩
    · exact Or.inl sameOther
    · refine Or.inr ?_
      have lands := push_lands run nonempty trans rear (counts s live).2 (counts t tLive).1
      have len : pushed.length ≠ 0 := by simpa using nonempty
      have entries' : m.entries = [front] := ent
      have row := List.all_eq_true.mp pushes_take_both m inCat
      have long : decide (2 ≤ m.sel.length) = true := by
        apply decide_eq_true
        omega
      simp only [long, entries', any_isSome lands, Bool.and_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at row
      have atLanded : ∀ z, z ∈ m.landed → (RMemory.other t.val).has z = true := fun z inL => by
        rw [eq]
        simp [Rules.replace, inL]
      simp only [RMemory.bothCenters, Bool.and_eq_true]
      exact ⟨atLanded .e (by simpa using row.1), atLanded .f (by simpa using row.2)⟩
  · exact Or.inl same

theorem kinds_of_one (x : Board) (one : RMemory.oneCenter (RMemory.own x) = true) :
    kindA x = true ∨ kindB x = true ∨ kindS x = true := by
  rcases x with ⟨bl, gr, tn⟩
  cases tn <;> simp only [RMemory.own, RMemory.other, kindA, kindB, kindS, noCenter, RMemory.bothCenters,
      RMemory.oneCenter] at one ⊢ <;>
    revert one <;> generalize bl.has e = p1 <;> generalize bl.has f = p2 <;>
    generalize gr.has e = p3 <;> generalize gr.has f = p4 <;> revert p1 p2 p3 p4 <;> decide

theorem kindA_of_other (x : Board) (both : RMemory.bothCenters (RMemory.other x) = true) : kindA x = true := by
  rcases x with ⟨_, _, tn⟩
  cases tn <;> simp_all [kindA, RMemory.other]

/-- On A the side not to move holds both centers, and every reply leaves it C0. -/
theorem q_a (s : Rules.Position) (live : Rules.winner s = none) (kind : kindA s.val = true)
    (conc : concession s = true) : qLe 8 s = true := by
  have conc' := conc
  simp only [concession, Bool.and_eq_true, Bool.not_eq_true'] at conc'
  obtain ⟨notC0, replies⟩ := conc'
  have both : RMemory.bothCenters (RMemory.other s.val) = true := by
    have notOwn : RMemory.bothCenters (RMemory.own s.val) = false := by
      simp only [c0, Bool.or_eq_false_iff] at notC0
      exact notC0.2
    rcases hs : s.val with ⟨_, _, tn⟩
    rw [hs] at kind notOwn
    cases tn <;> simp_all [kindA, RMemory.own, RMemory.other]
  simp only [qLe, conc, Bool.true_and]
  apply List.all_eq_true.mpr
  intro t inT
  have reply := List.all_eq_true.mp replies t inT
  simp only [Bool.and_eq_true, beq_iff_eq] at reply
  rcases s_reply_cases s t live reply.1 inT with same | taken
  · apply base_of_c0 t _ (by omega)
    simp only [c0, Bool.or_eq_true]
    exact Or.inr (by rw [same]; exact both)
  · rw [no_arrival_against_both s t live inT both] at taken
    cases taken

/-- The attackers without a center that can reach `def` or `efg`: a pair or a triple moves onto both centers. -/
def pairAttackers : List CellSet :=
  XFoundation.triples.filter fun A => noCenter A && catalogue.any fun m =>
    [set [d, e, f], set [e, f, g]].any fun r => fits m r && origin m r == A

theorem pair_attackers_ten : pairAttackers.length = 10 := by decide +kernel

def slowBBoards : List Board :=
  pairAttackers.flatMap fun A => XFoundation.triples.flatMap fun D =>
    if RMemory.oneCenter D && disjointSets A D then
      [before .first D A, before .second D A]
    else []

theorem q_b_rows : (slowBBoards.all fun x =>
    if h : Rules.liveBoard x = true then
      !concession (StrongSolution.posOf x h) || qLe 8 (StrongSolution.posOf x h)
    else true) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then
        !concession (StrongSolution.posOf x h) || qLe 8 (StrongSolution.posOf x h)
      else true) =
      (!XFoundation.Fast10.live10 x.black.encode x.gray.encode ||
        !concession10 (Rules.own x).encode (Rules.opponent x).encode ||
        qLe10 8 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.not_true, Bool.false_or,
        concession_eq10 (StrongSolution.posOf x h) h,
        qLe_eq10 8 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.not_false, Bool.true_or]
  simp only [heq]; decide +kernel

theorem q_b (s : Rules.Position) (live : Rules.winner s = none) (kind : kindB s.val = true)
    (conc : concession s = true) : qLe 8 s = true := by
  simp only [kindB, Bool.and_eq_true] at kind
  obtain ⟨oneD, noA⟩ := kind
  have liveS := Rules.live_of_no_winner s live
  have conc' := conc
  simp only [concession, Bool.and_eq_true, Bool.not_eq_true'] at conc'
  obtain ⟨_, replies⟩ := conc'
  cases slowQ : qLe 8 s with
  | true => rfl
  | false =>
    exfalso
    simp only [qLe, conc, Bool.true_and] at slowQ
    obtain ⟨t, inT, slowT⟩ := List.all_eq_false.mp slowQ
    have slowT' : baseLe 7 t = false := by simpa using slowT
    have reply := List.all_eq_true.mp replies t inT
    simp only [Bool.and_eq_true, beq_iff_eq] at reply
    obtain ⟨tLive, answer⟩ := reply
    have tNotC0 : c0 t.val = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      rw [base_of_c0 t yes (by omega)] at slowT'
      cases slowT'
    simp only [tNotC0, Bool.false_or] at answer
    obtain ⟨v, inV, safe⟩ := List.any_eq_true.mp answer
    have safe' := safe
    simp only [safeEntry, safeArrival, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at safe'
    obtain ⟨vLive, bothV, _⟩ := safe'
    have costV : ¬ kappa v.val + 1 ≤ 7 := by
      have := List.any_eq_false.mp (by simpa only [baseLe, tNotC0, Bool.false_eq_true, ↓reduceIte] using slowT') v inV
      simpa [safe] using this
    rw [kappa_of_safe v safe] at costV
    have arrival := slow_arrival _ bothV (by omega) (counts v vLive).2
    have ownT : RMemory.own t.val = RMemory.other s.val := by
      rcases s_reply_cases s t live tLive inT with same | taken
      · exact same
      · exfalso
        rw [no_entry_against_both t v tLive inV taken] at safe
        cases safe
    rcases move_or_pass t v tLive inV with legal | ⟨same, _⟩
    · obtain ⟨m, inCat, all, vac, eq, _⟩ := anatomy legal
      obtain ⟨sameA, fit⟩ := own_eq_origin all vac eq
      have inPair : RMemory.other s.val ∈ pairAttackers := by
        refine List.mem_filter.mpr ⟨triple_of _ (counts s live).2, ?_⟩
        simp only [noA, Bool.true_and]
        apply List.any_eq_true.mpr
        refine ⟨m, inCat, List.any_eq_true.mpr ⟨RMemory.other v.val, ?_, ?_⟩⟩
        · rcases arrival with h | h <;> simp [h, set]
        · rw [← sameA, ownT]
          simp [fit]
      have inBoards : s.val ∈ slowBBoards := by
        refine List.mem_flatMap.mpr ⟨_, inPair, List.mem_flatMap.mpr ⟨RMemory.own s.val,
          triple_of _ (counts s live).1, ?_⟩⟩
        have disj : disjointSets (RMemory.other s.val) (RMemory.own s.val) = true := disjoint_sets_of s live
        simp only [oneD, disj, Bool.and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        have := board_eq_before s.val
        rcases hturn : s.val.turn with _ | _
        · rw [hturn] at this
          exact Or.inl this
        · rw [hturn] at this
          exact Or.inr this
      have row := List.all_eq_true.mp q_b_rows _ inBoards
      simp only [liveS, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true'] at row
      have sameS : StrongSolution.posOf s.val liveS = s := rfl
      rw [sameS] at row
      rcases row with no | yes
      · rw [conc] at no
        cases no
      · have whole : qLe 8 s = true := yes
        simp only [qLe, conc, Bool.true_and] at whole
        rw [slowQ] at whole
        cases whole
    · rw [same, ownT] at bothV
      simp only [noCenter, RMemory.bothCenters, Bool.and_eq_true, Bool.not_eq_true'] at noA bothV
      rw [noA.1] at bothV
      cases bothV.1

/-- The orbit rows of QP1 and QP2, each with its image of Q*. -/
def qp1Row : List (Board × Board) := (orbit (board [b, f, g] [c, e, j] .first)).zip (orbit qStar)
def qp2Row : List (Board × Board) := (orbit (board [d, f, g] [c, e, j] .first)).zip (orbit qStar)

theorem qp_orbit_check : ((orbit qStar).all fun x => preCheck (qp1Row ++ qp2Row) x RMemory.oneCenter) = true := by
  simp only [preCheck_eq10]; decide +kernel

/-- QP1 enters `bef` for 7. -/
theorem qp1_fast : (qp1Row.all fun r =>
    if h : Rules.liveBoard r.1 = true then baseLe 7 (StrongSolution.posOf r.1 h) else false) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then baseLe 7 (StrongSolution.posOf x h) else false) =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        baseLe10 7 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        baseLe_eq10 7 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem qp2_copies : (qp2Row.all fun r => (orbit xStar).contains r.1) = true := by
  decide +kernel

theorem star_live : ((orbit qStar).all Rules.liveBoard) = true := by decide +kernel

/-- X* has no faster way in. -/
theorem xstar_slow : ((orbit xStar).all fun x =>
    if h : Rules.liveBoard x = true then !entryLe 9 (StrongSolution.posOf x h) else false) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then !entryLe 9 (StrongSolution.posOf x h) else false) =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        !entryLe10 9 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        entryLe_eq10 9 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem base_mono {s : Rules.Position} (notC0 : c0 s.val = false) (fast : baseLe 7 s = true) : baseLe 9 s = true := by
  simp only [baseLe, notC0, Bool.false_eq_true, ↓reduceIte] at fast ⊢
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp fast
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  apply List.any_eq_true.mpr
  refine ⟨t, inT, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hit.1, by omega⟩

/-- **W9.** Without C0 or C1, a Q entry in S costs at most 11, and more than 9 exactly on X*. -/
theorem w9 (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (noBase : baseLe 9 s = false) (n : Nat) (entry : entryLe n s = true) :
    entryLe 11 s = true ∧ (entryLe 9 s = false ↔ s.val ∈ orbit xStar) := by
  cases n with
  | zero => cases entry
  | succ n =>
    simp only [entryLe] at entry
    obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp entry
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    obtain ⟨tLive, qt⟩ := hit
    have conc := qLe_concession qt
    refine ⟨?_, ?_, ?_⟩
    · simp only [entryLe]
      apply List.any_eq_true.mpr
      exact ⟨t, inT, by simp [tLive, q_ten t conc]⟩
    · intro slow
      simp only [entryLe] at slow
      have slowT := List.any_eq_false.mp slow t inT
      have slowT' : qLe 8 t = false := by simpa [tLive] using slowT
      have oneA : RMemory.oneCenter (RMemory.other s.val) = true := by
        rcases hs : s.val with ⟨_, _, tn⟩
        rw [hs] at kind
        simp only [kindS, Bool.and_eq_true] at kind
        cases tn
        · exact kind.2
        · exact kind.1
      have notAB (k : kindA t.val = true ∨ kindB t.val = true) : False := by
        have fast : qLe 8 t = true := by
          rcases k with ka | kb
          · exact q_a t tLive ka conc
          · exact q_b t tLive kb conc
        rw [fast] at slowT'
        cases slowT'
      have kindT : kindS t.val = true := by
        rcases s_reply_cases s t live tLive inT with same | both
        · rcases kinds_of_one t.val (by rw [same]; exact oneA) with a | b | good
          · exact False.elim (notAB (Or.inl a))
          · exact False.elim (notAB (Or.inr b))
          · exact good
        · exact False.elim (notAB (Or.inl (kindA_of_other _ both)))
      have star := (q8 t tLive kindT conc).2.mp slowT'
      have check := List.all_eq_true.mp qp_orbit_check _ star
      have row := pre_of_check check s t live inT rfl (own_one_of_kindS _ kind) tLive
      rcases List.mem_append.mp row with one | two
      · exfalso
        have fast := List.all_eq_true.mp qp1_fast _ one
        have liveS := Rules.live_of_no_winner s live
        simp only [liveS, ↓reduceDIte] at fast
        have fast' : baseLe 7 s = true := fast
        have nine : baseLe 9 s = true := by
          by_cases yes : c0 s.val = true
          · exact base_of_c0 s yes (by omega)
          · exact base_mono (by simpa using yes) fast'
        rw [noBase] at nine
        cases nine
      · have copy := List.all_eq_true.mp qp2_copies _ two
        simpa using copy
    · intro inOrbit
      have one := List.all_eq_true.mp xstar_slow _ inOrbit
      have liveS := Rules.live_of_no_winner s live
      simp only [liveS, ↓reduceDIte, Bool.not_eq_true'] at one
      exact one

/-! ## The costs are win budgets

These use the center theorem (`own_won`, `wait_won`) and no table. -/

theorem base_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : baseLe n s = true) :
    Won s.val.turn s n := by
  unfold baseLe at h
  by_cases c : c0 s.val = true
  · simp only [c, ↓reduceIte, decide_eq_true_eq] at h
    exact won_up (own_won s live c) h
  · have c0f : c0 s.val = false := by simpa using c
    simp only [c0f, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, mem, entry, le⟩ := h
    rw [kappa_of_safe t entry] at le
    simp only [safeEntry, Bool.and_eq_true, beq_iff_eq] at entry
    have legal : Rules.game.Move s t := ⟨live, mem⟩
    have win := wait_won t entry.1 entry.2
    rw [turn_of_move legal] at win
    exact won_up (move_winWithin rfl legal win) le

theorem q_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : qLe n s = true) :
    Won s.val.turn.other s n := by
  cases n with
  | zero => simp [qLe] at h
  | succ n =>
    simp only [qLe, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨conc, every⟩ := h
    refine all_moves_winWithin live (fun same => Player.other_ne _ same.symm) fun t legal => ?_
    have tlive : Rules.winner t = none := by
      unfold concession at conc
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at conc
      exact (conc.2 t legal.2).1
    have win := base_won n t tlive (every t legal.2)
    rwa [StructuralWin.move_turn s t legal] at win

theorem entry_won (n : Nat) (s : Rules.Position) (live : Rules.winner s = none) (h : entryLe n s = true) :
    Won s.val.turn s n := by
  cases n with
  | zero => simp [entryLe] at h
  | succ n =>
    simp only [entryLe, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨t, mem, tlive, tq⟩ := h
    have legal : Rules.game.Move s t := ⟨live, mem⟩
    have win := q_won n t tlive tq
    rw [turn_of_move legal] at win
    exact move_winWithin rfl legal win

/-- The chapter's Q8 as a budget: a concession in S outside Q* loses within 8. -/
theorem q8_won (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = true) (x : s.val ∉ orbit qStar) : Won s.val.turn.other s 8 := by
  cases fast : qLe 8 s with
  | true => exact q_won 8 s live fast
  | false => exact absurd ((q8 s live kind conc).2.mp fast) x

/-- The chapter's W9 as a budget: a Q entry in S outside X* wins within 9. -/
theorem w9_won (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (n : Nat) (entry : entryLe n s = true) (x : s.val ∉ orbit xStar) : Won s.val.turn s 9 := by
  cases base : baseLe 9 s with
  | true => exact base_won 9 s live base
  | false =>
    cases fast : entryLe 9 s with
    | true => exact entry_won 9 s live fast
    | false => exact absurd ((w9 s live kind base n entry).2.mp fast) x

theorem q_le_ten (s : Rules.Position) (_live : Rules.winner s = none) (conc : concession s = true) :
    qLe 10 s = true := q_ten s conc

theorem entry_le_eleven (s : Rules.Position) (_live : Rules.winner s = none) (n : Nat) (entry : entryLe n s = true) :
    entryLe 11 s = true := by
  cases n with
  | zero => cases entry
  | succ n =>
    simp only [entryLe] at entry ⊢
    obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp entry
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    apply List.any_eq_true.mpr
    exact ⟨t, inT, by simp [hit.1, q_ten t (qLe_concession hit.2)]⟩

/-! ## The chapter's rows of entries and concessions

Each row is computed from the rules on its own boards. -/

theorem pos_of_board (s : Rules.Position) {x : Board} (same : s.val = x) (h : Rules.liveBoard x = true) :
    s = StrongSolution.posOf x h := Subtype.ext same

/-- QP1 enters `bef` for 7. -/
theorem qp1_within (s : Rules.Position) (live : Rules.winner s = none) (same : s.val = board [b,f,g] [c,e,j] .first) :
    Won s.val.turn s 7 := by
  have h : Rules.liveBoard (board [b,f,g] [c,e,j] .first) = true := by decide +kernel
  have fast : (if h : Rules.liveBoard (board [b,f,g] [c,e,j] .first) = true then
      baseLe 7 (StrongSolution.posOf _ h) else false) = true := by
    simp only [h, ↓reduceDIte, baseLe_eq10 7 (StrongSolution.posOf _ h) h]
    dsimp only [StrongSolution.posOf]
    decide +kernel
  simp only [h, ↓reduceDIte] at fast
  rw [← pos_of_board s same h] at fast
  exact base_won 7 s live fast

/-- From each start, a move reaches the row's target, which concedes within `limit`. -/
def entryRowsFree (limit : Nat) (rows : List (Board × Board)) : Bool :=
  rows.all fun r => if h : Rules.liveBoard r.1 = true then
    (Rules.successors (StrongSolution.posOf r.1 h)).any fun t => t.val == r.2 && qLe limit t
  else false

private def entryRowsFree10 (limit : Nat) (rows : List (Board × Board)) : Bool :=
  rows.all fun r =>
    XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
    (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).any fun p =>
      p.2.2 && (XFoundation.Fast10.decodeNext r.1.turn p == r.2) && qLe10 limit p.2.1 p.1

private theorem entryRowsFree_eq10 (limit : Nat) (rows : List (Board × Board))
    (hr2 : rows.all (fun r => Rules.liveBoard r.2) = true) :
    entryRowsFree limit rows = entryRowsFree10 limit rows := by
  unfold entryRowsFree entryRowsFree10
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have hrow : ∀ r ∈ rows,
      (if h : Rules.liveBoard r.1 = true then
        (Rules.successors (StrongSolution.posOf r.1 h)).any fun t => t.val == r.2 && qLe limit t
      else false) =
      (XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).any fun p =>
          p.2.2 && (XFoundation.Fast10.decodeNext r.1.turn p == r.2) && qLe10 limit p.2.1 p.1) := by
    intro r hr
    have h2 : Rules.liveBoard r.2 = true := List.all_eq_true.mp hr2 r hr
    by_cases h : Rules.liveBoard r.1 = true
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      apply XFoundation.Fast10.any_successors_eq (StrongSolution.posOf r.1 h) h
      intro t p hp heq1
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local r.1 h) r.1.turn hp
      dsimp only [StrongSolution.posOf] at heq1
      rw [heq1] at hb
      cases hp22 : p.2.2 with
      | false =>
        have hnl : Rules.liveBoard t.val = false := by rw [hb.2.1, hp22]
        have hne : (t.val == r.2) = false := by
          apply beq_false_of_ne; intro he; rw [he, h2] at hnl; cases hnl
        simp [hne]
      | true =>
        have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        simp only [Bool.true_and, heq1, qLe_eq10 limit t htl, hto, htw]
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  exact ⟨fun hf r hr => (hrow r hr) ▸ hf r hr, fun hg r hr => (hrow r hr).symm ▸ hg r hr⟩

theorem entry_row {limit : Nat} {rows : List (Board × Board)} (ok : entryRowsFree limit rows = true)
    (s : Rules.Position) (live : Rules.winner s = none) {y : Board} (r : (s.val, y) ∈ rows) :
    ∃ t ∈ Rules.successors s, t.val = y ∧ qLe limit t = true := by
  have one := List.all_eq_true.mp ok _ r
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at one
  exact one

/-- The four shallow B entries reach concessions within 6. -/
theorem shallow_ok : entryRowsFree 6 shallowRows = true := by
  rw [entryRowsFree_eq10 6 shallowRows (by decide +kernel)]; decide +kernel
/-- The three E bypasses reach concessions. The chapter uses the bound 10. -/
theorem bypass_ok : entryRowsFree 10 bypassRows = true := by
  rw [entryRowsFree_eq10 10 bypassRows (by decide +kernel)]; decide +kernel

/-- The six concessions of the appendix, by their move counts and the definition of Q. -/
theorem six_ok : (sixQ.all fun r => if h : Rules.liveBoard r.1 = true then
    (Rules.successors (StrongSolution.posOf r.1 h)).length == r.2 && concession (StrongSolution.posOf r.1 h)
  else false) = true := by
  have heq : ∀ (r : Board × Nat),
      (if h : Rules.liveBoard r.1 = true then
        (Rules.successors (StrongSolution.posOf r.1 h)).length == r.2 && concession (StrongSolution.posOf r.1 h)
      else false) =
      (XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).length == r.2 &&
        concession10 (Rules.own r.1).encode (Rules.opponent r.1).encode) := by
    intro r
    by_cases h : Rules.liveBoard r.1 = true
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        successors_length_eq10 (StrongSolution.posOf r.1 h) h,
        concession_eq10 (StrongSolution.posOf r.1 h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem six_concessions (s : Rules.Position) (live : Rules.winner s = none) {n : Nat} (r : (s.val, n) ∈ sixQ) :
    (Rules.successors s).length = n ∧ concession s = true := by
  have one := List.all_eq_true.mp six_ok _ r
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at one
  exact one

theorem six_live : ((sixQ.map Prod.fst).all Rules.liveBoard) = true := by decide +kernel

/-- The chapter's evidence for the seven N rows: an ejection, or a move into one of the six. -/
theorem np_evidence : (npBoards.all fun x => if h : Rules.liveBoard x = true then
    RMemory.immediate x || (Rules.successors (StrongSolution.posOf x h)).any fun t =>
      (sixQ.map Prod.fst).contains t.val && concession t
  else false) = true := by
  have heq : ∀ (x : Board),
      (if h : Rules.liveBoard x = true then
        RMemory.immediate x || (Rules.successors (StrongSolution.posOf x h)).any fun t =>
          (sixQ.map Prod.fst).contains t.val && concession t
      else false) =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode ||
         (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).any fun p =>
           p.2.2 && (sixQ.map Prod.fst).contains (XFoundation.Fast10.decodeNext x.turn p) &&
             concession10 p.2.1 p.1)) := by
    intro x
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      have himm : RMemory.immediate x =
          XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode := by
        rw [XFoundation.Fast10.immediate_eq]; rcases x with ⟨_, _, tu⟩; cases tu <;> rfl
      simp only [h, ↓reduceDIte, h10, Bool.true_and, himm]
      congr 1
      apply XFoundation.Fast10.any_successors_eq (StrongSolution.posOf x h) h
      intro t p hp heq1
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local x h) x.turn hp
      dsimp only [StrongSolution.posOf] at heq1
      rw [heq1] at hb
      cases hp22 : p.2.2 with
      | false =>
        have hnl : Rules.liveBoard t.val = false := by rw [hb.2.1, hp22]
        have hnc : (sixQ.map Prod.fst).contains t.val = false := by
          apply Bool.eq_false_iff.mpr; intro hc
          have hl2 := List.all_eq_true.mp six_live t.val (List.contains_iff_mem.mp hc)
          rw [hl2] at hnl; cases hnl
        rw [hnc]; simp
      | true =>
        have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        simp only [Bool.true_and, heq1, concession_eq10 t htl, hto, htw]
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

/-- So each of the seven wins for the side to move. -/
theorem np_won (s : Rules.Position) (live : Rules.winner s = none) (r : s.val ∈ npBoards) :
    Won s.val.turn s 11 := by
  have one := List.all_eq_true.mp np_evidence _ r
  have board := Rules.live_of_no_winner s live
  simp only [board, ↓reduceDIte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at one
  rcases one with imm | ⟨t, mem, inSix, conc⟩
  · have c : c0 s.val = true := by simp [c0, imm]
    exact base_won 11 s live (base_of_c0 s c (by omega))
  · have inSix' := List.contains_iff_mem.mp inSix
    have tlive := Rules.live_board_no_winner t.val (List.all_eq_true.mp six_live _ inSix')
    apply entry_won 11 s live
    simp only [entryLe]
    apply List.any_eq_true.mpr
    exact ⟨t, mem, by simpa [Rules.winner] using ⟨tlive, q_ten t conc⟩⟩

/-! ## The deep losses H_L and the deep win H_W

The chapter sends each non-conceding move of H_L into one of four small concessions,
`SQ0`-`SQ3` of `proofs/STRUCTURAL_WL_AND_DN.md`. Its six rows are stated here. The budget
is then checked on every copy, since no symmetry theorem is used. -/

/-- A check at a live board. -/
def onLive (p : Rules.Position → Bool) (x : Board) : Bool :=
  if h : Rules.liveBoard x = true then p (StrongSolution.posOf x h) else false

theorem onLive_at {p : Rules.Position → Bool} (s : Rules.Position) (live : Rules.winner s = none)
    (ok : onLive p s.val = true) : p s = true := by
  have board := Rules.live_of_no_winner s live
  simp only [onLive, board, ↓reduceDIte] at ok
  exact ok

/-- `t` leaves its side to move with C0 or a safe entry. -/
def conceded (t : Rules.Position) : Bool := c0 t.val || (Rules.successors t).any safeEntry

private theorem conceded_eq10 (s : Rules.Position) (hl : Rules.liveBoard s.val = true) :
    conceded s = conceded10 (Rules.own s.val).encode (Rules.opponent s.val).encode :=
  conceded_raw_eq10 s hl

/-- The four small concessions, their numbers of moves and their budgets. -/
def sqRows : List (Board × Nat × Nat) :=
  [(board [a,f,h] [c,g,j] .second, 2, 6), (board [a,b,e] [c,f,g] .second, 6, 8),
   (board [d,e,i] [f,g,h] .second, 6, 8), (board [d,e,j] [a,f,i] .second, 6, 8)]

theorem sq_ok : (sqRows.all fun r => onLive (fun x =>
    (Rules.successors x).length == r.2.1 && qLe r.2.2 x) r.1) = true := by
  have heq : ∀ (r : Board × Nat × Nat),
      onLive (fun x => (Rules.successors x).length == r.2.1 && qLe r.2.2 x) r.1 =
      (XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).length == r.2.1 &&
        qLe10 r.2.2 (Rules.own r.1).encode (Rules.opponent r.1).encode) := by
    intro r; unfold onLive
    by_cases h : Rules.liveBoard r.1 = true
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        successors_length_eq10 (StrongSolution.posOf r.1 h) h,
        qLe_eq10 r.2.2 (StrongSolution.posOf r.1 h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

/-- The chapter's rows SD1-SD6: start, the move left, the reply, the concession's index. -/
def deepRows : List (Board × Board × Board × Nat) :=
  [(board [a,e,h] [c,f,j] .first, board [a,d,e] [c,f,j] .second, board [a,d,e] [b,c,f] .first, 1),
   (board [a,e,h] [c,f,j] .first, board [a,d,h] [c,f,j] .second, board [a,d,h] [c,e,j] .first, 0),
   (board [a,e,h] [c,f,j] .first, board [d,e,h] [c,f,j] .second, board [d,e,h] [f,i,j] .first, 1),
   (board [a,c,e] [f,g,j] .first, board [c,d,e] [f,g,j] .second, board [c,d,e] [b,f,g] .first, 2),
   (board [a,f,h] [d,e,g] .first, board [a,f,i] [d,e,g] .second, board [a,f,i] [d,e,j] .first, 3),
   (board [a,f,h] [d,e,g] .first, board [b,f,h] [d,e,g] .second, board [b,f,h] [c,d,e] .first, 3)]

private theorem deepRows_mid_live : deepRows.all (fun r => Rules.liveBoard r.2.1) = true := by
  decide +kernel

/-- Each row is two real moves ending on a copy of its concession. -/
theorem deep_rows_real : (deepRows.all fun r =>
    onLive (fun x => (Rules.successors x).any fun t => t.val == r.2.1 &&
      (Rules.successors t).any fun u => u.val == r.2.2.1 &&
        (sqRows.map Prod.fst)[r.2.2.2]?.any fun q => (orbit q).contains u.val) r.1) = true := by
  have hrow : ∀ r ∈ deepRows,
      onLive (fun x => (Rules.successors x).any fun t => t.val == r.2.1 &&
        (Rules.successors t).any fun u => u.val == r.2.2.1 &&
          (sqRows.map Prod.fst)[r.2.2.2]?.any fun q => (orbit q).contains u.val) r.1 =
      (XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).any fun p =>
          p.2.2 && (XFoundation.Fast10.decodeNext r.1.turn p == r.2.1) &&
          (XFoundation.Fast10.succs10 p.2.1 p.1).any fun q =>
            (XFoundation.Fast10.decodeNext r.1.turn.other q == r.2.2.1) &&
            (sqRows.map Prod.fst)[r.2.2.2]?.any fun qs =>
              (orbit qs).contains (XFoundation.Fast10.decodeNext r.1.turn.other q)) := by
    intro r hr
    have hmid : Rules.liveBoard r.2.1 = true := List.all_eq_true.mp deepRows_mid_live r hr
    unfold onLive
    by_cases h : Rules.liveBoard r.1 = true
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      apply XFoundation.Fast10.any_successors_eq (StrongSolution.posOf r.1 h) h
      intro t p hp heq1
      have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _)
        (live10_own_opp_local r.1 h) r.1.turn hp
      dsimp only [StrongSolution.posOf] at heq1
      rw [heq1] at hb
      cases hp22 : p.2.2 with
      | false =>
        have hnl : Rules.liveBoard t.val = false := by rw [hb.2.1, hp22]
        have hne : (t.val == r.2.1) = false := by
          apply beq_false_of_ne; intro he; rw [he, hmid] at hnl; cases hnl
        simp [hne]
      | true =>
        have htl : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hto, htw⟩ := own_opp_of_dnb hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        simp only [Bool.true_and, heq1]
        congr 1
        have h2 := XFoundation.Fast10.any_successors_val_eq t htl
          (fun uv => uv == r.2.2.1 && (sqRows.map Prod.fst)[r.2.2.2]?.any fun qs => (orbit qs).contains uv)
          (fun q => XFoundation.Fast10.decodeNext t.val.turn q == r.2.2.1 &&
            (sqRows.map Prod.fst)[r.2.2.2]?.any fun qs => (orbit qs).contains (XFoundation.Fast10.decodeNext t.val.turn q))
          (fun _ _ => rfl)
        rw [hto, htw, hb.2.2.2.1] at h2
        exact h2
    · have h10 : XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfast : (deepRows.all fun r =>
      XFoundation.Fast10.live10 r.1.black.encode r.1.gray.encode &&
      (XFoundation.Fast10.succs10 (Rules.own r.1).encode (Rules.opponent r.1).encode).any fun p =>
        p.2.2 && (XFoundation.Fast10.decodeNext r.1.turn p == r.2.1) &&
        (XFoundation.Fast10.succs10 p.2.1 p.1).any fun q =>
          (XFoundation.Fast10.decodeNext r.1.turn.other q == r.2.2.1) &&
          (sqRows.map Prod.fst)[r.2.2.2]?.any fun qs =>
            (orbit qs).contains (XFoundation.Fast10.decodeNext r.1.turn.other q)) = true := by
    decide +kernel
  refine List.all_eq_true.mpr fun r hr => ?_
  rw [hrow r hr]
  exact List.all_eq_true.mp hfast r hr

/-- A move of H_L concedes exactly when it is not one of the six. -/
theorem deep_rest : (deepLosses.all fun x => onLive (fun y => (Rules.successors y).all fun t =>
    Rules.winner t == none &&
      (conceded t != deepRows.any fun r => r.1 == x && r.2.1 == t.val)) x) = true := by
  have heq : ∀ (x : Board),
      onLive (fun y => (Rules.successors y).all fun t =>
        Rules.winner t == none &&
          (conceded t != deepRows.any fun r => r.1 == x && r.2.1 == t.val)) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).all fun p =>
          p.2.2 && (conceded10 p.2.1 p.1 != deepRows.any fun r =>
            r.1 == x && r.2.1 == XFoundation.Fast10.decodeNext x.turn p)) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x h) h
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
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, conceded_eq10 t htl, hto, htw, heq1]
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

/-- The budget of H_L on every copy: the move concedes, or a reply concedes within 8. -/
theorem deep_copies : ((orbits deepLosses).all fun x => onLive (fun y => (Rules.successors y).all fun t =>
    Rules.winner t == none && (conceded t || entryLe 9 t)) x) = true := by
  have heq : ∀ (x : Board),
      onLive (fun y => (Rules.successors y).all fun t =>
        Rules.winner t == none && (conceded t || entryLe 9 t)) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).all fun p =>
          p.2.2 && (conceded10 p.2.1 p.1 || entryLe10 9 p.2.1 p.1)) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x h) h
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
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and,
          conceded_eq10 t htl, entryLe_eq10 9 t htl, hto, htw]
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem deep_loss_within (s : Rules.Position) (live : Rules.winner s = none) (mem : s.val ∈ orbits deepLosses) :
    Won s.val.turn.other s 10 := by
  have every := onLive_at s live (List.all_eq_true.mp deep_copies _ mem)
  refine all_moves_winWithin live (fun same => Player.other_ne _ same.symm) fun t legal => ?_
  have row := List.all_eq_true.mp every t legal.2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at row
  obtain ⟨tlive, answer⟩ := row
  have win : Won t.val.turn t 9 := by
    rcases answer with yes | entry
    · exact base_won 9 t tlive (base_nine t yes)
    · exact entry_won 9 t tlive entry
  rwa [StructuralWin.move_turn s t legal] at win

/-- H_W has a move into H_L. -/
theorem deep_win_moves : ((orbit deepWinS).all fun x => onLive (fun y =>
    (Rules.successors y).any fun t => (orbits deepLosses).contains t.val) x) = true := by
  have heq : ∀ (x : Board),
      onLive (fun y => (Rules.successors y).any fun t => (orbits deepLosses).contains t.val) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).any fun p =>
          (orbits deepLosses).contains (XFoundation.Fast10.decodeNext x.turn p)) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      exact XFoundation.Fast10.any_successors_val_eq (StrongSolution.posOf x h) h
        (fun tv => (orbits deepLosses).contains tv)
        (fun p => (orbits deepLosses).contains (XFoundation.Fast10.decodeNext x.turn p))
        (fun _ _ => rfl)
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem deep_live : ((orbits deepLosses).all Rules.liveBoard) = true := by decide +kernel

theorem deep_win_within (s : Rules.Position) (live : Rules.winner s = none) (mem : s.val ∈ orbit deepWinS) :
    Won s.val.turn s 11 := by
  have some := onLive_at s live (List.all_eq_true.mp deep_win_moves _ mem)
  obtain ⟨t, inT, hit⟩ := List.any_eq_true.mp some
  have inLoss := List.contains_iff_mem.mp hit
  have tlive := Rules.live_board_no_winner t.val (List.all_eq_true.mp deep_live _ inLoss)
  have legal : Rules.game.Move s t := ⟨live, inT⟩
  have win := deep_loss_within t tlive inLoss
  rw [turn_of_move legal] at win
  exact move_winWithin rfl legal win

/-! ## X* and the two long N losses -/

theorem x_star_entries : ((orbit xStar).all (onLive (entryLe 11))) = true := by
  have heq : ∀ (x : Board),
      onLive (entryLe 11) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 11 (Rules.own x).encode (Rules.opponent x).encode) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and,
        entryLe_eq10 11 (StrongSolution.posOf x h) h]; rfl
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  have hfun : onLive (entryLe 11) = fun x =>
      XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        entryLe10 11 (Rules.own x).encode (Rules.opponent x).encode := funext heq
  rw [hfun]; decide +kernel

theorem x_star_within (s : Rules.Position) (live : Rules.winner s = none) (mem : s.val ∈ orbit xStar) :
    Won s.val.turn s 11 :=
  entry_won 11 s live (onLive_at s live (List.all_eq_true.mp x_star_entries _ mem))

/-- Every move of T1, T2 goes to X* or to a win within 9. -/
theorem long_copies : ((orbits longLosses).all fun x => onLive (fun y => (Rules.successors y).all fun t =>
    Rules.winner t == none && ((orbit xStar).contains t.val || conceded t || baseLe 9 t || entryLe 9 t)) x) = true := by
  have heq : ∀ (x : Board),
      onLive (fun y => (Rules.successors y).all fun t =>
        Rules.winner t == none && ((orbit xStar).contains t.val || conceded t || baseLe 9 t || entryLe 9 t)) x =
      (XFoundation.Fast10.live10 x.black.encode x.gray.encode &&
        (XFoundation.Fast10.succs10 (Rules.own x).encode (Rules.opponent x).encode).all fun p =>
          p.2.2 && ((orbit xStar).contains (XFoundation.Fast10.decodeNext x.turn p) ||
            conceded10 p.2.1 p.1 || baseLe10 9 p.2.1 p.1 || entryLe10 9 p.2.1 p.1)) := by
    intro x; unfold onLive
    by_cases h : Rules.liveBoard x = true
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = true := by
        rw [← XFoundation.Fast10.liveBoard_eq]; exact h
      simp only [h, ↓reduceDIte, h10, Bool.true_and]
      apply XFoundation.Fast10.all_successors_eq (StrongSolution.posOf x h) h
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
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, heq1,
          conceded_eq10 t htl, baseLe_eq10 9 t htl, entryLe_eq10 9 t htl, hto, htw]
    · have h10 : XFoundation.Fast10.live10 x.black.encode x.gray.encode = false := by
        rw [← XFoundation.Fast10.liveBoard_eq]; simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceDIte, h10, Bool.false_and]
  simp only [heq]; decide +kernel

theorem long_loss_within (s : Rules.Position) (live : Rules.winner s = none) (mem : s.val ∈ orbits longLosses) :
    Won s.val.turn.other s 12 := by
  have every := onLive_at s live (List.all_eq_true.mp long_copies _ mem)
  refine all_moves_winWithin live (fun same => Player.other_ne _ same.symm) fun t legal => ?_
  have row := List.all_eq_true.mp every t legal.2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at row
  obtain ⟨tlive, answer⟩ := row
  have win : Won t.val.turn t 11 := by
    rcases answer with ((star | yes) | base) | entry
    · exact x_star_within t tlive (List.contains_iff_mem.mp star)
    · exact won_up (base_won 9 t tlive (base_nine t yes)) (by omega)
    · exact won_up (base_won 9 t tlive base) (by omega)
    · exact won_up (entry_won 9 t tlive entry) (by omega)
  rwa [StructuralWin.move_turn s t legal] at win

end Abalone.StructuralArgument
