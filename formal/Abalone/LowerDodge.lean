import Abalone.DistanceLowerLines
open AbstractGame Abalone Abalone.Cell10

/-! Gray's replies against Black's edge lines, without a reply table (2026-11-12).

On a live board with Gray to move, Gray has a reply that ejects a Black marble or leaves Black
no edge line of `CenterLowerLines` exactly when Gray holds the two back cells of an edge line
ending on Black, or one Gray marble steps to an empty neighbour, or two Gray marbles in a line
move one cell along it (the formation then loses the back cell and gains the empty cell ahead),
so that no such line remains (`dodge_iff`, computed on all 4,200 such boards in ten parts). On
top of the line pattern this gives Black, to move, no win within four plies (`safeB 1`); from
the next round on Gray's replies are searched by the kernel (`safeB`, `safeG`). So V3 and V5 hold
without the tables of appendix C (`bef_no_four`, `efg_no_six`), and the three roots of the DL
rows without trusting those rows and without the strong solution: the losing side's first move
(the move of rows H01-H03, checked legal by the kernel) reaches H05 or H04, where Black cannot win within ten plies (`h01_no_eleven`–`h03_no_eleven`). -/

namespace Abalone.LowerDodge
open Abalone.CenterLowerLines (lineThreat edgeLines part parts)
open Abalone.DistanceLowerMap (NoWin blackEnded befPos efgPos)

/-- Ordered pairs of adjacent cells. -/
def steps : List (Cell10 × Cell10) :=
  [(a,b),(a,d),(a,e), (b,a),(b,c),(b,e),(b,f), (c,b),(c,f),(c,g), (d,a),(d,e),(d,h),
   (e,a),(e,b),(e,d),(e,f),(e,h),(e,i), (f,b),(f,c),(f,e),(f,g),(f,i),(f,j), (g,c),(g,f),(g,j),
   (h,d),(h,e),(h,i), (i,e),(i,f),(i,h),(i,j), (j,f),(j,g),(j,i)]

/-- Three consecutive cells in one direction. -/
def jumps : List (Cell10 × Cell10 × Cell10) := edgeLines ++ [(d,e,f), (g,f,e)]

def geomSteps : List (Cell10 × Cell10) :=
  Cell10.all.flatMap fun x => Rules.directions.filterMap fun dir =>
    (Rules.neighbor x dir).map fun y => (x, y)

def geomJumps : List (Cell10 × Cell10 × Cell10) :=
  Cell10.all.flatMap fun x => Rules.directions.filterMap fun dir =>
    match Rules.neighbor x dir with
    | none => none
    | some y => (Rules.neighbor y dir).map fun z => (x, y, z)

theorem steps_geom : ((steps.all fun l => geomSteps.contains l) &&
    (geomSteps.all fun l => steps.contains l) && steps.length == geomSteps.length) = true := by
  decide +kernel

theorem jumps_geom : ((jumps.all fun l => geomJumps.contains l) &&
    (geomJumps.all fun l => jumps.contains l) && jumps.length == geomJumps.length) = true := by
  decide +kernel

/-- The formation after the marble on `z` goes to `w`. -/
def moved (gr : CellSet) (z w : Cell10) : CellSet :=
  CellSet.ofFunction fun cell => (gr.has cell && cell != z) || cell == w

/-- Gray's formations after one marble steps to an empty neighbour, or after two marbles in a
line move one cell along it (the back marble then stands two cells on). -/
def retreats (bl gr : CellSet) : List CellSet :=
  (steps.filterMap fun (z, w) =>
    if gr.has z && !gr.has w && !bl.has w then some (moved gr z w) else none) ++
  (jumps.filterMap fun (z, y, w) =>
    if gr.has z && gr.has y && !gr.has w && !bl.has w then some (moved gr z w) else none)

/-- The static rule: Gray ejects at once, or one such move leaves Black no line. -/
def dodge (bl gr : CellSet) : Bool :=
  lineThreat gr bl || (retreats bl gr).any fun g => !lineThreat bl g

/-- Gray has a reply that ejects or leaves Black no line. -/
def holds (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => blackEnded u || !lineThreat u.val.black u.val.gray

def scanRow (gr : CellSet) : Bool := XFoundation.triples.all fun bl =>
  if hv : Rules.validBoard ⟨bl, gr, .second⟩ = true then
    !Rules.liveBoard ⟨bl, gr, .second⟩ || holds ⟨⟨bl, gr, .second⟩, hv⟩ == dodge bl gr
  else true

set_option maxRecDepth 100000 in
theorem part0 : (part 0).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part1 : (part 1).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part2 : (part 2).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part3 : (part 3).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part4 : (part 4).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part5 : (part 5).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part6 : (part 6).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part7 : (part 7).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part8 : (part 8).all scanRow = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem part9 : (part 9).all scanRow = true := by decide +kernel

theorem all_rows : XFoundation.triples.all scanRow = true := by
  rw [parts]
  simp only [List.all_append, part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, Bool.and_self]

/-- Gray to move on a live board: a reply that ejects or leaves no line exists exactly when the
static rule says so. -/
theorem dodge_iff (t : Rules.Position) (turn : t.val.turn = .second) (live : Rules.winner t = none) :
    holds t = dodge t.val.black t.val.gray := by
  have board := Rules.live_of_no_winner t live
  have three := board
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at three
  have row := List.all_eq_true.mp all_rows _ (XFoundation.triple_cover _ three.2)
  unfold scanRow at row
  have cell := List.all_eq_true.mp row _ (XFoundation.triple_cover _ three.1.2)
  rcases t with ⟨⟨bl, gr, tn⟩, hv⟩
  simp only at turn board cell ⊢
  subst turn
  simp only [hv, ↓reduceDIte, board, Bool.not_true, Bool.false_or, beq_iff_eq] at cell
  exact cell

/-! ## What the rule gives -/

/-- Gray's move either leaves the board live or ejects a Black marble. -/
theorem gray_reply {t u : Rules.Position} (turn : t.val.turn = .second) (legal : Rules.game.Move t u) :
    Rules.winner u = none ∨ blackEnded u = true := by
  by_cases h : Rules.winner u = none
  · exact Or.inl h
  · have mover := Rules.ejection_winner_is_mover legal h
    rw [Rules.game_turn, turn] at mover
    refine Or.inr ?_
    unfold blackEnded
    rw [mover]
    decide

/-- A Black move from a live board without a line leaves a live board with Gray to move. -/
theorem black_move {u t : Rules.Position} (turn : u.val.turn = .first) (live : Rules.winner u = none)
    (clear : lineThreat u.val.black u.val.gray = false) (mem : t ∈ Rules.successors u) :
    Rules.winner t = none ∧ t.val.turn = .second := by
  have legal : Rules.game.Move u t := ⟨live, mem⟩
  have tturn : t.val.turn = .second := by
    rw [StructuralWin.move_turn u t legal, turn]; rfl
  refine ⟨?_, tturn⟩
  have ne := CenterLowerLines.noExit_iff u turn live
  rw [clear] at ne
  simp only [CenterLowerMap.noExit, Bool.not_false, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at ne
  by_cases h : Rules.winner t = none
  · exact h
  · have mover := Rules.ejection_winner_is_mover legal h
    rw [Rules.game_turn, turn] at mover
    exact absurd mover (ne.2 t mem)

/-- With such a reply, Black cannot force a win within three plies. -/
theorem holds_no_three {t : Rules.Position} (turn : t.val.turn = .second) (live : Rules.winner t = none)
    (h : holds t = true) : NoWin .first t 3 := by
  simp only [holds, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨u, mem, good⟩ := h
  have legal : Rules.game.Move t u := ⟨live, mem⟩
  have uturn : u.val.turn = .first := by
    rw [StructuralWin.move_turn t u legal, turn]; rfl
  refine NoWin.loser live (by rw [turn]; exact Player.other_ne .first) mem ?_
  rcases good with ended | clear
  · exact DistanceLowerMap.not_won_of_ended ended 2
  · rcases gray_reply turn legal with ulive | ended
    · exact DistanceLowerLines.no_two u uturn ulive clear
    · exact DistanceLowerMap.not_won_of_ended ended 2

/-- Black, to move, cannot force a win within `2n + 2` plies. The floor is the line pattern, the
round above it the static rule; only from the third round on are Gray's replies searched. -/
def safeB : Nat → Rules.Position → Bool
  | 0, u => !lineThreat u.val.black u.val.gray
  | 1, u => !lineThreat u.val.black u.val.gray &&
      (Rules.successors u).all fun t => dodge t.val.black t.val.gray
  | n + 2, u => !lineThreat u.val.black u.val.gray &&
      (Rules.successors u).all fun t => (Rules.successors t).any fun v => blackEnded v || safeB (n + 1) v

theorem safeB_sound : ∀ (n : Nat) (u : Rules.Position), u.val.turn = .first → Rules.winner u = none →
    safeB n u = true → NoWin .first u (2 * n + 2)
  | 0, u, turn, live, ok => by
    simp only [safeB, Bool.not_eq_true'] at ok
    exact DistanceLowerLines.no_two u turn live ok
  | 1, u, turn, live, ok => by
    simp only [safeB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
    show NoWin .first u (3 + 1)
    refine NoWin.winner live turn fun t mem => ?_
    obtain ⟨tlive, tturn⟩ := black_move turn live ok.1 mem
    exact holds_no_three tturn tlive (by rw [dodge_iff t tturn tlive]; exact ok.2 t mem)
  | n + 2, u, turn, live, ok => by
    simp only [safeB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true] at ok
    have two : 2 * (n + 2) + 2 = (2 * (n + 1) + 2 + 1) + 1 := by omega
    rw [two]
    refine NoWin.winner live turn fun t mem => ?_
    obtain ⟨tlive, tturn⟩ := black_move turn live ok.1 mem
    obtain ⟨v, vmem, good⟩ := ok.2 t mem
    have legal : Rules.game.Move t v := ⟨tlive, vmem⟩
    have vturn : v.val.turn = .first := by
      rw [StructuralWin.move_turn t v legal, tturn]; rfl
    refine NoWin.loser tlive (by rw [tturn]; exact Player.other_ne .first) vmem ?_
    rcases good with ended | safe
    · exact DistanceLowerMap.not_won_of_ended ended _
    · rcases gray_reply tturn legal with vlive | ended
      · exact safeB_sound (n + 1) v vturn vlive safe
      · exact DistanceLowerMap.not_won_of_ended ended _

/-! ## V3 and V5 without the tables of appendix C -/

set_option maxRecDepth 100000 in
theorem bef_safe : safeB 1 befPos = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem efg_safe : safeB 2 efgPos = true := by decide +kernel

/-- V3: Black cannot force a win from `bef/aci;B` within 4 plies. -/
theorem bef_no_four : NoWin .first befPos 4 := safeB_sound 1 befPos rfl (by decide) bef_safe

/-- V5: Black cannot force a win from `efg/abj;B` within 6 plies. -/
theorem efg_no_six : NoWin .first efgPos 6 := safeB_sound 2 efgPos rfl (by decide) efg_safe

/-- The conclusions of appendix C, without its tables. -/
theorem bef_no_three : ¬ ∃ σ : Strategy Rules.game .first,
    WinWithin σ (StructuralNamed.pos [b,e,f] [a,c,i] .first (by decide)) 3 := bef_no_four.down (by decide)

theorem efg_no_five : ¬ ∃ σ : Strategy Rules.game .first,
    WinWithin σ (StructuralNamed.pos [e,f,g] [a,b,j] .first (by decide)) 5 := efg_no_six.down (by decide)

/-! ## Fork lists -/

/-- The Black formations against which Gray, to move with `gr`, has no such reply. -/
def forks (gr : CellSet) : List CellSet :=
  XFoundation.triples.filter fun bl => Rules.disjoint ⟨bl, gr, .second⟩ && !dodge bl gr

theorem not_fork_holds (t : Rules.Position) (turn : t.val.turn = .second) (live : Rules.winner t = none)
    (h : t.val.black ∉ forks t.val.gray) : holds t = true := by
  rw [dodge_iff t turn live]
  have board := Rules.live_of_no_winner t live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  rcases t with ⟨⟨bl, gr, tn⟩, hv⟩
  simp only at turn board h ⊢
  subst turn
  cases hd : dodge bl gr with
  | true => rfl
  | false =>
    refine absurd ?_ h
    simp only [forks, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨XFoundation.triple_cover _ board.1.2, board.1.1, hd⟩

end Abalone.LowerDodge

namespace Abalone.LowerDodge
open Abalone.CenterLowerLines (lineThreat)
open Abalone.DistanceLowerMap (NoWin blackEnded)

/-- Gray, to move, has a reply after which `safeB n` holds (or Black is already out). -/
def safeG (n : Nat) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun v => blackEnded v || safeB n v

theorem safeG_sound (n : Nat) (t : Rules.Position) (turn : t.val.turn = .second)
    (live : Rules.winner t = none) (ok : safeG n t = true) : NoWin .first t (2 * n + 3) := by
  simp only [safeG, List.any_eq_true, Bool.or_eq_true] at ok
  obtain ⟨v, vmem, good⟩ := ok
  have legal : Rules.game.Move t v := ⟨live, vmem⟩
  have vturn : v.val.turn = .first := by
    rw [StructuralWin.move_turn t v legal, turn]; rfl
  refine NoWin.loser live (by rw [turn]; exact Player.other_ne .first) vmem ?_
  rcases good with ended | safe
  · exact DistanceLowerMap.not_won_of_ended ended _
  · rcases gray_reply turn legal with vlive | ended
    · exact safeB_sound n v vturn vlive safe
    · exact DistanceLowerMap.not_won_of_ended ended _

/-- `safeB (n + 2)` is the line check and `safeG (n + 1)` after every Black move. -/
theorem safeB_step (n : Nat) (u : Rules.Position) (clear : lineThreat u.val.black u.val.gray = false)
    (all : (Rules.successors u).all (safeG (n + 1)) = true) : safeB (n + 2) u = true := by
  simp only [safeB, clear, Bool.not_false, Bool.true_and]
  exact all

/-- A list check split into one-element pieces. -/
def piece (u : Rules.Position) (n k : Nat) : Bool :=
  ((Rules.successors u)[k]?).all (safeG n)

theorem all_of_pieces (u : Rules.Position) (n : Nat)
    (h : ∀ k, k < (Rules.successors u).length → piece u n k = true) :
    (Rules.successors u).all (safeG n) = true := by
  rw [List.all_eq_true]
  intro t mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  have p := h k hk
  unfold piece at p
  rw [List.getElem?_eq_getElem hk] at p
  simpa using p

/-! ## The two boards the losing side reaches first (H05 and H04 of the DL rows) -/

def h05 := StructuralNamed.pos [d,e,g] [a,f,h] .first (by decide)
def h04 := StructuralNamed.pos [a,b,d] [f,h,j] .first (by decide)

theorem h05_len : (Rules.successors h05).length = 4 := by decide +kernel
theorem h04_len : (Rules.successors h04).length = 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem h05_0 : piece h05 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h05_1 : piece h05 3 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h05_2 : piece h05 3 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h05_3 : piece h05 3 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_0 : piece h04 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_1 : piece h04 3 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_2 : piece h04 3 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_3 : piece h04 3 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h04_4 : piece h04 3 4 = true := by decide +kernel

theorem h05_safe : safeB 4 h05 = true := by
  refine safeB_step 2 h05 (by decide +kernel) (all_of_pieces h05 3 fun k hk => ?_)
  rw [h05_len] at hk
  match k, hk with
  | 0, _ => exact h05_0
  | 1, _ => exact h05_1
  | 2, _ => exact h05_2
  | 3, _ => exact h05_3

theorem h04_safe : safeB 4 h04 = true := by
  refine safeB_step 2 h04 (by decide +kernel) (all_of_pieces h04 3 fun k hk => ?_)
  rw [h04_len] at hk
  match k, hk with
  | 0, _ => exact h04_0
  | 1, _ => exact h04_1
  | 2, _ => exact h04_2
  | 3, _ => exact h04_3
  | 4, _ => exact h04_4

/-- Black, to move at H05 or H04, cannot force a win within 10 plies. -/
theorem h05_no_ten : NoWin .first h05 10 := safeB_sound 4 h05 rfl (by decide) h05_safe
theorem h04_no_ten : NoWin .first h04 10 := safeB_sound 4 h04 rfl (by decide) h04_safe

/-! ## The three roots: the losing side's one move reaches H05 or H04 -/

/-- If the losing side, Gray to move from `t`, reaches `v` with no Black win within `n`, Black has
none within `n + 1` from `t` either; the colours of `t` are then swapped back. -/
theorem root_of (t v : Rules.Position) (n : Nat) (turn : t.val.turn = .second) (live : Rules.winner t = none)
    (mem : v ∈ Rules.successors t) (h : NoWin .first v n) : NoWin .second (ColorSwap.swap t) (n + 1) := by
  have base : NoWin .first t (n + 1) :=
    NoWin.loser live (by rw [turn]; exact Player.other_ne .first) mem h
  exact base.swap

theorem h01_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,b,h] [d,e,g] .first (by decide)) 11 :=
  root_of (StructuralNamed.pos [d,e,g] [a,b,h] .second (by decide)) h05 10 rfl (by decide)
    (by decide +kernel) h05_no_ten

theorem h02_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [a,c,h] [d,e,g] .first (by decide)) 11 :=
  root_of (StructuralNamed.pos [d,e,g] [a,c,h] .second (by decide)) h05 10 rfl (by decide)
    (by decide +kernel) h05_no_ten

theorem h03_no_eleven : ¬ ∃ σ : Strategy Rules.game .second,
    WinWithin σ (StructuralNamed.pos [c,h,j] [a,b,d] .first (by decide)) 11 :=
  root_of (StructuralNamed.pos [a,b,d] [c,h,j] .second (by decide)) h04 10 rfl (by decide)
    (by decide +kernel) h04_no_ten

end Abalone.LowerDodge

