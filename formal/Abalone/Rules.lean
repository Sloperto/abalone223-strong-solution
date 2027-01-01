import Abalone.RGeometry

/-!
The declared ten-cell first-ejection game, with compulsory pass. Positions
contain exactly 3/3 live marbles or 3/2 immediately after an ejection, with the
turn handed to the ejected side. Invalid boards are excluded by the subtype.
Move generation uses straight contiguous groups of one to three own marbles,
all six unit directions, and strictly superior inline pushes only.
-/

namespace Abalone.Rules
open AbstractGame

def count (s : CellSet) : Nat := (Cell10.all.filter s.has).length
def disjoint (s : Board) : Bool := Cell10.all.all fun cell => !(s.black.has cell && s.gray.has cell)
def liveBoard (s : Board) : Bool := disjoint s && count s.black == 3 && count s.gray == 3
def validBoard (s : Board) : Bool := liveBoard s ||
  (disjoint s && ((count s.black == 3 && count s.gray == 2 && s.turn == .second) ||
                 (count s.black == 2 && count s.gray == 3 && s.turn == .first)))

abbrev Position := {s : Board // validBoard s = true}

def boardWinner (s : Board) : Option Player :=
  if count s.black < 3 then some .second
  else if count s.gray < 3 then some .first else none

def winner (s : Position) : Option Player := boardWinner s.val
def flipBoard (s : Board) : Board := ⟨s.black,s.gray,s.turn.other⟩

theorem live_board_no_winner (s : Board) (live : liveBoard s = true) : boardWinner s = none := by
  simp only [liveBoard,Bool.and_eq_true,beq_iff_eq] at live
  simp [boardWinner,live.1.2,live.2]

theorem live_of_no_winner (s : Position) (h : winner s = none) : liveBoard s.val = true := by
  rcases s with ⟨s,valid⟩
  change boardWinner s = none at h
  simp only [validBoard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
  rcases valid with live | ⟨_, ⟨⟨hb,hg⟩,_⟩ | ⟨⟨hb,hg⟩,_⟩⟩
  · exact live
  · simp [boardWinner,hb,hg] at h
  · simp [boardWinner,hb] at h

def passPosition (s : Position) (h : winner s = none) : Position :=
  ⟨flipBoard s.val, by
    have live := live_of_no_winner s h
    have same : liveBoard (flipBoard s.val) = liveBoard s.val := rfl
    simp only [validBoard,same,live,Bool.true_or]⟩

def directions : List (Int × Int) := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def axes : List (Int × Int) := [(1,0),(0,1),(-1,1)]

def neighbor (cell : Cell10) (dir : Int × Int) : Option Cell10 :=
  Cell10.all.find? fun target => target.coord == (cell.coord.1+dir.1,cell.coord.2+dir.2)

structure Segment where
  cells : List Cell10
  axis : Option (Int × Int)

def segments : List Segment :=
  (Cell10.all.map fun cell => ⟨[cell],none⟩) ++
  (Cell10.all.flatMap fun start => axes.flatMap fun axis =>
    match neighbor start axis with
    | none => []
    | some cell => [⟨[start,cell],some axis⟩] ++
      match neighbor cell axis with
      | none => []
      | some t => [⟨[start,cell,t],some axis⟩])

def own (s : Board) : CellSet := if s.turn == .first then s.black else s.gray
def opponent (s : Board) : CellSet := if s.turn == .first then s.gray else s.black
def replace (old : CellSet) (removed added : List Cell10) : CellSet :=
  CellSet.ofFunction fun cell => (old.has cell && !removed.contains cell) || added.contains cell

/-- Scan the consecutive opponent run; ten steps exceed every actual line.
The zero-fuel case refuses an action rather than silently truncating a push. -/
def scan (other : CellSet) (dir : Int × Int) : Nat → Option Cell10 →
    Option (List Cell10 × Option Cell10)
  | 0, _ => none
  | _+1, none => some ([],none)
  | fuel+1, some cell =>
      if other.has cell then
        (scan other dir fuel (neighbor cell dir)).map fun (xs,last) => (cell::xs,last)
      else some ([],some cell)

/-- Resulting occupancies, before the common turn flip is attached. -/
def applySegment (s : Board) (group : Segment) (dir : Int × Int) :
    Option (CellSet × CellSet) := do
  let p := own s
  let w := opponent s
  if !group.cells.all p.has then none else do
  let dest ← group.cells.mapM (fun cell => neighbor cell dir)
  let entering := dest.filter fun cell => !group.cells.contains cell
  if entering.any p.has then none else do
  let own' := replace p group.cells dest
  let record (other' : CellSet) :=
    if s.turn == .first then (own',other') else (other',own')
  if !entering.any w.has then some (record w) else do
  let axis ← group.axis
  if !(dir == axis || dir == (-axis.1,-axis.2)) then none else do
  -- Exactly one front entry is required for an inline push.
  match entering with
  | [front] =>
    let (pushed,last) ← scan w dir 10 (some front)
    if pushed.isEmpty || pushed.length >= group.cells.length then none else do
    if last.any p.has then none else
      let shifted := pushed.filterMap fun cell => neighbor cell dir
      some (record (replace w pushed shifted))
  | _ => none

def rawTargets (s : Board) : List Board :=
  if !liveBoard s then [] else
  (segments.flatMap fun group => directions.filterMap fun dir => applySegment s group dir).map
    fun (black,gray) => ⟨black,gray,s.turn.other⟩

/-- The target subtype makes well-formedness explicit. The executable audit
also checks that this guard discards no raw move on all 8,400 live states. -/
def physicalTargets (s : Position) : List Position :=
  (rawTargets s.val).filterMap fun t =>
    if h : validBoard t = true then some ⟨t,h⟩ else none

def successors (s : Position) : List Position :=
  if h : winner s = none then
    match physicalTargets s with
    | [] => [passPosition s h]
    | t::ts => t::ts
  else []

def game : Game Position where
  turn s := s.val.turn
  winner := winner
  Move s t := winner s = none ∧ t ∈ successors s
  move_live h := h.1
  live_move s live := by
    cases h : physicalTargets s with
    | nil => exact ⟨passPosition s live,live,by simp [successors,live,h]⟩
    | cons t ts => exact ⟨t,live,by simp [successors,live,h]⟩

instance decidableMove (s t : Position) : Decidable (game.Move s t) :=
  inferInstanceAs (Decidable (winner s = none ∧ t ∈ successors s))

theorem raw_turn {s t : Board} (legal : t ∈ rawTargets s) : t.turn = s.turn.other := by
  unfold rawTargets at legal
  split at legal
  · simp at legal
  · obtain ⟨pair,_,eq⟩ := List.mem_map.mp legal
    rw [←eq]

theorem physical_turn {s t : Position} (legal : t ∈ physicalTargets s) :
    t.val.turn = s.val.turn.other := by
  unfold physicalTargets at legal
  obtain ⟨target,member,result⟩ := List.mem_filterMap.mp legal
  split at result
  · have eq := congrArg Subtype.val (Option.some.inj result)
    rw [←eq]
    exact raw_turn member
  · contradiction

theorem move_turn {s t : Position} (legal : game.Move s t) :
    game.turn t = (game.turn s).other := by
  obtain ⟨live,member⟩ := legal
  unfold successors at member
  simp only [dite_eq_left live] at member
  cases h : physicalTargets s with
  | nil =>
    rw [h] at member
    simp only [List.mem_singleton] at member
    subst t
    rfl
  | cons first rest =>
    have hp : t ∈ physicalTargets s := by simpa only [h] using member
    exact physical_turn hp

theorem terminal_winner_other_turn (s : Position) (terminal : winner s ≠ none) :
    winner s = some s.val.turn.other := by
  have valid := s.property
  simp only [validBoard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
  rcases valid with live | ⟨_, ⟨⟨hb,hg⟩,ht⟩ | ⟨⟨hb,hg⟩,ht⟩⟩
  · exact False.elim (terminal (live_board_no_winner s.val live))
  · simp_all [winner,boardWinner,Player.other]
  · simp_all [winner,boardWinner,Player.other]

theorem ejection_winner_is_mover {s t : Position} (legal : game.Move s t)
    (terminal : winner t ≠ none) : winner t = some (game.turn s) := by
  have won := terminal_winner_other_turn t terminal
  have turns := move_turn legal
  change t.val.turn = s.val.turn.other at turns
  change winner t = some s.val.turn
  simpa only [turns,Player.other_other] using won

theorem game_turn (s : Position) : game.turn s = s.val.turn := rfl
theorem game_winner (s : Position) : game.winner s = winner s := rfl

theorem terminal_has_no_move {s t : Position} (h : winner s ≠ none) : ¬ game.Move s t :=
  fun legal => h legal.1

theorem forced_pass {s : Position} (live : winner s = none) (blocked : physicalTargets s = []) :
    successors s = [passPosition s live] := by simp [successors,live,blocked]

theorem no_added_pass {s : Position} (live : winner s = none) (moves : physicalTargets s ≠ []) :
    successors s = physicalTargets s := by
  cases h : physicalTargets s with
  | nil => exact False.elim (moves h)
  | cons t ts => simp [successors,live,h]

theorem winner_first (s : Position) (black : count s.val.black = 3) (gray : count s.val.gray = 2) :
    winner s = some .first := by simp [winner,boardWinner,black,gray]

theorem winner_second (s : Position) (black : count s.val.black = 2) (_gray : count s.val.gray = 3) :
    winner s = some .second := by simp [winner,boardWinner,black]

end Abalone.Rules
