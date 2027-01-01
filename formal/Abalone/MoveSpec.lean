import Abalone.RGeometry

/-!
Declarative one-step marble-move specification for the declared 2×2×3 game.
This module imports only board geometry and the abstract Player type. It does
not call any executable neighbor search, segment enumeration, scan, occupancy
update, validity filter, move generator, or stored solution.

A formation is represented in one of the three positive axes; this chooses
an ordering of a straight group, not a restriction on its movement direction.
-/

namespace Abalone.MoveSpec
open AbstractGame

abbrev Vector := Int × Int

def Unit (dir : Vector) : Prop :=
  dir = (1,0) ∨ dir = (0,1) ∨ dir = (-1,1) ∨
  dir = (-1,0) ∨ dir = (0,-1) ∨ dir = (1,-1)

def Axis (axis : Vector) : Prop := axis = (1,0) ∨ axis = (0,1) ∨ axis = (-1,1)

def Step (dir : Vector) (source target : Cell10) : Prop :=
  target.coord = (source.coord.1 + dir.1, source.coord.2 + dir.2)

def Outside (dir : Vector) (source : Cell10) : Prop := ∀ target, ¬ Step dir source target

def Advance (dir : Vector) (source : Cell10) : Option Cell10 → Prop
  | none => Outside dir source
  | some target => Step dir source target

inductive Formation : List Cell10 → Option Vector → Prop
  | single (cell : Cell10) : Formation [cell] none
  | pair (source target : Cell10) (axis : Vector)
      (positive : Axis axis) (adjacent : Step axis source target) :
      Formation [source,target] (some axis)
  | triple (source middle target : Cell10) (axis : Vector)
      (positive : Axis axis) (first : Step axis source middle) (second : Step axis middle target) :
      Formation [source,middle,target] (some axis)

/-- Every selected marble has an on-board destination, in the same direction. -/
inductive Translate (dir : Vector) : List Cell10 → List Cell10 → Prop
  | nil : Translate dir [] []
  | cons (source target : Cell10) (adjacent : Step dir source target)
      {rest landed : List Cell10} (tail : Translate dir rest landed) :
      Translate dir (source :: rest) (target :: landed)

/-- The maximal consecutive opposing run, including its first empty/off-board
endpoint. Unlike the executable scan this relation has no fuel parameter. -/
inductive Run (other : CellSet) (dir : Vector) :
    Option Cell10 → List Cell10 → Option Cell10 → Prop
  | outside : Run other dir none [] none
  | empty (cell : Cell10) (vacant : other.has cell = false) :
      Run other dir (some cell) [] (some cell)
  | stone (cell : Cell10) (occupied : other.has cell = true)
      (next : Option Cell10) (advance : Advance dir cell next)
      {rest : List Cell10} {last : Option Cell10} (tail : Run other dir next rest last) :
      Run other dir (some cell) (cell :: rest) last

/-- Simultaneous translation of opposing stones: an off-board stone has no
destination, whereas each on-board one retains its ordered destination. -/
inductive Transport (dir : Vector) : List Cell10 → List Cell10 → Prop
  | nil : Transport dir [] []
  | inside (source target : Cell10) (adjacent : Step dir source target)
      {rest landed : List Cell10} (tail : Transport dir rest landed) :
      Transport dir (source :: rest) (target :: landed)
  | outside (source : Cell10) (off : Outside dir source)
      {rest landed : List Cell10} (tail : Transport dir rest landed) :
      Transport dir (source :: rest) landed

def moving (s : Board) : CellSet := match s.turn with | .first => s.black | .second => s.gray
def opposing (s : Board) : CellSet := match s.turn with | .first => s.gray | .second => s.black

def Live (s : Board) : Prop :=
  (∀ cell, ¬ (s.black.has cell = true ∧ s.gray.has cell = true)) ∧
  (Cell10.all.filter s.black.has).length = 3 ∧ (Cell10.all.filter s.gray.has).length = 3

/-- Ordered finite set difference, used only to name newly occupied cells. -/
def entries (selected landed : List Cell10) : List Cell10 :=
  landed.filter fun cell => decide (cell ∉ selected)

def AllOwn (own : CellSet) (selected : List Cell10) : Prop :=
  ∀ cell ∈ selected, own.has cell = true

def Vacant (set : CellSet) (cells : List Cell10) : Prop :=
  ∀ cell ∈ cells, set.has cell = false

/-- Extensional simultaneous removal/insertion; no update algorithm is used. -/
def Rearrange (old : CellSet) (removed added : List Cell10) (result : CellSet) : Prop :=
  ∀ cell, result.has cell = true ↔ (old.has cell = true ∧ cell ∉ removed) ∨ cell ∈ added

def Inline (axis dir : Vector) : Prop := dir = axis ∨ dir = (-axis.1,-axis.2)

def EndpointFree (own : CellSet) (last : Option Cell10) : Prop :=
  ∀ cell, last = some cell → own.has cell = false

def Push (own other : CellSet) (selected : List Cell10) (axis : Option Vector)
    (dir : Vector) (landed : List Cell10) (otherResult : CellSet) : Prop :=
  ∃ line front pushed last shifted,
    axis = some line ∧ Inline line dir ∧ entries selected landed = [front] ∧
    Run other dir (some front) pushed last ∧ pushed ≠ [] ∧
    pushed.length < selected.length ∧ EndpointFree own last ∧
    Transport dir pushed shifted ∧ Rearrange other pushed shifted otherResult

/-- Relational slide or strictly superior inline push, after choosing a group.
All destinations of own stones must be on board; only opposing stones can
leave the board. A gap or a blocked endpoint is not a push. -/
def Action (own other : CellSet) (selected : List Cell10) (axis : Option Vector)
    (dir : Vector) (ownResult otherResult : CellSet) : Prop :=
  ∃ landed, AllOwn own selected ∧ Translate dir selected landed ∧
    Vacant own (entries selected landed) ∧ Rearrange own selected landed ownResult ∧
    ((Vacant other (entries selected landed) ∧ otherResult = other) ∨
      Push own other selected axis dir landed otherResult)

def Result (player : Player) (ownResult otherResult black gray : CellSet) : Prop :=
  match player with
  | .first => black = ownResult ∧ gray = otherResult
  | .second => black = otherResult ∧ gray = ownResult

/-- A marble move. Compulsory pass is specified separately; it is not a raw
marble move. Requiring Live forbids play after the first ejection. -/
def LegalMove (source target : Board) : Prop :=
  Live source ∧ target.turn = source.turn.other ∧
    ∃ selected axis dir ownResult otherResult,
      Formation selected axis ∧ Unit dir ∧
      Action (moving source) (opposing source) selected axis dir ownResult otherResult ∧
      Result source.turn ownResult otherResult target.black target.gray

/-- The declared compulsory-pass completion, permitted exactly when no
marble move exists. It is not an optional pass, or an immobility loss. -/
def Pass (source target : Board) : Prop :=
  Live source ∧ (¬ ∃ next, LegalMove source next) ∧
    target.black = source.black ∧ target.gray = source.gray ∧ target.turn = source.turn.other

def Turn (source target : Board) : Prop := LegalMove source target ∨ Pass source target

end Abalone.MoveSpec
