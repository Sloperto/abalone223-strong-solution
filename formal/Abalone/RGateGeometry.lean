import Abalone.RGame
import Abalone.RControllerCover
import Abalone.XBaseGeometry

/-! All actual positive gates of the existing controller. Source membership
uses the actual gate/ref and is independent of original R-source membership.
The finite candidate list is only a proof device; its cover is a separate
obligation. No outcome labels, stored strategy or external evaluator is used.
-/
namespace Abalone.RGate
open AbstractGame Cell10

abbrev State := Rules.Position × RMemory.Memory

inductive Shape where
  | ace | abe | abf | aeh | bei | afi | aej
  deriving DecidableEq, Repr

def Shape.all : List Shape := [.ace,.abe,.abf,.aeh,.bei,.afi,.aej]

def Shape.cells : Shape → CellSet
  | .ace => CellSet.ofList [a,c,e]
  | .abe => CellSet.ofList [a,b,e]
  | .abf => CellSet.ofList [a,b,f]
  | .aeh => CellSet.ofList [a,e,h]
  | .bei => CellSet.ofList [b,e,i]
  | .afi => CellSet.ofList [a,f,i]
  | .aej => CellSet.ofList [a,e,j]

def Source (x : State) : Prop :=
  Rules.liveBoard x.1.val = true ∧ ∃ ref,
    RMemory.gate x.1.val = some ref ∧ ref.kind ≠ .BASE ∧ x.2 = .active ref

def board (shape : Shape) (sym : Frame4) (gray : CellSet) : Board :=
  transform sym ⟨shape.cells, gray, .second⟩

def candidate (shape : Shape) (sym : Frame4) (gray : CellSet) : List State :=
  let s := board shape sym gray
  if live : Rules.liveBoard s = true then
    let p : Rules.Position := ⟨s, by simp only [Rules.validBoard,live,Bool.true_or]⟩
    match RMemory.gate s with
    | some ref => if ref.kind == .BASE then [] else [(p, .active ref)]
    | none => []
  else []

/-- 7 shapes × 4 frames × 120 Gray triples before overlap, source guard and
duplicate filtering. Candidates retain the actual selected reference. -/
def sources (shape : Shape) (sym : Frame4) : List State :=
  XFoundation.triples.flatMap (candidate shape sym)

def stepped (x : State) (t : Rules.Position) : State :=
  (t, RMemory.update x.2 x.1.val t.val)

def height (x : State) : Nat :=
  match x.2 with | .active ref => ref.height | _ => 0

/-- The controller's actual quiet action, including its retained spatial
frame. A witness still must belong to Rules.successors to establish legality. -/
def actionMatches (ref : RMemory.GateRef) (s t : Board) : Bool :=
  match RMemory.responseAction ref s with
  | none => false
  | some act =>
    t.black == CellSet.ofFunction (fun cell =>
      (s.black.has cell && !act.origin.has cell) || act.target.has cell) && t.gray == s.gray

def handedHere (x : State) : Bool :=
  match x.2 with | .handed _ entry => entry == x.1.val | _ => false

/-- Classify the actual response target. A BASE label is accepted only with
an independently supplied occupancy foundation predicate. -/
def targetCheck (foundation : Board → Bool) (oldHeight : Nat) (t : Rules.Position) : Bool :=
  Rules.liveBoard t.val &&
    match RMemory.gate t.val with
    | none => false
    | some ref => if ref.kind == .BASE then foundation t.val else decide (ref.height < oldHeight)

def checkReply (foundation : Board → Bool) (x : State) (t : Rules.Position) : Bool :=
  Rules.liveBoard t.val &&
    if RMemory.immediate t.val then
      (Rules.successors t).any (fun u => Rules.winner u == some .first)
    else match x.2 with
    | .active ref => (Rules.successors t).any (fun u =>
        actionMatches ref t.val u.val && targetCheck foundation ref.height u)
    | _ => false

def checkSource (foundation : Board → Bool) (x : State) : Bool :=
  Rules.liveBoard x.1.val && x.1.val.turn == .second &&
    (match x.2 with | .active ref => decide (0 < ref.height) | _ => false) &&
    (Rules.successors x.1).all (checkReply foundation x)

theorem source_ref {x : State} (h : Source x) : ∃ ref,
    RMemory.gate x.1.val = some ref ∧ ref.kind ≠ .BASE ∧ x.2 = .active ref := h.2

theorem source_turn {x : State} (h : Source x) : x.1.val.turn = .second :=
  RControllerCover.gate_turn h.2.choose_spec.1

theorem source_live {x : State} (h : Source x) : RGame.extension.game.winner x = none :=
  Rules.live_board_no_winner x.1.val h.1

theorem source_positive {x : State} (h : Source x) : 0 < height x := by
  obtain ⟨ref,found,nonbase,memory⟩ := h.2
  simp only [height,memory]
  exact RControllerCover.gate_positive found nonbase

theorem source_height_le_three {x : State} (h : Source x) : height x ≤ 3 := by
  obtain ⟨ref,found,_,memory⟩ := h.2
  simp only [height,memory]
  exact RControllerCover.gate_height_bound found

theorem response_turn {x : State} (h : Source x) {t : Rules.Position}
    (legal : Rules.game.Move x.1 t) : t.val.turn = .first := by
  have turn := Rules.move_turn legal
  change t.val.turn = x.1.val.turn.other at turn
  simpa only [source_turn h,Player.other] using turn

theorem response_memory {x : State} (h : Source x) {t : Rules.Position}
    (_legal : Rules.game.Move x.1 t) (noW0 : RMemory.immediate t.val = false) :
    (stepped x t).2 = x.2 := by
  obtain ⟨ref,_,_,memory⟩ := h.2
  change RMemory.update x.2 x.1.val t.val = x.2
  rw [memory]
  exact RMemory.gray_preserves_ref ref _ _ (source_turn h) (by simp [noW0])

theorem stepped_legal {x : State} {t : Rules.Position} (legal : Rules.game.Move x.1 t) :
    RGame.extension.game.Move x (stepped x t) := ⟨legal,rfl⟩

theorem gate_shape_enum {s : Board} {ref : RMemory.GateRef}
    (found : RMemory.gate s = some ref) (nonbase : ref.kind ≠ .BASE) :
    ∃ shape : Shape, (transform ref.symmetry s).black = shape.cells := by
  have shapes := RControllerCover.gate_shape found nonbase
  rw [(RControllerCover.gate_sound found).1] at shapes
  simp only [RControllerCover.gateShapes,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at shapes
  rcases shapes with h | h | h | h | h | h | h
  · exact ⟨.ace,h⟩
  · exact ⟨.abe,h⟩
  · exact ⟨.abf,h⟩
  · exact ⟨.aeh,h⟩
  · exact ⟨.bei,h⟩
  · exact ⟨.afi,h⟩
  · exact ⟨.aej,h⟩

theorem board_of_frame (s : Board) (shape : Shape) (sym : Frame4)
    (black : (transform sym s).black = shape.cells) (turn : s.turn = .second) :
    board shape sym (transform sym s).gray = s := by
  have framed : (⟨shape.cells,(transform sym s).gray,.second⟩ : Board) = transform sym s := by
    cases s with
    | mk b g t =>
      simp only [transform,Board.mk.injEq] at *
      exact ⟨black.symm,trivial,turn.symm⟩
  unfold board
  rw [framed]
  exact transform_involution sym s

/-- Every actual positive selected gate, with its actual saved reference,
appears among the finite 7×4×120 construction candidates. -/
theorem source_cover {x : State} (h : Source x) :
    ∃ shape sym, x ∈ sources shape sym := by
  obtain ⟨ref,found,nonbase,memory⟩ := h.2
  obtain ⟨shape,black⟩ := gate_shape_enum found nonbase
  have grayCount : Rules.count x.1.val.gray = 3 := by
    have live := h.1
    simp only [Rules.liveBoard,Bool.and_eq_true,beq_iff_eq] at live
    exact live.2
  have grayMem := XFoundation.triple_cover (transform ref.symmetry x.1.val).gray
    ((XFoundation.transform_count ref.symmetry x.1.val.gray).trans grayCount)
  refine ⟨shape,ref.symmetry,List.mem_flatMap.mpr ⟨_,grayMem,?_⟩⟩
  have boardEq := board_of_frame x.1.val shape ref.symmetry black (source_turn h)
  unfold candidate
  simp only [boardEq]
  simp only [dite_eq_left h.1,found,nonbase,beq_iff_eq,ite_false,List.mem_singleton]
  exact Prod.ext (Subtype.ext rfl) memory

end Abalone.RGate
