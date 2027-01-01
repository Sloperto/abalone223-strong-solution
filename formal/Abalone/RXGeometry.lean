import Abalone.RGame
import Abalone.RuleEquivalence

/-! The height-one X gate, in all four remembered frames. Finite local facts
are proved by kernel reduction of the actual legal Game, not by tablebase
labels, Python, native evaluation, or assumptions about missing replies. -/
namespace Abalone.RX
open AbstractGame Cell10

inductive ReplyKind where
  | cToG | fToG | jToG
  deriving DecidableEq, Repr

def ReplyKind.all : List ReplyKind := [.cToG, .fToG, .jToG]

def replyGray : ReplyKind → List Cell10
  | .cToG => [f,g,j]
  | .fToG => [c,g,j]
  | .jToG => [c,f,g]

def source (sym : Frame4) : Rules.Position :=
  ⟨transform sym ⟨CellSet.ofList [a,e,h], CellSet.ofList [c,f,j], .second⟩,
    by cases sym <;> decide⟩

def reply (sym : Frame4) (kind : ReplyKind) : Rules.Position :=
  ⟨transform sym ⟨CellSet.ofList [a,e,h], CellSet.ofList (replyGray kind), .first⟩,
    by cases sym <;> cases kind <;> decide⟩

def target (sym : Frame4) (kind : ReplyKind) : Rules.Position :=
  ⟨transform sym ⟨CellSet.ofList [a,d,e], CellSet.ofList (replyGray kind), .second⟩,
    by cases sym <;> cases kind <;> decide⟩

def ref (sym : Frame4) : RMemory.GateRef := RMemory.makeRef .X sym (source sym).val

abbrev State := Rules.Position × RMemory.Memory

def gateState (sym : Frame4) : State := (source sym, .active (ref sym))
def replyState (sym : Frame4) (kind : ReplyKind) : State := (reply sym kind, .active (ref sym))
def targetState (sym : Frame4) (kind : ReplyKind) : State :=
  (target sym kind, RMemory.update (.active (ref sym)) (reply sym kind).val (target sym kind).val)

def replies (sym : Frame4) : List Rules.Position := ReplyKind.all.map (reply sym)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
/-- One certificate over the complete actual successor list, including the
Game's compulsory-pass rule. Each non-W0 reply is one of the three named moves.
This is local finite checking, not a new geometric compression argument. -/
theorem gray_all (sym : Frame4) :
    (Rules.successors (source sym)).all (fun t =>
      Rules.liveBoard t.val && (RMemory.immediate t.val || (replies sym).contains t)) = true := by
  cases sym <;> decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem gray_counts (sym : Frame4) :
    (Rules.successors (source sym)).length = 9 ∧
    ((Rules.successors (source sym)).filter (fun t => RMemory.immediate t.val)).length = 6 ∧
    ((Rules.successors (source sym)).filter (fun t => !RMemory.immediate t.val)).length = 3 ∧
    (Rules.successors (source sym)).Nodup := by
  cases sym <;> decide

theorem gray_live (sym : Frame4) {t : Rules.Position} (legal : Rules.game.Move (source sym) t) :
    Rules.liveBoard t.val = true := by
  have checked := (List.all_eq_true.mp (gray_all sym)) t legal.2
  simp only [Bool.and_eq_true] at checked
  exact checked.1

theorem gray_cases (sym : Frame4) {t : Rules.Position} (legal : Rules.game.Move (source sym) t) :
    RMemory.immediate t.val = true ∨ ∃ kind, t = reply sym kind := by
  have checked := (List.all_eq_true.mp (gray_all sym)) t legal.2
  simp only [Bool.and_eq_true, Bool.or_eq_true] at checked
  rcases checked.2 with win | member
  · exact Or.inl win
  · have member := List.contains_iff_mem.mp member
    obtain ⟨kind, _, eq⟩ := List.mem_map.mp member
    exact Or.inr ⟨kind, eq.symm⟩

/-- By the earlier generator/specification equivalence, the local universal
classification also covers every move in the independent natural-rule spec. -/
theorem gray_spec_cases (sym : Frame4) {t : Rules.Position}
    (legal : MoveSpec.Turn (source sym).val t.val) :
    RMemory.immediate t.val = true ∨ ∃ kind, t = reply sym kind :=
  gray_cases sym ((RuleEquivalence.game_move_iff _ _).mpr legal)

theorem source_live (sym : Frame4) : Rules.game.winner (source sym) = none := by
  cases sym <;> rfl

theorem reply_live (sym : Frame4) (kind : ReplyKind) : Rules.game.winner (reply sym kind) = none := by
  cases sym <;> cases kind <;> rfl

theorem source_turn (sym : Frame4) : Rules.game.turn (source sym) = .second := rfl
theorem reply_turn (sym : Frame4) (kind : ReplyKind) : Rules.game.turn (reply sym kind) = .first := rfl
theorem target_turn (sym : Frame4) (kind : ReplyKind) : Rules.game.turn (target sym kind) = .second := rfl

theorem height_one (sym : Frame4) : (ref sym).height = 1 := rfl

theorem ref_keeps_canonical_frame (sym : Frame4) :
    (ref sym).frame = (source .I).val := by
  cases sym <;> rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem named_gray_legal (sym : Frame4) (kind : ReplyKind) :
    Rules.game.Move (source sym) (reply sym kind) := by
  cases sym <;> cases kind <;> decide

theorem reply_no_W0 (sym : Frame4) (kind : ReplyKind) :
    RMemory.immediate (reply sym kind).val = false := by
  cases sym <;> cases kind <;> decide

theorem gray_nonW0_iff (sym : Frame4) (t : Rules.Position) :
    (Rules.game.Move (source sym) t ∧ RMemory.immediate t.val = false) ↔
      ∃ kind, t = reply sym kind := by
  constructor
  · rintro ⟨legal, noW0⟩
    rcases gray_cases sym legal with win | named
    · rw [noW0] at win
      contradiction
    · exact named
  · rintro ⟨kind, rfl⟩
    exact ⟨named_gray_legal sym kind, reply_no_W0 sym kind⟩

theorem named_gray_step (sym : Frame4) (kind : ReplyKind) :
    RGame.extension.game.Move (gateState sym) (replyState sym kind) := by
  refine ⟨named_gray_legal sym kind, ?_⟩
  change RMemory.Memory.active (ref sym) = RMemory.update (.active (ref sym))
    (source sym).val (reply sym kind).val
  exact (RMemory.gray_preserves_ref (ref sym) (source sym).val (reply sym kind).val rfl
    (by simp [reply_no_W0])).symm

theorem named_response (sym : Frame4) (kind : ReplyKind) :
    RMemory.decision (replyState sym kind).2 (reply sym kind).val =
      .response ((RMemory.action [h] [d]).transform sym) := by
  cases sym <;> cases kind <;> decide

theorem response_changes_named_marble (sym : Frame4) (kind : ReplyKind) :
    (target sym kind).val.black = Rules.replace (reply sym kind).val.black
      [frameCell sym h] [frameCell sym d] ∧
    (target sym kind).val.gray = (reply sym kind).val.gray := by
  cases sym <;> cases kind <;> decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem named_response_legal (sym : Frame4) (kind : ReplyKind) :
    Rules.game.Move (reply sym kind) (target sym kind) := by
  cases sym <;> cases kind <;> decide

/-- These ST arrivals are live height-zero handoffs, not winning terminals.
The ST nonloss strategy is a separate foundation certificate. -/
theorem supported_target (sym : Frame4) (kind : ReplyKind) :
    Rules.game.winner (target sym kind) = none ∧
    RMemory.supportedTarget (target sym kind).val = true ∧
    (targetState sym kind).2 = .handed
      (.BASE (RMemory.makeRef .BASE .I (target sym kind).val)) (target sym kind).val := by
  cases sym <;> cases kind <;> decide

/-- X has a twofold stabilizer. The deterministic controller selects I or L,
although the local proof below permits each of the four valid retained frames. -/
def chosenFrame : Frame4 → Frame4
  | .I | .H => .I
  | .L | .R => .L

theorem actual_entry (sym : Frame4) :
    (source sym, RMemory.enterActual (source sym).val) = gateState (chosenFrame sym) := by
  cases sym <;> decide

/-- Equal observed board/memory pairs cannot ask for different X responses. -/
theorem named_response_deterministic (sym otherSym : Frame4) (kind otherKind : ReplyKind)
    (eq : replyState sym kind = replyState otherSym otherKind) :
    targetState sym kind = targetState otherSym otherKind := by
  have saved : ref sym = ref otherSym := RMemory.Memory.active.inj (congrArg Prod.snd eq)
  have sameSym : sym = otherSym := congrArg RMemory.GateRef.symmetry saved
  subst otherSym
  revert eq
  cases sym <;> cases kind <;> cases otherKind <;> decide

def predecessor : Rules.Position :=
  ⟨⟨CellSet.ofList [a,e,i], CellSet.ofList [c,f,j], .first⟩, by decide⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem real_initial_entry :
    RGame.initialMemory predecessor = .pending ∧
    Rules.game.Move predecessor (source .I) ∧
    RGame.extension.game.Move (predecessor, RGame.initialMemory predecessor) (gateState .I) := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  change RMemory.Memory.active (ref .I) = RMemory.update (RGame.initialMemory predecessor)
    predecessor.val (source .I).val
  decide

end Abalone.RX
