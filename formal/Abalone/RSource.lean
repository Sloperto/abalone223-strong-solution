import Abalone.Rules
import Abalone.RMemory

/-! The original Black-to-move R₀ ∪ C source, independently of whether the
remembered controller classifies a position successfully. Definitions follow
`LEMMA_R_INVARIANT.md` §§1–2 and `R_GEOMETRIC_PROOF.md` §1. The candidate region
is not an outcome label. This file proves no whole-R nonloss or entry theorem.

Safe-center and surviving-answer tests use the actual `Rules.successors`,
including compulsory pass. Targets are deduplicated as boards before their
number is used; different actions with the same arrival count only once.
The fourteen immediate-ejection occupancy pairs are reused from RMemory.
-/
namespace Abalone.RSource
open AbstractGame Cell10

/-- All distinct actual successors of a live board. Terminal and malformed
boards have no successors here. No invalid-board fallback pass is introduced. -/
def targets (s : Board) : List Board :=
  if live : Rules.liveBoard s = true then
    let p : Rules.Position := ⟨s, by simp only [Rules.validBoard, live, Bool.true_or]⟩
    ((Rules.successors p).map Subtype.val).eraseDups
  else []

theorem mem_targets_iff {s : Rules.Position} (live : Rules.liveBoard s.val = true)
    (t : Board) : t ∈ targets s.val ↔
      ∃ q : Rules.Position, Rules.game.Move s q ∧ q.val = t := by
  simp only [targets, dite_eq_left live, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨q, member, eq⟩
    exact ⟨q, ⟨Rules.live_board_no_winner s.val live, member⟩, eq⟩
  · rintro ⟨q, legal, eq⟩
    exact ⟨q, legal.2, eq⟩

/-- The original player to move acquires both centers in target t. -/
def moverCenters (s t : Board) : Bool :=
  if s.turn == .first then RMemory.bothCenters t.black else RMemory.bothCenters t.gray

/-- W1 for either mover: a nonterminal actual move acquires both centers and
leaves no immediate ejection to the next player. -/
def safeCenter (s : Board) : Bool :=
  (targets s).any fun t => Rules.liveBoard t && moverCenters s t && !RMemory.immediate t

theorem safeCenter_iff (s : Board) : safeCenter s = true ↔
    ∃ t, t ∈ targets s ∧ Rules.liveBoard t = true ∧
      moverCenters s t = true ∧ RMemory.immediate t = false := by
  simp only [safeCenter, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨t, ht, ⟨hl, hc⟩, hi⟩
    exact ⟨t, ht, hl, hc, hi⟩
  · rintro ⟨t, ht, hl, hc, hi⟩
    exact ⟨t, ht, ⟨hl, hc⟩, hi⟩

/-- Black-to-move W0. This is a winning opportunity, not an already won
terminal. R excludes it before applying the threat categories. -/
def w0 (s : Board) : Bool := RMemory.immediate s || RMemory.bothCenters s.black

def l0 (s : Board) : Bool := RMemory.bothCenters s.gray

/-- Different Black victims threatened by Gray's fourteen ejection pairs.
Filter the cells rather than count attack pairs: two attacks on one victim
are a single-victim threat, not category I. -/
def victims (s : Board) : List Cell10 :=
  Cell10.all.filter fun victim => s.black.has victim &&
    RMemory.ejectionPairs.any (fun (pair, v) =>
      v == victim && RMemory.hasAll s.gray pair)

inductive Category where
  | invalid | W0 | L0 | I | II | III | IV | V
  deriving DecidableEq, Repr

/-- Classify hypothetical Gray threats without playing a Black move. The
turn flip is legal as an observation on a live occupancy, not a game move. -/
def category (s : Board) : Category :=
  if !(Rules.liveBoard s && s.turn == .first) then .invalid
  else if w0 s then .W0
  else if l0 s then .L0
  else if 2 ≤ (victims s).length then .I
  else if !(victims s).isEmpty then
    if safeCenter (Rules.flipBoard s) then .III else .II
  else if safeCenter (Rules.flipBoard s) then .IV else .V

/-- Distinct surviving Black moves A(s): do not concede immediate ejection,
Gray's existing center pair, or Gray's safe center acquisition. -/
def answers (s : Board) : List Board :=
  (targets s).filter fun t => Rules.liveBoard t && !RMemory.immediate t &&
    !RMemory.bothCenters t.gray && !safeCenter t

def answerCount (s : Board) : Nat := (answers s).length

theorem mem_answers_iff (s t : Board) : t ∈ answers s ↔
    t ∈ targets s ∧ Rules.liveBoard t = true ∧ RMemory.immediate t = false ∧
      RMemory.bothCenters t.gray = false ∧ safeCenter t = false := by
  simp only [answers, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨ht, ⟨⟨hl, hi⟩, hc⟩, hs⟩
    exact ⟨ht, hl, hi, hc, hs⟩
  · rintro ⟨ht, hl, hi, hc, hs⟩
    exact ⟨ht, ⟨⟨hl, hi⟩, hc⟩, hs⟩

def exceptionSeeds : List Board :=
  [⟨CellSet.ofList [a,d,i], CellSet.ofList [c,f,j], .first⟩,
   ⟨CellSet.ofList [a,e,h], CellSet.ofList [c,f,j], .first⟩,
   ⟨CellSet.ofList [a,f,h], CellSet.ofList [d,e,g], .first⟩]

def bridgeSeeds : List Board :=
  [⟨CellSet.ofList [a,c,e], CellSet.ofList [b,f,g], .first⟩,
   ⟨CellSet.ofList [a,c,e], CellSet.ofList [f,g,h], .first⟩,
   ⟨CellSet.ofList [a,b,j], CellSet.ofList [f,g,i], .first⟩]

/-- Four spatial frames only; the protected color is Black throughout R. -/
def inOrbit (seeds : List Board) (s : Board) : Bool :=
  Frame4.all.any fun sym => seeds.any fun seed => transform sym s == seed

def isException (s : Board) : Bool := inOrbit exceptionSeeds s

def bridge (s : Board) : Bool := inOrbit bridgeSeeds s

theorem inOrbit_iff (seeds : List Board) (s : Board) : inOrbit seeds s = true ↔
    ∃ sym, sym ∈ Frame4.all ∧ ∃ seed, seed ∈ seeds ∧ transform sym s = seed := by
  simp only [inOrbit, List.any_eq_true, beq_iff_eq]

/-- The original candidate R₀, including its explicit excluded X orbit. -/
def r0 (s : Board) : Bool :=
  match category s with
  | .II | .V => !isException s && decide (1 ≤ answerCount s)
  | .III | .IV => decide (2 ≤ answerCount s)
  | _ => false

theorem r0_iff (s : Board) : r0 s = true ↔
    ((category s = .II ∨ category s = .V) ∧ isException s = false ∧ 1 ≤ answerCount s) ∨
    ((category s = .III ∨ category s = .IV) ∧ 2 ≤ answerCount s) := by
  cases h : category s <;> simp [r0, h]

/-- The original whole source R₀ ∪ C. The occupancy/turn guard is explicit;
neither initialMemory, gate success, a chosen move nor a WDL label enters it. -/
def admitted (s : Board) : Bool :=
  Rules.liveBoard s && s.turn == .first && (r0 s || bridge s)

def Source (s : Rules.Position) : Prop := admitted s.val = true

theorem admitted_iff (s : Board) : admitted s = true ↔
    Rules.liveBoard s = true ∧ s.turn = .first ∧ (r0 s = true ∨ bridge s = true) := by
  simp only [admitted, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact and_assoc

theorem admitted_live {s : Board} (h : admitted s = true) : Rules.liveBoard s = true :=
  (admitted_iff s).mp h |>.1

theorem admitted_turn {s : Board} (h : admitted s = true) : s.turn = .first :=
  (admitted_iff s).mp h |>.2.1

theorem admitted_valid {s : Board} (h : admitted s = true) : Rules.validBoard s = true := by
  simp only [Rules.validBoard, admitted_live h, Bool.true_or]

theorem source_live {s : Rules.Position} (h : Source s) : Rules.game.winner s = none :=
  Rules.live_board_no_winner s.val (admitted_live h)

theorem source_turn {s : Rules.Position} (h : Source s) : Rules.game.turn s = .first :=
  admitted_turn h

/-- Initializing the controller is separate from source membership. Only
the sound turn guard is used here; this is no source-entry completeness. -/
theorem initial_not_invalid {s : Board} (h : admitted s = true) :
    RMemory.initialMemory s ≠ .invalid := by
  simp only [RMemory.initialMemory, admitted_turn h, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  split <;> (try split) <;> (try split) <;> simp

/-- To use the theorem for a designated protected Gray, exchange colors AND
the mover before applying the Black source. Spatial frames alone never do it. -/
def protectedSource (protectedPlayer : Player) (s : Board) : Bool :=
  admitted (Board.normalize protectedPlayer s)

theorem protectedSource_turn {p : Player} {s : Board} (h : protectedSource p s = true) :
    s.turn = p :=
  (Board.normalize_turn p s).mp (admitted_turn h)

end Abalone.RSource
