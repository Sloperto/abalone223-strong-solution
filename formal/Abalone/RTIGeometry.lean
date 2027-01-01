import Abalone.RGame
import Abalone.RuleEquivalence
import Abalone.XBaseNonloss

/-! Actual height-one T/I entries. Sources are occupancy candidates filtered by
the existing controller, not a replacement definition of the original R domain.
Finite checks below inspect actual legal successors, including forced pass.
No outcome table, native_decide, or assumed nonloss is used. -/
namespace Abalone.RTI
open AbstractGame Cell10

abbrev State := Rules.Position × RMemory.Memory

inductive Kind where
  | T | I
  deriving DecidableEq, Repr

def Kind.gate : Kind → RMemory.GateKind
  | .T => .T | .I => .I

def Kind.shape : Kind → CellSet
  | .T => CellSet.ofList [a,c,e]
  | .I => CellSet.ofList [a,f,i]

def board (kind : Kind) (sym : Frame4) (gray : CellSet) : Board :=
  transform sym ⟨kind.shape, gray, .second⟩

def candidate (kind : Kind) (sym : Frame4) (gray : CellSet) : List State :=
  let s := board kind sym gray
  if valid : Rules.validBoard s = true then
    match RMemory.enterActual s with
    | .active ref =>
      if ref.kind == kind.gate then [(⟨s,valid⟩, .active ref)] else []
    | _ => []
  else []

def sources (kind : Kind) (sym : Frame4) : List State :=
  XFoundation.triples.flatMap (candidate kind sym)

def Source (x : State) : Prop := ∃ kind sym, x ∈ sources kind sym

def actionMatches (x : State) (t : Rules.Position) : Bool :=
  match RMemory.decision x.2 x.1.val with
  | .response act =>
    t.val.black == CellSet.ofFunction (fun cell =>
      (x.1.val.black.has cell && !act.origin.has cell) || act.target.has cell) &&
      t.val.gray == x.1.val.gray
  | _ => false

def stepped (x : State) (t : Rules.Position) : State :=
  (t, RMemory.update x.2 x.1.val t.val)

def handedHere (x : State) : Bool :=
  match x.2 with
  | .handed _ entry => entry == x.1.val
  | _ => false

/-- Independent occupancy/phase obligation for a live non-W0 arrival.
The existing controller's BASE recognition is not a nonloss proof. "Missing"
means additional to the earlier X-only foundation; RTIFoundation discharges it. -/
def MissingFoundation (s : Rules.Position) : Prop :=
    (Rules.liveBoard s.val = true ∧ s.val.turn = .second ∧
      RMemory.immediate s.val = false ∧
      (RMemory.supportedTarget s.val = true ∨
       ∃ sym, (transform sym s.val).black = CellSet.ofList [a,b,e] ∧
         (transform sym s.val).gray = CellSet.ofList [d,f,g]))

def Foundation (s : Rules.Position) : Prop := XFoundation.SafeRegion s ∨ MissingFoundation s

def foundationCheck (s : Rules.Position) : Bool :=
  XFoundation.admitted s.val ||
    (Rules.liveBoard s.val && s.val.turn == .second && !RMemory.immediate s.val &&
      (RMemory.supportedTarget s.val || Frame4.all.any (fun sym =>
        let u := transform sym s.val
        u.black == CellSet.ofList [a,b,e] && u.gray == CellSet.ofList [d,f,g])))

def checkReply (x : State) (t : Rules.Position) : Bool :=
  Rules.liveBoard t.val &&
    if RMemory.immediate t.val then
      (Rules.successors t).any (fun u => Rules.winner u == some .first)
    else (Rules.successors t).any (fun u =>
      actionMatches (stepped x t) u && foundationCheck u && handedHere (stepped (stepped x t) u))

def checkSource (x : State) : Bool :=
  Rules.liveBoard x.1.val && x.1.val.turn == .second &&
    (match x.2 with | .active ref => ref.height == 1 | _ => false) &&
    (Rules.successors x.1).all (checkReply x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem checked_T_I : ∀ kind sym, (sources kind sym).all checkSource = true := by
  intro kind sym
  cases kind <;> cases sym <;> decide +kernel

theorem foundation_of_check {s : Rules.Position} (h : foundationCheck s = true) : Foundation s := by
  simp only [foundationCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true] at h
  rcases h with old | ⟨⟨⟨live,turn⟩,safe⟩, supported | ⟨sym,_,black,gray⟩⟩
  · exact Or.inl old
  · exact Or.inr ⟨live,turn,safe,Or.inl supported⟩
  · exact Or.inr ⟨live,turn,safe,Or.inr ⟨sym,black,gray⟩⟩

theorem source_checked {x : State} (h : Source x) : checkSource x = true := by
  obtain ⟨kind,sym,member⟩ := h
  exact (List.all_eq_true.mp (checked_T_I kind sym)) x member

end Abalone.RTI
