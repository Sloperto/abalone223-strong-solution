import Abalone.RGeometry
import AbstractGame.MemoryTransfer

/-!
# The concrete Black R gate controller

This file ports the occupancy predicates and the remembered-gate control flow
of `r_outer_handoff.geometry`, `r_split_progress.geometry`, and `unfold_r` in
`final_acceptance.audit_final`. It does not define Abalone's full legal-move
relation or prove the geometric lemmas used by the Python policy. In particular,
the initial source move and the base strategies remain separate obligations.

The CP1 existence test below fixes the published four outer attacks and six
refillers. `hasCompletion` is false when the moving side already owns both
centers, a case where the Python constructor instead requires its caller not
to invoke it. The gate/initializer guards never rely on that extra convention.

After a Gray move we eagerly record an immediate Black winning handoff; this
is exactly the zero-additional-ply W0 branch at the next Python control point.
Otherwise the entire remembered gate, including its old frame snapshot, stays
unchanged. Only an actual Black move causes fresh gate classification.
-/

namespace Abalone
namespace RMemory

open Cell10
open AbstractGame

def hasAll (s : CellSet) (xs : List Cell10) : Bool := xs.all s.has
def hasAny (s : CellSet) (xs : List Cell10) : Bool := xs.any s.has
def exactCells (s : CellSet) (xs : List Cell10) : Bool := s == CellSet.ofList xs
def bothCenters (s : CellSet) : Bool := s.has e && s.has f
def oneCenter (s : CellSet) : Bool := s.has e != s.has f
def supported (s : CellSet) : Bool := s.has d || s.has g

def own (s : Board) : CellSet :=
  match s.turn with | .first => s.black | .second => s.gray

def other (s : Board) : CellSet :=
  match s.turn with | .first => s.gray | .second => s.black

/-- Lemma 1's fourteen occupancy patterns; this performs no move search. -/
def ejectionPairs : List (List Cell10 × Cell10) :=
  [([a,b],c), ([b,c],a), ([h,i],j), ([i,j],h),
   ([a,e],i), ([e,i],a), ([b,f],j), ([f,j],b),
   ([b,e],h), ([e,h],b), ([c,f],i), ([f,i],c),
   ([e,f],d), ([e,f],g)]

def immediate (s : Board) : Bool :=
  ejectionPairs.any fun (pair, victim) => hasAll (own s) pair && (other s).has victim

def outerAttacks : List (List Cell10 × Cell10) :=
  [([a,b],c), ([b,c],a), ([h,i],j), ([i,j],h)]

def outerThreats (attacker defender : CellSet) : List Cell10 :=
  (outerAttacks.filter fun (pair, victim) =>
    hasAll attacker pair && defender.has victim).map Prod.snd

def hasCompletion (s : Board) : Bool :=
  if bothCenters (own s) then false else
  let u := if (own s).has f then transform .L s else s
  let p := own u
  let w := other u
  let threatened := outerThreats w p
  if !hasAny p [e,f] then
    !hasAny w [e,f] && outerAttacks.any (fun (pair, _) =>
      hasAll p pair && threatened.all (fun v => pair.contains v))
  else if !w.has f then
    [b,c,d,g,i,j].any (fun refill =>
      p.has refill && threatened.all (fun v => v == refill))
  else if p.has d && !(p.has g || w.has g) then
    let b' := CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => p.has v && v != d) ++ [f])
    let w' := CellSet.ofList (([a,b,c,d,e,f,g,h,i,j].filter fun v => w.has v && v != f) ++ [g])
    (outerThreats w' b').isEmpty
  else false

/-- PF3/PK4's robust Black shapes, with the same L normalization. -/
def robust (s : CellSet) : Bool :=
  if bothCenters s then true else
  let u := if s.has f then CellSet.transform .L s else s
  u.has e && ((u.has g && !hasAny u [c,j]) ||
    (u.has d && hasAny u [b,g,i]))

def braceFrame (s : Board) : Option Board :=
  Frame4.all.findSome? fun sym =>
    let u := transform sym s
    if exactCells u.black [a,d,e] || exactCells u.black [c,d,e] ||
        exactCells u.black [a,d,f] then some u else none

def cornerTarget (s : Board) : Bool :=
  Frame4.all.any fun sym =>
    let u := transform sym s
    exactCells u.black [a,d,f] &&
      (hasAll u.gray [g,j] ||
        (u.gray.has c && !u.gray.has e && !hasAll u.gray [h,i]))

def supportedTarget (s : Board) : Bool :=
  if robust s.black then true else
  match braceFrame s with
  | none => false
  | some u =>
    if exactCells u.black [a,d,e] then
      !(exactCells u.gray [b,f,g] || exactCells u.gray [b,f,i] ||
        exactCells u.gray [b,g,j] || exactCells u.gray [c,f,j])
    else if exactCells u.black [c,d,e] then
      !(exactCells u.gray [a,f,g] || exactCells u.gray [b,f,j] ||
        exactCells u.gray [b,g,i] || exactCells u.gray [b,g,j] ||
        exactCells u.gray [b,i,j] || exactCells u.gray [f,g,j])
    else cornerTarget u

inductive GateKind where
  | BASE | T | F | N | W | I | J | X | CA | CH | CJ
  deriving DecidableEq, Repr

def GateKind.height : GateKind → Nat
  | .BASE => 0
  | .T | .I | .X | .CA => 1
  | .F | .N => 2
  | .W | .J | .CH | .CJ => 3

structure GateRef where
  kind : GateKind
  symmetry : Frame4
  frame : Board
  deriving DecidableEq, Repr

/-- Height is retained exactly through the retained kind; inconsistent copies
of the published constant height are unrepresentable. -/
def GateRef.height (ref : GateRef) : Nat := ref.kind.height

def anchor (s : Board) : Bool :=
  (exactCells s.black [a,i,j] && exactCells s.gray [d,e,h]) ||
  (exactCells s.black [a,f,g] && exactCells s.gray [b,d,e]) ||
  (exactCells s.black [a,i,j] && exactCells s.gray [b,e,h]) ||
  (exactCells s.black [a,c,e] && exactCells s.gray [d,f,j]) ||
  (exactCells s.black [a,b,e] && exactCells s.gray [d,f,g])

def gateMatches (kind : GateKind) (s : Board) : Bool :=
  let p := s.black
  let w := s.gray
  match kind with
  | .BASE => false
  | .T => exactCells p [a,c,e] && w.has d
  | .F => exactCells p [a,b,e] && (w.has d || exactCells w [c,f,g])
  | .N => exactCells p [a,b,f] && hasAny w [c,g]
  | .W => (exactCells p [a,e,h] || exactCells p [b,e,i]) && w.has d
  | .I => exactCells p [a,f,i] && w.has e && !hasAny w [d,h]
  | .J => exactCells p [a,e,j] && (exactCells w [c,f,h] || exactCells w [d,f,h])
  | .X => exactCells p [a,e,h] && exactCells w [c,f,j]
  | .CA => exactCells p [a,c,e] && !(exactCells w [b,g,j] || exactCells w [g,i,j])
  | .CH => exactCells p [a,e,h] &&
      !(exactCells w [b,f,j] || exactCells w [c,f,i] || exactCells w [c,g,j])
  | .CJ => exactCells p [a,e,j] && !exactCells w [b,g,i]

def makeRef (kind : GateKind) (sym : Frame4) (s : Board) : GateRef :=
  ⟨kind, sym, transform sym s⟩

def findGate (kind : GateKind) (s : Board) : Option GateRef :=
  Frame4.all.findSome? fun sym =>
    if gateMatches kind (transform sym s) then some (makeRef kind sym s) else none

/-- Priority is SP guards, bases, anchors, SP kinds, then CA/CH/CJ. -/
def gate (s : Board) : Option GateRef :=
  if s.turn != .second then none
  else if immediate s || bothCenters s.gray then none
  else if bothCenters s.black then some (makeRef .BASE .I s)
  else if hasCompletion s then none
  else if oneCenter s.black && supported s.black && supportedTarget s then
    some (makeRef .BASE .I s)
  else
    match Frame4.all.findSome? (fun sym =>
      if anchor (transform sym s) then some (makeRef .BASE sym s) else none) with
    | some ref => some ref
    | none => [GateKind.T, .F, .N, .W, .I, .J, .X, .CA, .CH, .CJ].findSome?
        (fun kind => findGate kind s)

structure ResponseAction where
  origin : CellSet
  target : CellSet
  deriving DecidableEq, Repr

def action (origin target : List Cell10) : ResponseAction :=
  ⟨CellSet.ofList origin, CellSet.ofList target⟩

def ResponseAction.transform (sym : Frame4) (a : ResponseAction) : ResponseAction :=
  ⟨CellSet.transform sym a.origin, CellSet.transform sym a.target⟩

def pivot (p w : CellSet) : ResponseAction :=
  if exactCells p [a,e,h] then
    if hasAll w [f,j] then action [a,e] [e,i] else action [e,h] [b,e]
  else if hasAll w [f,j] then action [b,e] [e,h] else action [e,i] [a,e]

/-- The named response in the retained frame. Legal applicability is separate. -/
def responseInFrame (kind : GateKind) (s : Board) : Option ResponseAction :=
  let w := s.gray
  match kind with
  | .BASE => none
  | .T | .CA => some (if !w.has f then action [c] [f]
      else if !w.has g then action [c] [g]
      else if !w.has d then action [a] [d] else action [c] [b])
  | .F => some (if !w.has f then action [b] [f] else action [b] [c])
  | .N => some (if !w.has e then action [a] [e]
      else if w.has i then action [a] [d] else action [b] [c])
  | .W => some (pivot s.black w)
  | .I => some (if !w.has e then action [a] [e] else action [a] [d])
  | .J => some (if hasAll w [b,c] || hasAll w [f,g] then action [a,e] [e,i]
      else if !w.has f then action [j] [f] else action [j] [g])
  | .X => some (action [h] [d])
  | .CH => some (if w.has d || hasAll w [f,g] then pivot (CellSet.ofList [a,e,h]) w
      else action [h] [d])
  | .CJ => some (if hasAll w [b,c] then
      if w.has d then action [a,e] [e,i] else action [a] [d]
      else if hasAll w [f,g] then
        if w.has c then action [e] [b] else action [a,e] [e,i]
      else if !w.has f then action [j] [f] else action [j] [g])

def responseAction (ref : GateRef) (s : Board) : Option ResponseAction :=
  (responseInFrame ref.kind (transform ref.symmetry s)).map
    (ResponseAction.transform ref.symmetry)

inductive HandoffReason where
  | W0 | W1 | ROBUST
  | BASE (ref : GateRef)
  deriving DecidableEq, Repr

inductive Memory where
  | pending
  | active (ref : GateRef)
  | handed (reason : HandoffReason) (entryBoard : Board)
  | invalid
  deriving DecidableEq, Repr

/-- Black is always the protected player (`first`); no color-renaming callback. -/
def initialMemory (s : Board) : Memory :=
  if s.turn != .first then .invalid
  else if immediate s || bothCenters s.black then .handed .W0 s
  else if hasCompletion s then .handed .W1 s
  else if oneCenter s.black && supported s.black && robust s.black then
    .handed .ROBUST s
  else .pending

def enterActual (t : Board) : Memory :=
  match gate t with
  | none => .invalid
  | some ref =>
    if ref.kind == .BASE then .handed (.BASE ref) t else .active ref

/-- Every source/target argument is an actual observed board. In particular,
the constructor's normalized `target_gate` metadata is never an input. -/
def update (m : Memory) (s t : Board) : Memory :=
  match m with
  | .handed reason entry => .handed reason entry
  | .invalid => .invalid
  | .pending => if s.turn == .first then enterActual t else .pending
  | .active ref =>
    if s.turn == .first then enterActual t
    else if t.turn == .first && immediate t then .handed .W0 t else .active ref

inductive Decision where
  | source
  | response (a : ResponseAction)
  | handoff (reason : HandoffReason) (entryBoard : Board)
  | wait
  | invalid
  deriving DecidableEq, Repr

def decision (m : Memory) (s : Board) : Decision :=
  match m with
  | .handed reason entry => .handoff reason entry
  | .invalid => .invalid
  | .pending => if s.turn == .first then .source else .wait
  | .active ref =>
    if s.turn != .first then .wait
    else if immediate s then .handoff .W0 s
    else match responseAction ref s with
      | none => .invalid
      | some response => .response response

def extension (G : Game Board) : MemoryExtension G Memory := ⟨update⟩

theorem handed_lock (reason : HandoffReason) (entry s t : Board) :
    update (.handed reason entry) s t = .handed reason entry := rfl

theorem gray_preserves_ref (ref : GateRef) (s t : Board)
    (gray : s.turn = .second) (noW0 : !(t.turn == .first && immediate t) = true) :
    update (.active ref) s t = .active ref := by
  by_cases ht : t.turn = .first <;> simp_all [update]

theorem gray_winning_handoff (ref : GateRef) (s t : Board)
    (gray : s.turn = .second) (black : t.turn = .first) (win : immediate t = true) :
    update (.active ref) s t = .handed .W0 t := by
  simp [update, gray, black, win]

theorem black_reclassifies_actual (ref : GateRef) (s t : Board)
    (black : s.turn = .first) : update (.active ref) s t = enterActual t := by
  simp [update, black]

theorem pending_reclassifies_actual (s t : Board) (black : s.turn = .first) :
    update .pending s t = enterActual t := by
  simp [update, black]

theorem gate_height_le_three (ref : GateRef) : ref.height ≤ 3 := by
  rcases ref with ⟨kind, sym, board⟩
  cases kind <;> simp [GateRef.height, GateKind.height]

theorem makeRef_actual_frame (kind : GateKind) (sym : Frame4) (s : Board) :
    (makeRef kind sym s).frame = transform sym s := rfl

theorem extension_update (G : Game Board) (m : Memory) (s t : Board) :
    (extension G).update m s t = update m s t := rfl

/-- The abstract kernel's actual-ply correspondence applies to this concrete
controller. `G` still supplies legal moves and winners; no Abalone instance is
silently asserted here. -/
theorem reach_iff (G : Game Board) (σ : Strategy (extension G).game .first)
    {s0 s : Board} {a0 a : Memory} {n : Nat} {m : σ.Memory} :
    Reach ((extension G).lower σ a0) s0 n (a, m) s ↔
      Reach σ (s0, a0) n m (s, a) :=
  (extension G).reach_iff σ

theorem nonloss_lower (G : Game Board) {s : Board} {m : Memory}
    (h : Nonloss (extension G).game .first (s, m)) : Nonloss G .first s :=
  (extension G).nonloss_lower h

end RMemory
end Abalone
