import AbstractGame.Core

/-!
Concrete ten-cell geometry used by the existing R checkers.  The labels, axial
coordinates, bit numbers, four frame permutations, and colour normalization
agree with `independent.py` and `verification/split_tactics_compression/check.py`.
This module defines no game move relation and asserts no geometric completeness.
-/

namespace Abalone

inductive Cell10 where
  | a | b | c | d | e | f | g | h | i | j
  deriving DecidableEq, Repr

namespace Cell10

def all : List Cell10 := [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j]

def index : Cell10 → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4
  | .f => 5 | .g => 6 | .h => 7 | .i => 8 | .j => 9

def coord : Cell10 → Int × Int
  | .a => (0, 0) | .b => (1, 0) | .c => (2, 0) | .d => (-1, 1)
  | .e => (0, 1) | .f => (1, 1) | .g => (2, 1) | .h => (-1, 2)
  | .i => (0, 2) | .j => (1, 2)

end Cell10

inductive Frame4 where
  | I | L | H | R
  deriving DecidableEq, Repr

namespace Frame4

/-- The actual Python search order; its order matters for deterministic choice. -/
def all : List Frame4 := [.I, .L, .H, .R]

/-- `compose f g` applies `g` first, then `f`. -/
def compose : Frame4 → Frame4 → Frame4
  | .I, g => g
  | .L, .I => .L | .L, .L => .I | .L, .H => .R | .L, .R => .H
  | .H, .I => .H | .H, .L => .R | .H, .H => .I | .H, .R => .L
  | .R, .I => .R | .R, .L => .H | .R, .H => .L | .R, .R => .I

def coord (f : Frame4) (xy : Int × Int) : Int × Int :=
  match f with
  | .I => xy
  | .L => (2 - xy.2 - xy.1, xy.2)
  | .H => (xy.1 + xy.2 - 1, 2 - xy.2)
  | .R => (1 - xy.1, 2 - xy.2)

end Frame4

/-- MAPS: I=abcdefghij, L=cbagfedjih, H=hijdefgabc, R=jihgfedcba. -/
def frameCell : Frame4 → Cell10 → Cell10
  | .I, cell => cell
  | .L, .a => .c | .L, .b => .b | .L, .c => .a | .L, .d => .g
  | .L, .e => .f | .L, .f => .e | .L, .g => .d | .L, .h => .j
  | .L, .i => .i | .L, .j => .h
  | .H, .a => .h | .H, .b => .i | .H, .c => .j | .H, .d => .d
  | .H, .e => .e | .H, .f => .f | .H, .g => .g | .H, .h => .a
  | .H, .i => .b | .H, .j => .c
  | .R, .a => .j | .R, .b => .i | .R, .c => .h | .R, .d => .g
  | .R, .e => .f | .R, .f => .e | .R, .g => .d | .R, .h => .c
  | .R, .i => .b | .R, .j => .a

@[simp] theorem frameCell_involution (f : Frame4) (cell : Cell10) :
    frameCell f (frameCell f cell) = cell := by
  cases f <;> cases cell <;> rfl

theorem frameCell_compose (f g : Frame4) (cell : Cell10) :
    frameCell (f.compose g) cell = frameCell f (frameCell g cell) := by
  cases f <;> cases g <;> cases cell <;> rfl

/-- These permutations really are the stated axial-coordinate symmetries. -/
theorem frameCell_coord (f : Frame4) (cell : Cell10) :
    (frameCell f cell).coord = f.coord cell.coord := by
  cases f <;> cases cell <;> rfl

/-- A concrete occupancy vector, with decidable equality and no list-order issue. -/
structure CellSet where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  j : Bool
  deriving DecidableEq, Repr

namespace CellSet

def has (s : CellSet) : Cell10 → Bool
  | .a => s.a | .b => s.b | .c => s.c | .d => s.d | .e => s.e
  | .f => s.f | .g => s.g | .h => s.h | .i => s.i | .j => s.j

def ofFunction (p : Cell10 → Bool) : CellSet :=
  ⟨p .a, p .b, p .c, p .d, p .e, p .f, p .g, p .h, p .i, p .j⟩

def ofList (xs : List Cell10) : CellSet := ofFunction (fun cell => xs.contains cell)

def transform (f : Frame4) (s : CellSet) : CellSet :=
  ofFunction (fun cell => s.has (frameCell f cell))

@[simp] theorem has_ofFunction (p : Cell10 → Bool) (cell : Cell10) :
    (ofFunction p).has cell = p cell := by
  cases cell <;> rfl

@[simp] theorem transform_I (s : CellSet) : transform .I s = s := by
  cases s <;> rfl

@[simp] theorem transform_involution (f : Frame4) (s : CellSet) :
    transform f (transform f s) = s := by
  cases f <;> cases s <;> rfl

theorem transform_compose (f g : Frame4) (s : CellSet) :
    transform (f.compose g) s = transform f (transform g s) := by
  cases f <;> cases g <;> cases s <;> rfl

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Original `masks`: a is bit 0 and j is bit 9. -/
def encode (s : CellSet) : Nat :=
  bit s.a + 2 * bit s.b + 4 * bit s.c + 8 * bit s.d + 16 * bit s.e +
  32 * bit s.f + 64 * bit s.g + 128 * bit s.h + 256 * bit s.i + 512 * bit s.j

def decode (n : Nat) : CellSet := ofFunction (fun cell => n.testBit cell.index)

theorem encode_lt (s : CellSet) : s.encode < 1024 := by
  have bit_le (v : Bool) : bit v ≤ 1 := by cases v <;> decide
  have ha := bit_le s.a
  have hb := bit_le s.b
  have hc := bit_le s.c
  have hd := bit_le s.d
  have he := bit_le s.e
  have hf := bit_le s.f
  have hg := bit_le s.g
  have hh := bit_le s.h
  have hi := bit_le s.i
  have hj := bit_le s.j
  unfold encode
  omega

set_option maxRecDepth 4096 in
/-- The numeric bridge loses no occupancy information.  This is a kernel proof
over the ten Boolean fields, without an external computation oracle. -/
@[simp] theorem decode_encode (s : CellSet) : decode s.encode = s := by
  cases s with
  | mk aa bb cc dd ee ff gg hh ii jj =>
    cases aa <;> cases bb <;> cases cc <;> cases dd <;> cases ee <;>
      cases ff <;> cases gg <;> cases hh <;> cases ii <;> cases jj <;> rfl

theorem encode_injective {s t : CellSet} (h : s.encode = t.encode) : s = t := by
  have decoded := congrArg decode h
  simpa using decoded

end CellSet

/-- The Python tuple's third component is 0=Black, 1=Gray.  `first`=Black. -/
structure Board where
  black : CellSet
  gray : CellSet
  turn : AbstractGame.Player
  deriving DecidableEq, Repr

def transform (f : Frame4) (s : Board) : Board :=
  ⟨s.black.transform f, s.gray.transform f, s.turn⟩

@[simp] theorem transform_I (s : Board) : transform .I s = s := by
  cases s with
  | mk b g t => simp [transform]

@[simp] theorem transform_involution (f : Frame4) (s : Board) :
    transform f (transform f s) = s := by
  cases s with
  | mk b g t => simp [transform]

theorem transform_compose (f g : Frame4) (s : Board) :
    transform (f.compose g) s = transform f (transform g s) := by
  cases s with
  | mk b w t => simp [transform, CellSet.transform_compose]

namespace Board

def ofMasks (black gray : Nat) (turn : AbstractGame.Player) : Board :=
  ⟨CellSet.decode black, CellSet.decode gray, turn⟩

def masks (s : Board) : Nat × Nat × Nat :=
  (s.black.encode, s.gray.encode, match s.turn with | .first => 0 | .second => 1)

@[simp] theorem ofMasks_encode (s : Board) :
    ofMasks s.black.encode s.gray.encode s.turn = s := by
  cases s with
  | mk b g t => simp [ofMasks]

/-- Python suffix C: exchange occupancies AND exchange the player to move. -/
def swapColors (s : Board) : Board := ⟨s.gray, s.black, s.turn.other⟩

/-- Put the designated protected player in Black's coordinate. -/
def normalize (protectedPlayer : AbstractGame.Player) (s : Board) : Board :=
  match protectedPlayer with
  | .first => s
  | .second => s.swapColors

@[simp] theorem swapColors_involution (s : Board) : s.swapColors.swapColors = s := by
  cases s with
  | mk b g t => simp [swapColors]

theorem swapColors_transform (f : Frame4) (s : Board) :
    (transform f s).swapColors = transform f s.swapColors := rfl

@[simp] theorem normalize_involution (p : AbstractGame.Player) (s : Board) :
    normalize p (normalize p s) = s := by
  cases p <;> simp [normalize]

theorem normalize_transform (p : AbstractGame.Player) (f : Frame4) (s : Board) :
    normalize p (transform f s) = transform f (normalize p s) := by
  cases p <;> rfl

/-- Gray to move is not confused with Black to move when protection is swapped. -/
theorem normalize_turn (p : AbstractGame.Player) (s : Board) :
    (normalize p s).turn = .first ↔ s.turn = p := by
  cases s with
  | mk b g t =>
    cases p <;> cases t <;> simp [normalize, swapColors, AbstractGame.Player.other]

end Board
end Abalone
