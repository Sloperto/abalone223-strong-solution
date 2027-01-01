import Abalone.Rules
open Abalone Abalone.Rules AbstractGame

def letter (c : Cell10) : String :=
  match c with
  | .a => "a" | .b => "b" | .c => "c" | .d => "d" | .e => "e"
  | .f => "f" | .g => "g" | .h => "h" | .i => "i" | .j => "j"

def setName (s : CellSet) : String := String.join ((Cell10.all.filter s.has).map letter)

def key (b : Board) : String :=
  setName b.black ++ "/" ++ setName b.gray ++ "/" ++ (if b.turn == .first then "B" else "G")

def choose3 : List Cell10 → List (List Cell10)
  | [] => []
  | x :: xs => ((choose2 xs).map (x :: ·)) ++ choose3 xs
where
  choose2 : List Cell10 → List (List Cell10)
    | [] => []
    | y :: ys => (ys.map fun z => [y, z]) ++ choose2 ys

def boards : List Board :=
  (choose3 Cell10.all).flatMap fun bl =>
    (choose3 (Cell10.all.filter (!bl.contains ·))).flatMap fun gr =>
      [.first, .second].map fun t => ⟨CellSet.ofList bl, CellSet.ofList gr, t⟩

def line (b : Board) : String :=
  if h : validBoard b = true then
    let p : Position := ⟨b, h⟩
    let ss := (successors p).map fun t => key t.val
    key b ++ "\t" ++ String.intercalate "," ss
  else key b ++ "\tINVALID"

def main : IO Unit := do
  let ls := boards.map line
  IO.println s!"count {ls.length}"
  for l in ls do IO.println l
