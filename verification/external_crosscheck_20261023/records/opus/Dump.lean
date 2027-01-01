import Abalone.Rules
open Abalone AbstractGame

def letter : Cell10 → String
  | .a => "a" | .b => "b" | .c => "c" | .d => "d" | .e => "e"
  | .f => "f" | .g => "g" | .h => "h" | .i => "i" | .j => "j"

def cellsOf (s : CellSet) : String :=
  String.join (Cell10.all.filterMap fun c => if s.has c then some (letter c) else none)

def showB (b : Board) : String :=
  cellsOf b.black ++ "/" ++ cellsOf b.gray ++ (match b.turn with | .first => ";B" | .second => ";G")

def triples : List CellSet :=
  (Cell10.all.flatMap fun x => Cell10.all.flatMap fun y => Cell10.all.filterMap fun z =>
    if x.index < y.index && y.index < z.index then some (CellSet.ofList [x,y,z]) else none)

def main : IO Unit := do
  let mut n := 0
  for bl in triples do
    for gr in triples do
      for t in [Player.first, Player.second] do
        let b : Board := ⟨bl, gr, t⟩
        if h : Rules.validBoard b = true then
          if Rules.liveBoard b then
            let p : Rules.Position := ⟨b, h⟩
            let succ := (Rules.successors p).map (fun q => showB q.val)
            IO.println (showB b ++ " " ++ String.intercalate "," succ)
            n := n + 1
  IO.eprintln s!"live {n}"
