import Abalone.Rules

namespace Abalone.RulesProbe
open AbstractGame Rules
def boardText (s : Board) : String :=
  s!"{s.black.encode}:{s.gray.encode}:{if s.turn == .first then 0 else 1}"
def targetText (xs : List Position) : String :=
  String.intercalate ";" ((xs.map fun x => boardText x.val).eraseDups)
def winnerText : Option Player → String
  | none => "_" | some .first => "B" | some .second => "G"
def nat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "Invalid number")
def evaluate (line : String) : IO String := do
  match line.splitOn " " with
  | [bs,gs,ts] =>
    let bb ← nat bs
    let gg ← nat gs
    let tt ← nat ts
    if bb >= 1024 || gg >= 1024 || tt > 1 then throw (IO.userError "Invalid mask or turn")
    let s := Board.ofMasks bb gg (if tt == 0 then .first else .second)
    if h : validBoard s = true then
      let pos : Position := ⟨s,h⟩
      let rejected := ((rawTargets s).filter fun t => !validBoard t).length
      pure (String.intercalate "|" [winnerText (winner pos),toString rejected,
        targetText (physicalTargets pos),targetText (successors pos)])
    else pure "INVALID"
  | _ => throw (IO.userError "Expected black mask, gray mask, turn")
end Abalone.RulesProbe

def main (args : List String) : IO Unit := do
  match args with
  | [path] =>
    let body ← IO.FS.readFile path
    for line in body.splitOn "\n" do
      if !line.isEmpty then IO.println (← Abalone.RulesProbe.evaluate line)
  | _ => throw (IO.userError "Expected one input file; output is only stdout")
