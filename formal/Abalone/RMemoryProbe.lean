import Abalone.RMemory

/-! Executable port-parity probe. Evaluation is a cross-check, not a new
kernel proof of Abalone legality or of the supplied Python expectations. -/

namespace Abalone.RMemoryProbe

open AbstractGame
open RMemory

def bit (b : Bool) : String := if b then "1" else "0"
def turn (p : Player) : String := if p == .first then "0" else "1"
def board (s : Board) : String :=
  s!"{s.black.encode}:{s.gray.encode}:{turn s.turn}"
def frame : Frame4 → String
  | .I => "I" | .L => "L" | .H => "H" | .R => "R"
def kind : GateKind → String
  | .BASE => "BASE" | .T => "T" | .F => "F" | .N => "N" | .W => "W"
  | .I => "I" | .J => "J" | .X => "X" | .CA => "CA" | .CH => "CH" | .CJ => "CJ"
def ref (r : GateRef) : String :=
  s!"{kind r.kind}:{frame r.symmetry}:{r.height}:{board r.frame}"
def gateView (s : Board) : String := (gate s).map ref |>.getD "_"
def reason : HandoffReason → String
  | .W0 => "W0" | .W1 => "W1" | .ROBUST => "ROBUST"
  | .BASE r => "BASE[" ++ ref r ++ "]"
def memory : Memory → String
  | .pending => "P"
  | .active r => "A:" ++ ref r
  | .handed why entry => s!"H:{reason why}:{board entry}"
  | .invalid => "X"
def decisionView : Decision → String
  | .source => "S"
  | .response a => s!"R:{a.origin.encode}:{a.target.encode}"
  | .handoff why entry => s!"H:{reason why}:{board entry}"
  | .wait => "W"
  | .invalid => "X"

def parseNat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError ("Invalid natural: " ++ s))

def parseBoard (b w p : String) : IO Board := do
  let bb ← parseNat b
  let ww ← parseNat w
  let pp ← parseNat p
  if bb >= 1024 || ww >= 1024 || pp > 1 then
    throw (IO.userError "Invalid mask or turn")
  pure (Board.ofMasks bb ww (if pp == 0 then .first else .second))

def parseFrame : String → IO Frame4
  | "I" => pure .I | "L" => pure .L | "H" => pure .H | "R" => pure .R
  | s => throw (IO.userError ("Invalid frame: " ++ s))

def evaluate (line : String) : IO String := do
  match line.splitOn " " with
  | ["O", b, w, p] =>
      let s ← parseBoard b w p
      let st := s.turn == .second && oneCenter s.black && supported s.black && supportedTarget s
      pure (String.intercalate "|" ["O", bit (immediate s), bit (hasCompletion s),
        bit (robust s.black), bit st, gateView s, memory (initialMemory s)])
  | ["P", b, w, p, f] =>
      let s ← parseBoard b w p
      let ff ← parseFrame f
      pure ("P|" ++ board (transform ff s))
  | ["U", b, w, p, bb, ww, pp] =>
      let s ← parseBoard b w p
      let t ← parseBoard bb ww pp
      pure ("U|" ++ memory (update (initialMemory s) s t))
  | ["R", b, w, p, bb, ww, pp] =>
      let s ← parseBoard b w p
      let t ← parseBoard bb ww pp
      let m := update (enterActual s) s t
      pure ("R|" ++ memory m ++ "|" ++ decisionView (decision m t))
  | ["S", b, w, p, bb, ww, pp, bbb, www, ppp] =>
      let s ← parseBoard b w p
      let t ← parseBoard bb ww pp
      let endBoard ← parseBoard bbb www ppp
      let m := update (enterActual s) s t
      pure ("S|" ++ memory (update m t endBoard))
  | _ => throw (IO.userError ("Invalid probe command: " ++ line))

end Abalone.RMemoryProbe

def main (args : List String) : IO Unit := do
  match args with
  | [input] =>
      let body ← IO.FS.readFile input
      for line in body.splitOn "\n" do
        if !line.isEmpty then
          IO.println (← Abalone.RMemoryProbe.evaluate line)
  | _ => throw (IO.userError "Expected one input file; results are written only to stdout")
