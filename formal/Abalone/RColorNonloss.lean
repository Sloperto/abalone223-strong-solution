import Abalone.ColorSwap
import Abalone.RWholeComplete
import AbstractGame.ColorRelabel

/-!
The original R theorem is transferred through the actual game symmetry.
`protectedSource p s` normalizes both colors and turn; it is not a claim that
both players are safe at an unchanged R source. Strategy memory is preserved.
-/

namespace Abalone.RColorNonloss
open AbstractGame

def colors : ColorRelabel Rules.game where
  swap := ColorSwap.swap
  involution := ColorSwap.swap_involution
  turn_swap := ColorSwap.swap_turn
  winner_swap := ColorSwap.swap_winner
  move_iff s t := (ColorSwap.move_iff s t).symm

theorem nonloss_iff (p : Player) (s : Rules.Position) :
    Nonloss Rules.game p s ↔ Nonloss Rules.game p.other (ColorSwap.swap s) :=
  colors.nonloss_iff p s

theorem protected_nonloss (p : Player) (s : Rules.Position)
    (source : RSource.protectedSource p s.val = true) : Nonloss Rules.game p s := by
  cases p with
  | first => exact RWhole.nonloss s source
  | second =>
    have swapped : Nonloss Rules.game .first (ColorSwap.swap s) :=
      RWhole.nonloss (ColorSwap.swap s) source
    have transferred := (nonloss_iff .first (ColorSwap.swap s)).mp swapped
    simpa only [ColorSwap.swap_involution, Player.other] using transferred

end Abalone.RColorNonloss
