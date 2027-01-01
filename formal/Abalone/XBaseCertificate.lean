import Abalone.XBaseGeometry

/-! Local safety certificates for the preceding geometric region. Enumeration
is over six declared shapes, four frames and three-marble Gray occupancies;
there is no retrograde solve, WDL lookup, or premise from the X nonloss theorem. -/
namespace Abalone.XFoundation
open AbstractGame

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem checked_centerCorner_I : checkFamily .centerCorner .I = true := by decide +kernel
theorem checked_centerCorner_L : checkFamily .centerCorner .L = true := by decide +kernel
theorem checked_centerCorner_H : checkFamily .centerCorner .H = true := by decide +kernel
theorem checked_centerCorner_R : checkFamily .centerCorner .R = true := by decide +kernel
theorem checked_centerInner_I : checkFamily .centerInner .I = true := by decide +kernel
theorem checked_centerInner_L : checkFamily .centerInner .L = true := by decide +kernel
theorem checked_centerInner_H : checkFamily .centerInner .H = true := by decide +kernel
theorem checked_centerInner_R : checkFamily .centerInner .R = true := by decide +kernel
theorem checked_centerEnd_I : checkFamily .centerEnd .I = true := by decide +kernel
theorem checked_centerEnd_L : checkFamily .centerEnd .L = true := by decide +kernel
theorem checked_centerEnd_H : checkFamily .centerEnd .H = true := by decide +kernel
theorem checked_centerEnd_R : checkFamily .centerEnd .R = true := by decide +kernel
theorem checked_endPair_I : checkFamily .endPair .I = true := by decide +kernel
theorem checked_endPair_L : checkFamily .endPair .L = true := by decide +kernel
theorem checked_endPair_H : checkFamily .endPair .H = true := by decide +kernel
theorem checked_endPair_R : checkFamily .endPair .R = true := by decide +kernel
theorem checked_corner_I : checkFamily .corner .I = true := by decide +kernel
theorem checked_corner_L : checkFamily .corner .L = true := by decide +kernel
theorem checked_corner_H : checkFamily .corner .H = true := by decide +kernel
theorem checked_corner_R : checkFamily .corner .R = true := by decide +kernel
theorem checked_immediate_I : checkFamily .immediate .I = true := by decide +kernel
theorem checked_immediate_L : checkFamily .immediate .L = true := by decide +kernel
theorem checked_immediate_H : checkFamily .immediate .H = true := by decide +kernel
theorem checked_immediate_R : checkFamily .immediate .R = true := by decide +kernel

theorem checked_family (family : Family) (sym : Frame4) : checkFamily family sym = true := by
  cases family <;> cases sym
  · exact checked_centerCorner_I
  · exact checked_centerCorner_L
  · exact checked_centerCorner_H
  · exact checked_centerCorner_R
  · exact checked_centerInner_I
  · exact checked_centerInner_L
  · exact checked_centerInner_H
  · exact checked_centerInner_R
  · exact checked_centerEnd_I
  · exact checked_centerEnd_L
  · exact checked_centerEnd_H
  · exact checked_centerEnd_R
  · exact checked_endPair_I
  · exact checked_endPair_L
  · exact checked_endPair_H
  · exact checked_endPair_R
  · exact checked_corner_I
  · exact checked_corner_L
  · exact checked_corner_H
  · exact checked_corner_R
  · exact checked_immediate_I
  · exact checked_immediate_L
  · exact checked_immediate_H
  · exact checked_immediate_R

end Abalone.XFoundation
