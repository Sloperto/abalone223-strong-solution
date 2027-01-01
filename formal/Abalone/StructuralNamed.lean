import Abalone.StructuralWin

/-!
# v1.1 section 4's named positions sit at their boundary-distance levels

Each named representative of v1.1 4.2–4.3 and appendix B2 is checked by the
kernel to lie at level at most k. That k is the exact level according to the
independent Python engine (the kernel itself checks only "at most k"; two
fixtures check the level below fails for F57 and the first deep loss). Each k is
at most the bound v1.1 states: strong concession c≤2, its entry c≤3, BX1·BX5 and the deep losses c≤4,
the deep win c≤5. The finite-win consequences follow from `StructuralWin.sound`.
Symmetric copies are covered by the general theorems, not listed here.
-/

namespace Abalone.StructuralNamed
open AbstractGame Abalone.Cell10 Abalone.StructuralWin

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

def pos (black gray : List Cell10) (turn : Player)
    (h : Rules.validBoard ⟨CellSet.ofList black, CellSet.ofList gray, turn⟩ = true) : Rules.Position :=
  ⟨⟨CellSet.ofList black, CellSet.ofList gray, turn⟩, h⟩

theorem wle_up {k : Nat} {s : Rules.Position} (h : wle k s = true) : wle (k + 1) s = true := by
  simp [wle, h]

theorem lle_up {k : Nat} {s : Rules.Position} (h : lle k s = true) : lle (k + 1) s = true := by
  simp [lle, h]

theorem wle_add {k : Nat} {s : Rules.Position} (h : wle k s = true) : ∀ n, wle (k + n) s = true
  | 0 => h
  | n + 1 => wle_up (wle_add h n)

theorem lle_add {k : Nat} {s : Rules.Position} (h : lle k s = true) : ∀ n, lle (k + n) s = true
  | 0 => h
  | n + 1 => lle_up (lle_add h n)

theorem wle_to_W {k : Nat} {s : Rules.Position} (le : k ≤ 5) (h : wle k s = true) : W s = true := by
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le le
  unfold W
  rw [eq]
  exact wle_add h n

theorem lle_to_L {k : Nat} {s : Rules.Position} (le : k ≤ 6) (h : lle k s = true) : L s = true := by
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le le
  unfold L
  rw [eq]
  exact lle_add h n

/-- F57의 도착: 모든 수가 즉시 양보: `abe/cfg;G`. -/
def f57Arrival : Rules.Position := pos [a,b,e] [c,f,g] .second (by decide)
theorem f57Arrival_level : lle 1 f57Arrival = true := by decide +kernel

/-- F57: d→a로 위 도착에 들어감: `bde/cfg;B`. -/
def f57 : Rules.Position := pos [b,d,e] [c,f,g] .first (by decide)
theorem f57_level : wle 2 f57 = true := by decide +kernel

/-- BX7: B의 유일한 강제 양보 국면: `beh/dij;B`. -/
def bx7 : Rules.Position := pos [b,e,h] [d,i,j] .first (by decide)
theorem bx7_level : lle 1 bx7 = true := by decide +kernel

/-- BX2: `aeh/cdg;B`. -/
def bx2 : Rules.Position := pos [a,e,h] [c,d,g] .first (by decide)
theorem bx2_level : wle 3 bx2 = true := by decide +kernel

/-- BX3: `aeh/cdj;B`. -/
def bx3 : Rules.Position := pos [a,e,h] [c,d,j] .first (by decide)
theorem bx3_level : wle 3 bx3 = true := by decide +kernel

/-- BX4: `aeh/cgj;B`. -/
def bx4 : Rules.Position := pos [a,e,h] [c,g,j] .first (by decide)
theorem bx4_level : wle 3 bx4 = true := by decide +kernel

/-- BX6: `ceh/aij;B`. -/
def bx6 : Rules.Position := pos [c,e,h] [a,i,j] .first (by decide)
theorem bx6_level : wle 3 bx6 = true := by decide +kernel

/-- BX1: 남는 응수 하나가 F57의 사본으로: `ade/bcj;B`. -/
def bx1 : Rules.Position := pos [a,d,e] [b,c,j] .first (by decide)
theorem bx1_level : wle 4 bx1 = true := by decide +kernel

/-- BX5: 남는 응수 하나가 F57의 사본으로: `beh/cij;B`. -/
def bx5 : Rules.Position := pos [b,e,h] [c,i,j] .first (by decide)
theorem bx5_level : wle 4 bx5 = true := by decide +kernel

/-- S의 깊은 패배 1: `aeh/cfj;B`. -/
def deepLoss1 : Rules.Position := pos [a,e,h] [c,f,j] .first (by decide)
theorem deepLoss1_level : lle 4 deepLoss1 = true := by decide +kernel

/-- S의 깊은 패배 2: `ace/fgj;B`. -/
def deepLoss2 : Rules.Position := pos [a,c,e] [f,g,j] .first (by decide)
theorem deepLoss2_level : lle 4 deepLoss2 = true := by decide +kernel

/-- S의 깊은 패배 3: `afh/deg;B`. -/
def deepLoss3 : Rules.Position := pos [a,f,h] [d,e,g] .first (by decide)
theorem deepLoss3_level : lle 4 deepLoss3 = true := by decide +kernel

/-- S의 깊은 승리: i→h로 깊은 패배 1의 사본에: `aei/cfj;B`. -/
def deepWin : Rules.Position := pos [a,e,i] [c,f,j] .first (by decide)
theorem deepWin_level : wle 5 deepWin = true := by decide +kernel

theorem bx7_lost : ¬ Nonloss Rules.game .first bx7 :=
  StructuralWin.L_not_nonloss bx7 (lle_to_L (by decide) bx7_level)

theorem deepLoss1_lost : ¬ Nonloss Rules.game .first deepLoss1 :=
  StructuralWin.L_not_nonloss deepLoss1 (lle_to_L (by decide) deepLoss1_level)

theorem deepWin_won : ∃ σ : Strategy Rules.game .first, WinWithin σ deepWin 13 :=
  StructuralWin.W_winWithin deepWin (wle_to_W (by decide) deepWin_level)

theorem bx1_won : ∃ σ : Strategy Rules.game .first, WinWithin σ bx1 13 :=
  StructuralWin.W_winWithin bx1 (wle_to_W (by decide) bx1_level)

end Abalone.StructuralNamed
