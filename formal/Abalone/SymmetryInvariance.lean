import Abalone.BoardSymmetry
import Abalone.Distance
import Abalone.RColorNonloss

/-!
# Outcomes and distances are invariant; the 24 distance-12 positions are one orbit

W and L are characterized by finite wins (`W_iff`, `L_iff`), and the exact
distance by wins within a bound (`Distance.optimal_W`, `optimal_L`). Game
symmetries carry finite wins and bounded wins across, so W, L and `dist` are
invariant under the four board symmetries and under the color swap. The decided
positions at distance 12 are then exactly the images of v1.1 12.2's three roots
under the four board symmetries and the color swap: their 24 images are
distinct, each has distance 12 by invariance (no outcome or distance is
recomputed at an image), and `Distance.twelve_count` says there are only 24.
-/

namespace Abalone.SymmetryInvariance
open AbstractGame Abalone.StructuralWin Abalone.StrongSolution Abalone.DistanceCheck Abalone.Distance

/-! ## Outcomes through finite wins -/

theorem nonloss_of_finiteWin {p : Player} {s : Rules.Position}
    (win : FiniteWin Rules.game p s) : Nonloss Rules.game p s :=
  let ⟨σ, w⟩ := win
  ⟨σ, w.1⟩

theorem W_iff (s : Rules.Position) (live : Rules.winner s = none) :
    W s = true ↔ FiniteWin Rules.game s.val.turn s := by
  refine ⟨W_finiteWin s, fun win => ?_⟩
  rcases strong_solution s live with ⟨w, _⟩ | ⟨_, lose⟩ | ⟨_, n1, n2⟩
  · exact w
  · exact absurd (nonloss_of_finiteWin lose) win.not_nonloss_other
  · cases turn : s.val.turn with
    | first => rw [turn] at win; exact absurd n2 win.not_nonloss_other
    | second => rw [turn] at win; exact absurd n1 win.not_nonloss_other

theorem L_iff (s : Rules.Position) (live : Rules.winner s = none) :
    L s = true ↔ FiniteWin Rules.game s.val.turn.other s := by
  refine ⟨L_finiteWin s, fun win => ?_⟩
  have other := win.not_nonloss_other
  rw [Player.other_other] at other
  rcases strong_solution s live with ⟨_, w⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
  · exact absurd (nonloss_of_finiteWin w) other
  · exact l
  · cases turn : s.val.turn with
    | first => rw [turn] at other; exact absurd n1 other
    | second => rw [turn] at other; exact absurd n2 other

/-! ## Invariance under a game symmetry and under the color swap -/

variable (f : Frame4)

theorem live_pos {s : Rules.Position} (live : Rules.winner s = none) :
    Rules.winner (BoardSymmetry.pos f s) = none :=
  ((BoardSymmetry.symmetry f).winner_map s).trans live

theorem W_pos (s : Rules.Position) (live : Rules.winner s = none) :
    W (BoardSymmetry.pos f s) = W s := by
  apply Bool.eq_iff_iff.mpr
  rw [W_iff _ (live_pos f live), W_iff s live]
  exact (BoardSymmetry.symmetry f).finiteWin_iff s.val.turn s

theorem L_pos (s : Rules.Position) (live : Rules.winner s = none) :
    L (BoardSymmetry.pos f s) = L s := by
  apply Bool.eq_iff_iff.mpr
  rw [L_iff _ (live_pos f live), L_iff s live]
  exact (BoardSymmetry.symmetry f).finiteWin_iff s.val.turn.other s

/-- Two tables agree when every budget gives the same answer. -/
theorem nat_eq_of_le_iff {a b : Nat} (h : ∀ n, a ≤ n ↔ b ≤ n) : a = b :=
  Nat.le_antisymm ((h b).mpr (Nat.le_refl b)) ((h a).mp (Nat.le_refl a))

theorem dist_pos (s : Rules.Position) (live : Rules.winner s = none)
    (decided : W s = true ∨ L s = true) : dist (BoardSymmetry.pos f s).val = dist s.val := by
  have live' := live_pos f live
  apply nat_eq_of_le_iff
  intro n
  rcases decided with w | l
  · rw [← optimal_W _ live' ((W_pos f s live).trans w) n, ← optimal_W s live w n]
    exact (BoardSymmetry.symmetry f).exists_winWithin_iff s.val.turn s n
  · rw [← optimal_L _ live' ((L_pos f s live).trans l) n, ← optimal_L s live l n]
    exact (BoardSymmetry.symmetry f).exists_winWithin_iff s.val.turn.other s n

theorem finiteWin_swap_iff (p : Player) (s : Rules.Position) :
    FiniteWin Rules.game p.other (ColorSwap.swap s) ↔ FiniteWin Rules.game p s := by
  constructor
  · rintro ⟨σ, win⟩
    have h : FiniteWin Rules.game p.other.other (ColorSwap.swap (ColorSwap.swap s)) :=
      ⟨RColorNonloss.colors.transfer σ,
        (RColorNonloss.colors.winFrom_transfer_iff σ (ColorSwap.swap s)).mpr win⟩
    simpa only [Player.other_other, ColorSwap.swap_involution] using h
  · rintro ⟨σ, win⟩
    exact ⟨RColorNonloss.colors.transfer σ, (RColorNonloss.colors.winFrom_transfer_iff σ s).mpr win⟩

theorem winWithin_swap_iff (p : Player) (s : Rules.Position) (n : Nat) :
    (∃ σ : Strategy Rules.game p.other, WinWithin σ (ColorSwap.swap s) n) ↔
      ∃ σ : Strategy Rules.game p, WinWithin σ s n := by
  constructor
  · rintro ⟨σ, win⟩
    have h : ∃ τ : Strategy Rules.game p.other.other,
        WinWithin τ (ColorSwap.swap (ColorSwap.swap s)) n :=
      ⟨RColorNonloss.colors.transfer σ,
        (RColorNonloss.colors.winWithin_transfer_iff σ (ColorSwap.swap s) n).mpr win⟩
    rw [Player.other_other, ColorSwap.swap_involution] at h
    exact h
  · rintro ⟨σ, win⟩
    exact ⟨RColorNonloss.colors.transfer σ,
      (RColorNonloss.colors.winWithin_transfer_iff σ s n).mpr win⟩

theorem live_swap {s : Rules.Position} (live : Rules.winner s = none) :
    Rules.winner (ColorSwap.swap s) = none := by
  have h := ColorSwap.swap_winner s
  change Rules.winner (ColorSwap.swap s) = (Rules.winner s).map Player.other at h
  rw [h, live]; rfl

theorem W_swap (s : Rules.Position) (live : Rules.winner s = none) :
    W (ColorSwap.swap s) = W s := by
  apply Bool.eq_iff_iff.mpr
  rw [W_iff _ (live_swap live), W_iff s live]
  exact finiteWin_swap_iff s.val.turn s

theorem L_swap (s : Rules.Position) (live : Rules.winner s = none) :
    L (ColorSwap.swap s) = L s := by
  apply Bool.eq_iff_iff.mpr
  rw [L_iff _ (live_swap live), L_iff s live]
  exact finiteWin_swap_iff s.val.turn.other s

theorem dist_swap (s : Rules.Position) (live : Rules.winner s = none)
    (decided : W s = true ∨ L s = true) : dist (ColorSwap.swap s).val = dist s.val := by
  have live' := live_swap live
  apply nat_eq_of_le_iff
  intro n
  rcases decided with w | l
  · rw [← optimal_W _ live' ((W_swap s live).trans w) n, ← optimal_W s live w n]
    exact winWithin_swap_iff s.val.turn s n
  · rw [← optimal_L _ live' ((L_swap s live).trans l) n, ← optimal_L s live l n]
    exact winWithin_swap_iff s.val.turn.other s n

/-! ## The 24 positions at distance 12 -/

/-- The eight images of a position: four board symmetries, each with and without
the color swap. -/
def images (s : Rules.Position) : List Rules.Position :=
  Frame4.all.flatMap fun f => [BoardSymmetry.pos f s, ColorSwap.swap (BoardSymmetry.pos f s)]

def rootOrbit : List Rules.Position := [root1, root2, root3].flatMap images

def rootBoards : List Board := rootOrbit.map Subtype.val

theorem rootBoards_nodup : rootBoards.Nodup := by decide

theorem rootBoards_length : rootBoards.length = 24 := by decide

/-- Every image keeps liveness, the L outcome and the distance. -/
theorem image_facts {s t : Rules.Position} (live : Rules.winner s = none) (l : L s = true)
    (member : t ∈ images s) :
    Rules.winner t = none ∧ L t = true ∧ dist t.val = dist s.val := by
  simp only [images, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨f, _, rfl | rfl⟩ := member
  · exact ⟨live_pos f live, (L_pos f s live).trans l, dist_pos f s live (Or.inr l)⟩
  · have live' := live_pos f live
    have l' := (L_pos f s live).trans l
    exact ⟨live_swap live', (L_swap _ live').trans l',
      (dist_swap _ live' (Or.inr l')).trans (dist_pos f s live (Or.inr l))⟩

theorem isL_val (t : Rules.Position) (live : Rules.winner t = none) : isL t.val = L t := by
  have board := Rules.live_of_no_winner t live
  unfold isL
  split
  · rfl
  · contradiction

theorem orbit_facts {t : Rules.Position} (member : t ∈ rootOrbit) :
    Rules.winner t = none ∧ decidedTwelve t.val = true := by
  simp only [rootOrbit, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨r, hr, image⟩ := member
  have root : Rules.winner r = none ∧ L r = true ∧ dist r.val = 12 := by
    rcases hr with rfl | rfl | rfl
    · exact ⟨by decide, roots_lost.1, roots_twelve.1⟩
    · exact ⟨by decide, roots_lost.2.1, roots_twelve.2.1⟩
    · exact ⟨by decide, roots_lost.2.2, roots_twelve.2.2⟩
  obtain ⟨live, l, d⟩ := image_facts root.1 root.2.1 image
  refine ⟨live, ?_⟩
  simp only [decidedTwelve, isL_val t live, l, Bool.or_true, Bool.true_and, beq_iff_eq]
  exact d.trans root.2.2

/-- Among all 8,400 live boards, distance 12 (with a decided outcome) holds
exactly on the 24 images of the three roots. -/
theorem twelve_iff_orbit (b : Board) (member : b ∈ allBoards) :
    decidedTwelve b = true ↔ b ∈ rootBoards := by
  have sub : rootBoards ⊆ allBoards.filter decidedTwelve := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨live, twelve⟩ := orbit_facts ht
    exact List.mem_filter.mpr ⟨allBoards_cover t live, twelve⟩
  constructor
  · intro twelve
    -- Pigeonhole: one more board would give 25 distinct boards among 24.
    apply Classical.byContradiction
    intro outside
    have distinct : (b :: rootBoards).Nodup := List.nodup_cons.mpr ⟨outside, rootBoards_nodup⟩
    have sub' : b :: rootBoards ⊆ allBoards.filter decidedTwelve := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_filter.mpr ⟨member, twelve⟩
      · exact sub hx
    have bound := List.Nodup.length_le_of_subset distinct sub'
    rw [twelve_count, List.length_cons, rootBoards_length] at bound
    omega
  · intro hx
    exact (List.mem_filter.mp (sub hx)).2

/-- The same statement for live positions. -/
theorem twelve_iff_orbit_pos (s : Rules.Position) (live : Rules.winner s = none) :
    ((W s = true ∨ L s = true) ∧ dist s.val = 12) ↔ s ∈ rootOrbit := by
  have key := twelve_iff_orbit s.val (allBoards_cover s live)
  have isW_val : isW s.val = W s := by
    have board := Rules.live_of_no_winner s live
    unfold isW
    split
    · rfl
    · contradiction
  simp only [decidedTwelve, isW_val, isL_val s live, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at key
  rw [key]
  constructor
  · intro hb
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp hb
    exact (Subtype.ext eq : t = s) ▸ ht
  · intro hs
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

end Abalone.SymmetryInvariance
