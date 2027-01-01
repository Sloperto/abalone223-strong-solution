import Abalone.MaximumTwelve

/-!
# The strong solution and the distance-12 positions, by the search

`UpperSearch` computes, from the rules alone, the boards where the side to move wins or loses
within `n` plies, and its layers are fixed after 12 plies. This module reads off from that fixed
point what the level and distance certificates used to give:

* Every live position is a win of the side to move within 11 plies, a loss within 12, or a draw
  (`classify`; the three cases exclude each other, `classify_exclusive`); wins never need the
  twelfth ply (`wins_eleven`, `win_eleven`).
* The search agrees with the structural lists of the strong solution: `W s` iff the search's win
  bit, `L s` iff its loss bit (`W_iff`, `L_iff`; these two use `StrongSolution.strong_solution`
  for the comparison, the rest of the module does not).
* The three roots are not lost within 11 plies (`no_eleven`), so the whole maximum-twelve theorem
  follows from the search alone (`maximum_twelve_search`), without `LowerDodge` (by the
  constants it reaches; through imports `LowerDodge` is still loaded).
* The positions whose winner needs exactly 12 plies are exactly the 24 images of the three roots
  under the four frames and the color exchange (`exactly_twelve`, `roots24`).
-/

set_option linter.constructorNameAsVariable false

namespace Abalone.SearchSolution
open AbstractGame Abalone Abalone.Cell10 Abalone.UpperSearch

/-! ## Wins never need the twelfth ply -/

set_option maxRecDepth 100000 in
theorem wins_eleven : (masks 11).1 = (masks 12).1 := by decide +kernel

theorem win_eleven (s : Rules.Position) (live : Rules.winner s = none) (w : Won s.val.turn s 12) :
    Won s.val.turn s 11 := by
  have h := (complete agree 12 _ s live w).1 rfl
  unfold has at h
  rw [← wins_eleven] at h
  exact (sound agree 11 s live).1 h

/-! ## Win, loss or draw -/

theorem classify (s : Rules.Position) (live : Rules.winner s = none) :
    (has (masks 12).1 s ∧ Won s.val.turn s 11) ∨
    (has (masks 12).2 s ∧ Won s.val.turn.other s 12) ∨
    (¬ has (masks 12).1 s ∧ ¬ has (masks 12).2 s ∧
      Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) := by
  by_cases hs : has (masks 12).1 s
  · refine Or.inl ⟨hs, ?_⟩
    have h : has (masks 11).1 s := by unfold has; rw [wins_eleven]; exact hs
    exact (sound agree 11 s live).1 h
  · by_cases ht : has (masks 12).2 s
    · exact Or.inr (Or.inl ⟨ht, (sound agree 12 s live).2 ht⟩)
    · refine Or.inr (Or.inr ⟨hs, ht, ?_⟩)
      exact DrawClosure.both_nonloss (boundary agree fixed) (keep agree fixed) (s_nonloss agree)
        ⟨live, fun h => hs h.2, fun h => ht h.2⟩

theorem finite_of_won {p : Player} {s : Rules.Position} {n : Nat} (w : Won p s n) :
    FiniteWin Rules.game p s :=
  let ⟨σ, win⟩ := w
  ⟨σ, win.winFrom⟩

theorem not_both {p : Player} {s : Rules.Position} (h1 : FiniteWin Rules.game p s)
    (h2 : FiniteWin Rules.game p.other s) : False :=
  Player.other_ne p (MaximumTwelve.winner_unique h1 h2).symm

theorem not_draw {p : Player} {s : Rules.Position} (h : FiniteWin Rules.game p s)
    (n1 : Nonloss Rules.game .first s) (n2 : Nonloss Rules.game .second s) : False := by
  cases p
  · exact h.not_nonloss_other n2
  · exact h.not_nonloss_other n1

/-- The three cases of `classify` exclude each other. -/
theorem classify_exclusive (s : Rules.Position) (live : Rules.winner s = none) :
    ¬ (has (masks 12).1 s ∧ has (masks 12).2 s) ∧
    (has (masks 12).1 s ∨ has (masks 12).2 s →
      ¬ (Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s)) := by
  refine ⟨fun ⟨hs, ht⟩ => not_both (finite_of_won ((sound agree 12 s live).1 hs))
    (finite_of_won ((sound agree 12 s live).2 ht)), fun h ⟨n1, n2⟩ => ?_⟩
  rcases h with hs | ht
  · exact not_draw (finite_of_won ((sound agree 12 s live).1 hs)) n1 n2
  · exact not_draw (finite_of_won ((sound agree 12 s live).2 ht)) n1 n2

/-! ## The search agrees with the strong solution -/

theorem W_iff (s : Rules.Position) (live : Rules.winner s = none) :
    StructuralWin.W s = true ↔ has (masks 12).1 s := by
  constructor
  · intro w
    rcases StrongSolution.strong_solution s live with ⟨_, fw⟩ | ⟨l, _⟩ | ⟨⟨_, nw, _⟩, _⟩
    · rcases classify s live with ⟨hs, _⟩ | ⟨_, lw⟩ | ⟨_, _, n1, n2⟩
      · exact hs
      · exact (not_both fw (finite_of_won lw)).elim
      · exact (not_draw fw n1 n2).elim
    · exact absurd ⟨w, l⟩ (StrongSolution.exclusive s)
    · exact absurd w nw
  · intro hs
    have fw := finite_of_won ((sound agree 12 s live).1 hs)
    rcases StrongSolution.strong_solution s live with ⟨w, _⟩ | ⟨_, lw⟩ | ⟨_, n1, n2⟩
    · exact w
    · exact (not_both fw lw).elim
    · exact (not_draw fw n1 n2).elim

theorem L_iff (s : Rules.Position) (live : Rules.winner s = none) :
    StructuralWin.L s = true ↔ has (masks 12).2 s := by
  constructor
  · intro l
    rcases StrongSolution.strong_solution s live with ⟨w, _⟩ | ⟨_, fw⟩ | ⟨⟨_, _, nl⟩, _⟩
    · exact absurd ⟨w, l⟩ (StrongSolution.exclusive s)
    · rcases classify s live with ⟨_, ww⟩ | ⟨ht, _⟩ | ⟨_, _, n1, n2⟩
      · have := not_both (finite_of_won ww) fw
        exact this.elim
      · exact ht
      · exact (not_draw fw n1 n2).elim
    · exact absurd l nl
  · intro ht
    have fw := finite_of_won ((sound agree 12 s live).2 ht)
    rcases StrongSolution.strong_solution s live with ⟨_, ww⟩ | ⟨l, _⟩ | ⟨_, n1, n2⟩
    · exact (not_both ww fw).elim
    · exact l
    · exact (not_draw fw n1 n2).elim

/-! ## The lower bound by the search -/

set_option maxRecDepth 100000 in
theorem roots_not_eleven :
    (masks 11).2.testBit (idx MaximumTwelve.root1.val) = false ∧
    (masks 11).2.testBit (idx MaximumTwelve.root2.val) = false ∧
    (masks 11).2.testBit (idx MaximumTwelve.root3.val) = false := by decide +kernel

theorem no_eleven (s : Rules.Position)
    (h : s = MaximumTwelve.root1 ∨ s = MaximumTwelve.root2 ∨ s = MaximumTwelve.root3) :
    ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ s 11 := by
  intro w
  have live : Rules.winner s = none := by rcases h with rfl | rfl | rfl <;> decide
  have turn : s.val.turn = .first := by rcases h with rfl | rfl | rfl <;> rfl
  have m := mask_of_loss (n := 11) s live (by rw [turn]; exact w)
  unfold has at m
  rcases h with rfl | rfl | rfl
  · rw [roots_not_eleven.1] at m; exact absurd m (by decide)
  · rw [roots_not_eleven.2.1] at m; exact absurd m (by decide)
  · rw [roots_not_eleven.2.2] at m; exact absurd m (by decide)

/-- The maximum-twelve theorem from the search alone (by constants, no `LowerDodge`). -/
theorem maximum_twelve_search :
    MaximumTwelve.AllWinsWithin 12 ∧ ∀ n, MaximumTwelve.AllWinsWithin n → 12 ≤ n := by
  refine ⟨MaximumTwelve.all_wins_within_twelve, fun n bound => ?_⟩
  obtain ⟨σ, win⟩ := loss_of_mask MaximumTwelve.root1 (by decide) MaximumTwelve.root1_lost
  refine Nat.le_of_not_lt fun lt => no_eleven MaximumTwelve.root1 (Or.inl rfl) ?_
  exact exists_winWithin_weaken (bound MaximumTwelve.root1 .second (by decide) ⟨σ, win.winFrom⟩) (by omega)

/-! ## The index is injective on disjoint boards -/

def dg (x : Board) (c : Cell10) : Nat := b2n (x.black.has c) + 2 * b2n (x.gray.has c)

private theorem b2n_and1 (b : Bool) (hi : Nat) : (b2n b + 2 * hi) &&& 1 = b2n b := by
  rw [Nat.and_one_is_mod]
  cases b <;> simp [b2n] <;> omega

private theorem b2n_shr1 (b : Bool) (hi : Nat) : (b2n b + 2 * hi) >>> 1 = hi := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, show 1 + i = i + 1 from Nat.add_comm 1 i, Nat.testBit_succ]
  congr 1
  cases b <;> simp [b2n] <;> omega

private theorem shr_succ (m k : Nat) : m >>> (k + 1) = (m >>> k) >>> 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  congr 1
  omega

theorem spread_code (s : CellSet) : spread (code s) =
    b2n s.a + 3 * b2n s.b + 9 * b2n s.c + 27 * b2n s.d + 81 * b2n s.e + 243 * b2n s.f +
      729 * b2n s.g + 2187 * b2n s.h + 6561 * b2n s.i + 19683 * b2n s.j := by
  have h0 : code s = b2n s.a + 2 * (b2n s.b + 2 * (b2n s.c + 2 * (b2n s.d + 2 * (b2n s.e +
      2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j)))))))) := by
    unfold code; omega
  have h1 : code s >>> 1 = b2n s.b + 2 * (b2n s.c + 2 * (b2n s.d + 2 * (b2n s.e +
      2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j))))))) := by
    rw [h0, b2n_shr1]
  have h2 : code s >>> 2 = b2n s.c + 2 * (b2n s.d + 2 * (b2n s.e +
      2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j)))))) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, shr_succ, h1, b2n_shr1]
  have h3 : code s >>> 3 = b2n s.d + 2 * (b2n s.e +
      2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j))))) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, shr_succ, h2, b2n_shr1]
  have h4 : code s >>> 4 = b2n s.e +
      2 * (b2n s.f + 2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j)))) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, shr_succ, h3, b2n_shr1]
  have h5 : code s >>> 5 = b2n s.f +
      2 * (b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j))) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, shr_succ, h4, b2n_shr1]
  have h6 : code s >>> 6 = b2n s.g + 2 * (b2n s.h + 2 * (b2n s.i + 2 * b2n s.j)) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, shr_succ, h5, b2n_shr1]
  have h7 : code s >>> 7 = b2n s.h + 2 * (b2n s.i + 2 * b2n s.j) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, shr_succ, h6, b2n_shr1]
  have h8 : code s >>> 8 = b2n s.i + 2 * b2n s.j := by
    rw [show (8 : Nat) = 7 + 1 from rfl, shr_succ, h7, b2n_shr1]
  have h9 : code s >>> 9 = b2n s.j := by
    rw [show (9 : Nat) = 8 + 1 from rfl, shr_succ, h8, b2n_shr1]
  have hj : b2n s.j &&& 1 = b2n s.j := by cases s.j <;> decide
  unfold spread
  rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [b2n_and1, hj]

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem tn_le (p : Player) : tn p ≤ 1 := by cases p <;> decide

theorem idx_eq (x : Board) : idx x = dg x .a + 3 * dg x .b + 9 * dg x .c + 27 * dg x .d + 81 * dg x .e +
    243 * dg x .f + 729 * dg x .g + 2187 * dg x .h + 6561 * dg x .i + 19683 * dg x .j + 59049 * tn x.turn := by
  simp only [idx, key, spread_code, dg, CellSet.has]
  omega

theorem disj_at {x : Board} (d : Rules.disjoint x = true) (c : Cell10) :
    !(x.black.has c && x.gray.has c) = true := by
  simp only [Rules.disjoint, List.all_eq_true] at d
  exact d c (by cases c <;> decide)

theorem dg_le (x : Board) (c : Cell10) (disj : Rules.disjoint x = true) : dg x c ≤ 2 := by
  have h := disj_at disj c
  unfold dg
  revert h
  cases x.black.has c <;> cases x.gray.has c <;> decide

theorem dg_inj {x y : Board} {c : Cell10} (dx : Rules.disjoint x = true) (dy : Rules.disjoint y = true)
    (h : dg x c = dg y c) : x.black.has c = y.black.has c ∧ x.gray.has c = y.gray.has c := by
  have hx := disj_at dx c
  have hy := disj_at dy c
  unfold dg at h
  revert hx hy h
  cases x.black.has c <;> cases x.gray.has c <;> cases y.black.has c <;> cases y.gray.has c <;> decide

theorem cellSet_ext {s t : CellSet} (h : ∀ c, s.has c = t.has c) : s = t := by
  rcases s with ⟨a, b, c, d, e, f, g, h1, i, j⟩
  rcases t with ⟨a', b', c', d', e', f', g', h2, i', j'⟩
  have e1 := h .a; have e2 := h .b; have e3 := h .c; have e4 := h .d; have e5 := h .e
  have e6 := h .f; have e7 := h .g; have e8 := h .h; have e9 := h .i; have e10 := h .j
  simp only [CellSet.has] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rfl

theorem tn_inj {p q : Player} (h : tn p = tn q) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp [tn] at h)

theorem idx_inj {x y : Board} (dx : Rules.disjoint x = true) (dy : Rules.disjoint y = true)
    (h : idx x = idx y) : x = y := by
  rw [idx_eq, idx_eq] at h
  have := dg_le x .a dx; have := dg_le x .b dx; have := dg_le x .c dx; have := dg_le x .d dx
  have := dg_le x .e dx; have := dg_le x .f dx; have := dg_le x .g dx; have := dg_le x .h dx
  have := dg_le x .i dx; have := dg_le x .j dx
  have := dg_le y .a dy; have := dg_le y .b dy; have := dg_le y .c dy; have := dg_le y .d dy
  have := dg_le y .e dy; have := dg_le y .f dy; have := dg_le y .g dy; have := dg_le y .h dy
  have := dg_le y .i dy; have := dg_le y .j dy
  have := tn_le x.turn; have := tn_le y.turn
  have da : dg x .a = dg y .a := by omega
  have db : dg x .b = dg y .b := by omega
  have dc : dg x .c = dg y .c := by omega
  have dd : dg x .d = dg y .d := by omega
  have de : dg x .e = dg y .e := by omega
  have df : dg x .f = dg y .f := by omega
  have dgg : dg x .g = dg y .g := by omega
  have dh : dg x .h = dg y .h := by omega
  have di : dg x .i = dg y .i := by omega
  have dj : dg x .j = dg y .j := by omega
  have dt : tn x.turn = tn y.turn := by omega
  have cell : ∀ c, x.black.has c = y.black.has c ∧ x.gray.has c = y.gray.has c := by
    intro c
    cases c
    · exact dg_inj dx dy da
    · exact dg_inj dx dy db
    · exact dg_inj dx dy dc
    · exact dg_inj dx dy dd
    · exact dg_inj dx dy de
    · exact dg_inj dx dy df
    · exact dg_inj dx dy dgg
    · exact dg_inj dx dy dh
    · exact dg_inj dx dy di
    · exact dg_inj dx dy dj
  rcases x with ⟨xb, xg, xt⟩
  rcases y with ⟨yb, yg, yt⟩
  have eb : xb = yb := cellSet_ext fun c => (cell c).1
  have eg : xg = yg := cellSet_ext fun c => (cell c).2
  have et : xt = yt := tn_inj dt
  subst eb eg et
  rfl

theorem valid_disjoint (s : Rules.Position) : Rules.disjoint s.val = true := by
  have v := s.2
  simp only [Rules.validBoard, Rules.liveBoard, Bool.or_eq_true, Bool.and_eq_true] at v
  rcases v with ⟨⟨d, _⟩, _⟩ | ⟨d, _⟩
  · exact d
  · exact d

theorem live_disjoint {x : Board} (h : Rules.liveBoard x = true) : Rules.disjoint x = true := by
  simp only [Rules.liveBoard, Bool.and_eq_true] at h
  exact h.1.1

/-! ## The positions that need exactly 12 plies -/

/-- The three roots under the four frames, each with and without the color exchange. -/
def rootBoards24 : List Board :=
  [MaximumTwelve.root1.val, MaximumTwelve.root2.val, MaximumTwelve.root3.val].flatMap fun r =>
    Frame4.all.flatMap fun f => [Abalone.transform f r, Board.swapColors (Abalone.transform f r)]

def boardsMask (L : List Board) : Nat := L.foldl (fun m x => m ||| (1 <<< idx x)) 0

set_option maxRecDepth 100000 in
/-- The boards lost within 12 plies but not within 11 are exactly the 24 images. -/
theorem twelve_mask : (masks 12).2 &&& (ALL ^^^ (masks 11).2) = boardsMask rootBoards24 := by
  decide +kernel

theorem roots24 : rootBoards24.length = 24 ∧ rootBoards24.Nodup ∧
    rootBoards24.all Rules.liveBoard = true := by decide +kernel

theorem fold_bit (i : Nat) : ∀ (L : List Board) (m : Nat),
    (L.foldl (fun m x => m ||| (1 <<< idx x)) m).testBit i = true ↔
      m.testBit i = true ∨ ∃ x ∈ L, idx x = i
  | [], m => by simp
  | x :: L, m => by
    rw [List.foldl_cons, fold_bit i L, Nat.testBit_or, testBit_bit, ex_cons]
    cases m.testBit i <;> cases h : (idx x == i) <;> simp_all

theorem mask_bit (i : Nat) : (boardsMask rootBoards24).testBit i = true ↔ ∃ x ∈ rootBoards24, idx x = i := by
  unfold boardsMask
  rw [fold_bit]
  simp

theorem all_bit (s : Rules.Position) (live : Rules.winner s = none) : ALL.testBit (idx s.val) = true :=
  (agree s live).2.2.1

/-- A live position is won by the opponent of the side to move in 12 plies and not in 11 exactly
when it is one of the 24 images of the three roots. -/
theorem exactly_twelve (s : Rules.Position) (live : Rules.winner s = none) :
    (Won s.val.turn.other s 12 ∧ ¬ Won s.val.turn.other s 11) ↔ s.val ∈ rootBoards24 := by
  have key : ((masks 12).2 &&& (ALL ^^^ (masks 11).2)).testBit (idx s.val) = true ↔
      has (masks 12).2 s ∧ ¬ has (masks 11).2 s := by
    rw [Nat.testBit_and, Nat.testBit_xor, all_bit s live]
    unfold has
    cases (masks 12).2.testBit (idx s.val) <;> cases (masks 11).2.testBit (idx s.val) <;> simp
  rw [twelve_mask, mask_bit] at key
  constructor
  · rintro ⟨w12, n11⟩
    have h : has (masks 12).2 s ∧ ¬ has (masks 11).2 s :=
      ⟨mask_of_loss s live w12, fun h => n11 (loss_of_mask s live h)⟩
    obtain ⟨x, mem, ix⟩ := key.2 h
    have lx : Rules.liveBoard x = true := List.all_eq_true.1 roots24.2.2 x mem
    have := idx_inj (live_disjoint lx) (valid_disjoint s) ix
    exact this ▸ mem
  · intro mem
    obtain ⟨h12, n11⟩ := key.1 ⟨s.val, mem, rfl⟩
    exact ⟨loss_of_mask s live h12, fun w => n11 (mask_of_loss s live w)⟩

/-- Wins of the side to move never need 12 plies, so no live position has a winner that needs
more than 11 plies except the 24 images, where the loser is to move. -/
theorem exactly_twelve_any (s : Rules.Position) (p : Player) (live : Rules.winner s = none) :
    (Won p s 12 ∧ ¬ Won p s 11) ↔ p = s.val.turn.other ∧ s.val ∈ rootBoards24 := by
  by_cases hp : p = s.val.turn
  · subst hp
    refine ⟨fun ⟨w, n⟩ => absurd (win_eleven s live w) n, fun ⟨he, _⟩ => ?_⟩
    exact absurd he.symm (Player.other_ne _)
  · have hpe : p = s.val.turn.other := by
      cases p <;> cases h : s.val.turn <;> simp_all <;> rfl
    subst hpe
    rw [exactly_twelve s live]
    simp

end Abalone.SearchSolution
