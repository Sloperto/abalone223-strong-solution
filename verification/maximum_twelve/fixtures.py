"""Concrete fixtures for the theorem that the longest forced win takes 12 plies.

Each entry is (expected exit code, complete Lean source, diagnostic substring).
Negative entries are genuinely false claims: a `decide` rejection must be the
verdict "proved that the proposition ... is false", and a stronger bound than the
theorems give must fail to typecheck. A kernel decision of the search that does not evaluate
to true is reported as `(kernel) application type mismatch` of `id (Eq.refl true)`; the positive
`search_negations` checks that the claims behind these rejections evaluate to `false`.
"""

PREFIX = """import Abalone.MaximumTwelve
open AbstractGame Abalone Abalone.Cell10 Abalone.LevelCheck Abalone.MaximumTwelve
set_option maxRecDepth 100000
def bef := StructuralNamed.pos [b,e,f] [a,c,i] .first (by decide)
"""

POSITIVES = {
    'least_bound_is_twelve': (0, PREFIX + """
example : AllWinsWithin 12 ∧ ∀ n, AllWinsWithin n → 12 ≤ n := maximum_twelve
example : ¬ AllWinsWithin 11 := fun h => absurd (twelve_needed h) (by decide)
""", None),
    'three_roots_exact': (0, PREFIX + """
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ root3 11 :=
  (root_exact root3 (Or.inr (Or.inr rfl))).2
""", None),
    'agrees_with_the_distance_table': (0, """import Abalone.MaximumTwelve
import Abalone.Distance
open AbstractGame Abalone Abalone.MaximumTwelve Abalone.StructuralWin
example : MaximumTwelve.root1 = Distance.root1 := rfl
example : MaximumTwelve.root2 = Distance.root2 := rfl
example : MaximumTwelve.root3 = Distance.root3 := rfl
example (s : Rules.Position) (live : Rules.winner s = none) (l : L s = true) (fw : FiniteWin Rules.game s.val.turn.other s) :
    DistanceCheck.dist s.val ≤ 12 :=
  (Distance.optimal_L s live l 12).mp (all_wins_within_twelve s _ live fw)
""", None),
}

NEGATIVES = {
    'root_claimed_not_lost': (1, PREFIX + """
example : (llev root1).isSome = false := by decide +kernel
""", 'proved that the proposition'),
    'root_claimed_won_by_mover': (1, PREFIX + """
example : (wlev root2).isSome = true := by decide +kernel
""", 'proved that the proposition'),
    'black_win_claimed_lost': (1, PREFIX + """
example : (llev bef).isSome = true := by decide +kernel
""", 'proved that the proposition'),
    'eleven_claimed_enough': (1, PREFIX + """
example : AllWinsWithin 11 := all_wins_within_twelve
""", 'mismatch'),
    'thirteen_claimed_needed': (1, PREFIX + """
example {n : Nat} (bound : AllWinsWithin n) : 13 ≤ n := twelve_needed bound
""", 'mismatch'),
}

# A kernel decision that does not evaluate to true.
KERNEL_FALSE = '(kernel) application type mismatch\n  id (eq.refl true)'

SEARCH = """import Abalone.MaximumTwelve
open AbstractGame Abalone Abalone.Cell10 Abalone.UpperSearch
set_option maxRecDepth 100000
"""

# The search's successors with one move combo dropped (combo 1 applies in row abc), or with every push removed.
SEARCH_VARIANTS = SEARCH + """
def fsuccWith (cs : List Combo) (x : Board) : Nat × Bool :=
  let i := idx x
  cs.foldl (fun (acc : Nat × Bool) c =>
    if bitAt c.A i then
      (if c.ej then (acc.1, true)
       else if 0 ≤ (i : Int) + c.δ then (acc.1 ||| (1 <<< ((i : Int) + c.δ).toNat), acc.2) else acc)
    else acc) (0, false)
def agreeWith (cs : List Combo) (bl : CellSet) : Bool :=
  (boardsOf bl).all fun x => if h : Rules.liveBoard x = true then spec (posOf x h) == fsuccWith cs x else true
def combosNoPush (tu : Nat) : List Combo :=
  let own := if tu = 0 then 1 else 2
  let wOwn : Int := if tu = 0 then 1 else 2
  let flip : Int := if tu = 0 then 59049 else -59049
  tpls.map fun t => ⟨prodMask (plainDigits own t) tu, wOwn * ((spread t.d : Int) - spread t.g) + flip, false⟩
def noPush : List Combo :=
  let mv := combosNoPush 0 ++ combosNoPush 1
  let none := ALL ^^^ (ALL &&& mv.foldl (fun m c => m ||| c.A) 0)
  mv ++ [⟨none &&& TURN0, 59049, false⟩, ⟨none &&& (TURN0 <<< 59049), -59049, false⟩]
"""

POSITIVES.update({
    'search_negations': (0, SEARCH_VARIANTS + """
example : (masks 12 == masks 11) = false := by decide +kernel
example : ((masks 10).1 == (masks 11).1) = false := by decide +kernel
example : (masks 11).2.testBit (idx MaximumTwelve.root1.val) = false := by decide +kernel
example : agreeWith (combos.eraseIdx 1) (CellSet.ofList [a,b,c]) = false := by decide +kernel
example : agreeWith noPush (CellSet.ofList [a,b,c]) = false := by decide +kernel
""", None),
    'search_layers': (0, SEARCH + """
example : masks 13 = masks 12 := fixed
example : (masks 11).1 = (masks 12).1 := by decide +kernel
example : AllWinsWithin 12 := MaximumTwelve.all_wins_within_twelve
theorem r1 : (masks 11).2.testBit (idx MaximumTwelve.root1.val) = false := by decide +kernel
example : ¬ ∃ σ : Strategy Rules.game .second, WinWithin σ MaximumTwelve.root1 11 := fun w => by
  have h := mask_of_loss (n := 11) MaximumTwelve.root1 (by decide) w
  unfold has at h
  rw [r1] at h
  exact absurd h (by decide)
""".replace('AllWinsWithin 12', 'MaximumTwelve.AllWinsWithin 12'), None),
})

NEGATIVES.update({
    'search_fixed_at_eleven': (1, SEARCH + """
example : masks 12 = masks 11 := by decide +kernel
""", KERNEL_FALSE),
    'search_wins_within_ten': (1, SEARCH + """
example : (masks 10).1 = (masks 11).1 := by decide +kernel
""", KERNEL_FALSE),
    'search_root_lost_within_eleven': (1, SEARCH + """
example : (masks 11).2.testBit (idx MaximumTwelve.root1.val) = true := by decide +kernel
""", KERNEL_FALSE),
    'search_without_live_mask': (1, SEARCH + """
def masksRaw : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => let p := masksRaw n; (winNext p.2, loseNext p.1)
example : masksRaw 13 = masksRaw 12 := by decide +kernel
""", KERNEL_FALSE),
    'search_combo_dropped': (1, SEARCH_VARIANTS + """
example : agreeWith (combos.eraseIdx 1) (CellSet.ofList [a,b,c]) = true := by decide +kernel
""", KERNEL_FALSE),
    'search_without_pushes': (1, SEARCH_VARIANTS + """
example : agreeWith noPush (CellSet.ofList [a,b,c]) = true := by decide +kernel
""", KERNEL_FALSE),
})

SOLUTION = """import Abalone.SearchSolution
open AbstractGame Abalone Abalone.Cell10 Abalone.UpperSearch Abalone.SearchSolution
set_option maxRecDepth 100000
def twelveOnly : Nat := (masks 12).2 &&& (ALL ^^^ (masks 11).2)
"""

POSITIVES.update({
    'solution_statements': (0, SOLUTION + """
example : MaximumTwelve.AllWinsWithin 12 ∧ ∀ n, MaximumTwelve.AllWinsWithin n → 12 ≤ n := maximum_twelve_search
example (s : Rules.Position) (live : Rules.winner s = none) :
    (has (masks 12).1 s ∧ Won s.val.turn s 11) ∨ (has (masks 12).2 s ∧ Won s.val.turn.other s 12) ∨
    (¬ has (masks 12).1 s ∧ ¬ has (masks 12).2 s ∧ Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) :=
  classify s live
example : Won .second MaximumTwelve.root3 12 ∧ ¬ Won .second MaximumTwelve.root3 11 :=
  (exactly_twelve MaximumTwelve.root3 (by decide)).2 (by decide)
example : (rootBoards24.filter (·.turn == Player.first)).length = 12 := by decide +kernel
example (s : Rules.Position) (live : Rules.winner s = none) :
    ¬ (Won s.val.turn s 12 ∧ ¬ Won s.val.turn s 11) := fun h =>
  Player.other_ne _ ((exactly_twelve_any s _ live).1 h).1.symm
example (s : Rules.Position) (live : Rules.winner s = none) :
    StructuralWin.W s = true ↔ has (masks 12).1 s := W_iff s live
""", None),
    'solution_negations': (0, SOLUTION + """
example : (twelveOnly == boardsMask (rootBoards24.drop 8)) = false := by decide +kernel
example : (twelveOnly == boardsMask (rootBoards24.filter (·.turn == Player.first))) = false := by decide +kernel
example : ((masks 12).1 &&& (ALL ^^^ (masks 11).1) != 0) = false := by decide +kernel
""", None),
})

NEGATIVES.update({
    'solution_twelve_without_first_root': (1, SOLUTION + """
example : twelveOnly = boardsMask (rootBoards24.drop 8) := by decide +kernel
""", KERNEL_FALSE),
    'solution_twelve_without_color_swap': (1, SOLUTION + """
example : twelveOnly = boardsMask (rootBoards24.filter (·.turn == Player.first)) := by decide +kernel
""", KERNEL_FALSE),
    'solution_win_needs_twelve': (1, SOLUTION + """
example : ((masks 12).1 &&& (ALL ^^^ (masks 11).1) != 0) = true := by decide +kernel
""", KERNEL_FALSE),
    'solution_mover_needs_twelve': (1, SOLUTION + """
example (s : Rules.Position) (live : Rules.winner s = none) :
    (Won s.val.turn s 12 ∧ ¬ Won s.val.turn s 11) ↔ s.val ∈ rootBoards24 := exactly_twelve s live
""", 'mismatch'),
})

FIXTURES = {**POSITIVES, **NEGATIVES}
