"""Concrete fixtures for the class budgets.

Each entry is (expected exit code, complete Lean source, diagnostic substring).
Negative entries are genuinely false claims: a `decide` rejection must be the
verdict "proved that the proposition ... is false". A kernel decision on the search masks that
does not evaluate to true is reported as `(kernel) application type mismatch` of
`id (Eq.refl true)`; the positive `the_rest_tables` evaluates those two claims to `false`.
"""

PREFIX = """import Abalone.StructuralClassBridge
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralClasses
open Abalone.StructuralArgument (onLive conceded noCenterSet preCheck)
open Abalone.StructuralDNB (drawsB candidatesB guards)
open Abalone.StructuralEDirect (kE held outerTriples)
open Abalone.StructuralDNS (keeps splitTriples)
open Abalone.StructuralSCurrent (lCheck lRow)
set_option maxRecDepth 100000
"""

PROSE_PREFIX = """import Abalone.StructuralProse
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralArgument (onLive)
open Abalone.StructuralProse
set_option maxRecDepth 100000
"""

PROSE_DEFS = """
def pairsWithout (k : Nat) : List (Board × Board) :=
  (dnsRows.eraseIdx k).flatMap fun r => Frame4.all.flatMap fun fr => [false, true].map fun sw =>
    (img fr sw r.pred, img fr sw r.arr)
"""

BOARDS = """
def t1 : Board := board [a,b,h] [d,e,g] .first
/-- A candidate of section 4 of the structural W/L chapter: neither side loses. -/
def drawn : Board := board [a,d,e] [b,c,g] .first
def drawnS : Board := board [a,b,e] [c,d,f] .second
def drawnN : Board := board [a,b,c] [d,e,g] .first
def drawnE : Board := board [a,b,d] [c,g,h] .second
"""

POSITIVES = {
    'same_statements_as_the_scanning_proofs': (0, PREFIX + """
example : @StructuralClassBridge.a_win = @StructuralChapter.a_win := rfl
example : @StructuralClassBridge.a_loss = @StructuralChapter.a_loss := rfl
example : @StructuralClassBridge.b_loss = @StructuralChapter.b_loss := rfl
example : @StructuralClassBridge.ordinary_win = @StructuralChapter.ordinary_win := rfl
example : @StructuralClassBridge.ordinary_route = @StructuralChapter.ordinary_route := rfl
example : @StructuralClassBridge.s_win = @StructuralChapter.s_win := rfl
example : @StructuralClassBridge.s_loss = @StructuralChapter.s_loss := rfl
example : @StructuralClassBridge.n_win = @StructuralChapter.n_win := rfl
example : @StructuralClassBridge.n_loss = @StructuralChapter.n_loss := rfl
example : @StructuralClassBridge.e_win = @StructuralChapter.e_win := rfl
example : @StructuralClassBridge.e_loss = @StructuralChapter.e_loss := rfl
example : @StructuralClassBridge.dbg_W = @StructuralChapter.dbg_W := rfl
example : @StructuralClassBridge.dbg_L = @StructuralChapter.dbg_L := rfl
example : @StructuralClasses.n_deep_orbit = @StructuralChapter.n_deep_orbit := rfl
example : @StructuralClasses.n_loss_avoids_deep = @StructuralChapter.n_loss_avoids_deep := rfl
example : @StructuralClasses.n_x_orbit = @StructuralChapter.n_x_orbit := rfl
example : @StructuralClasses.e_long_orbit = @StructuralChapter.e_long_orbit := rfl
example : @StructuralClasses.kinds_cover = @StructuralChapter.kinds_cover := rfl
""", None),
    'the_layers_agree_with_W_and_L': (0, PREFIX + """
example (s : Rules.Position) (live : Rules.winner s = none) : sWin s = StructuralWin.W s :=
  StructuralClassBridge.sWin_iff s live
example (s : Rules.Position) (live : Rules.winner s = none) : sLoss s = StructuralWin.L s :=
  StructuralClassBridge.sLoss_iff s live
""", None),
    'the_named_boards_land_in_their_layers': (0, PREFIX + BOARDS + """
example : onLive lossN t1 = true := by decide +kernel
example : (ebBoards.all (onLive winE)) = true := by decide +kernel
example : onLive lossB bx7 = true := by decide +kernel
example : (deepLosses.all (onLive lossS)) = true := by decide +kernel
example : onLive winS deepWinS = true := by decide +kernel
""", None),
    'the_sixteen_candidates': (0, PREFIX + """
example : candidatesB.length = 16 := by decide
example : (orbits candidatesB).eraseDups.length = 120 := by decide +kernel
example : (orbits drawsB).eraseDups.length = 72 := by decide +kernel
""", None),
    'the_escape_counts': (0, PREFIX + """
def moves (p : Rules.Position → Bool) : Nat :=
  (orbits drawsB).foldl (fun n x => n + onLiveN x) 0
where onLiveN (x : Board) : Nat :=
  if h : Rules.liveBoard x = true then ((Rules.successors (StrongSolution.posOf x h)).filter p).length else 0
-- 512 moves from the 72 copies: 392 allow the opponent C0, the other 120 are sources of R,
-- 16 of them only through the connection C.
example : moves (fun _ => true) = 512 := by decide +kernel
example : moves (fun t => c0 t.val) = 392 := by decide +kernel
example : moves (fun t => !c0 t.val && RSource.protectedSource t.val.turn t.val) = 120 := by decide +kernel
example : moves (fun t => !c0 t.val && !RSource.r0 (Board.normalize t.val.turn t.val)) = 16 := by decide +kernel
""", None),
    'the_e_listing': (0, PREFIX + """
-- Section 1: 56 distinct outer triples; K_E has 48 copies, all live E boards without an exit.
example : outerTriples.length = 56 := by decide
example : outerTriples.eraseDups.length = 56 := by decide +kernel
example : (orbits kE).eraseDups.length = 48 := by decide +kernel
example : (orbits kE).all (fun x => kindE x && Rules.liveBoard x && !RMemory.immediate x) = true := by
  decide +kernel
""", None),
    'the_k_copies_lose_in_the_table': (0, PREFIX + """
example : (orbits kE).all (fun x => isLoss (word x)) = true := by decide +kernel
""", None),
    'the_e_witnesses_are_held': (0, PREFIX + """
-- The witness boards of the E false claims are live E boards without an exit, not copies of K_E,
-- and the real judgement finds a blocking move on each; the EF witness is a live E board with an exit.
def witnesses : List Board := [board [a,b,d] [c,g,h] .second, board [a,b,i] [c,g,h] .second, board [a,b,c] [d,g,h] .first]
example : witnesses.all (fun x => kindE x && Rules.liveBoard x && !RMemory.immediate x &&
    !(orbits kE).contains x && onLive held x) = true := by
  decide +kernel
example : (kindE (board [a,b,g] [c,d,h] .first) && Rules.liveBoard (board [a,b,g] [c,d,h] .first) &&
    RMemory.immediate (board [a,b,g] [c,d,h] .first)) = true := by
  decide +kernel
""", None),
    'the_split_listing': (0, PREFIX + """
-- The 56 black triples with one center, all distinct.
example : splitTriples.length = 56 := by decide
example : splitTriples.eraseDups.length = 56 := by decide +kernel
example : splitTriples.all RMemory.oneCenter = true := by decide +kernel
""", None),
    'the_dn_s_rows': (0, PREFIX + """
-- DN-S's ten rows DS01-DS10: start, arrival, and the reason (0 ejection, 1 safe center, 2 F70).
def dsRows : List (Board × Board × Nat) :=
  [(board [a,e,h] [b,c,f] .second, board [a,e,h] [c,f,j] .first, 0),
   (board [a,e,h] [b,f,j] .second, board [a,e,h] [c,f,j] .first, 2),
   (board [a,e,h] [c,f,g] .second, board [a,e,h] [c,f,j] .first, 1),
   (board [a,e,h] [c,f,i] .second, board [a,e,h] [c,f,j] .first, 2),
   (board [a,e,h] [f,g,j] .second, board [a,e,h] [c,f,j] .first, 1),
   (board [a,e,h] [f,i,j] .second, board [a,e,h] [c,f,j] .first, 0),
   (board [a,c,e] [b,f,g] .second, board [a,c,e] [f,g,j] .first, 1),
   (board [a,c,e] [f,g,i] .second, board [a,c,e] [f,g,j] .first, 0),
   (board [a,f,h] [c,d,e] .second, board [a,f,h] [d,e,g] .first, 1),
   (board [a,f,h] [d,e,j] .second, board [a,f,h] [d,e,g] .first, 1)]
def dsOk (r : Board × Board × Nat) : Bool :=
  kindS r.1 && kindS r.2.1 && deepLosses.contains r.2.1 && onLive (fun s =>
    (Rules.successors s).any (fun t => t.val == r.2.1) &&
    (if r.2.2 == 0 then RMemory.immediate s.val
     else if r.2.2 == 1 then !RMemory.immediate s.val && c1 s
     else !c0 s.val && !c1 s && (orbit deepWinS).contains s.val)) r.1
example : dsRows.all dsOk = true := by decide +kernel
""", None),
    'the_s_witnesses': (0, PREFIX + """
-- The witnesses of the S false claims: kept boards that are no structural win, a Q entry, and F70.
def plain (s : Rules.Position) : Bool := !c0 s.val && !c1 s && !qEntry s
example : [board [a,b,e] [c,d,f] .second, board [a,b,e] [c,f,g] .second, board [a,c,e] [b,f,j] .first].all
    (fun x => kindS x && !(orbit deepWinS).contains x &&
      onLive (fun s => plain s && (Rules.successors s).all keeps) x) = true := by
  decide +kernel
example : (kindS (board [a,c,e] [b,f,h] .first) && !(orbit deepWinS).contains (board [a,c,e] [b,f,h] .first) &&
    onLive (fun s => !c0 s.val && !c1 s && qEntry s) (board [a,c,e] [b,f,h] .first)) = true := by
  decide +kernel
example : (kindS deepWinS && onLive plain deepWinS) = true := by decide +kernel
""", None),
    'the_nine_are_draws_in_the_table': (0, PREFIX + """
example : (orbits drawsB).all (fun x => !isWin (word x) && !isLoss (word x)) = true := by decide +kernel
""", None),
    'the_s_current_rows': (0, PREFIX + """
-- S-CURRENT's double threats SI1-SI6 are concessions. Its seven single exits SS1-SS7: start, the black
-- cells after the one remaining move, and the reason (0 kept, 1 copy of a deep loss, 2 the remaining move enters Q).
def siRows : List Board :=
  [board [c,f,i] [a,b,e] .first, board [c,f,h] [a,b,e] .first, board [f,h,i] [a,b,e] .first,
   board [c,e,j] [a,b,f] .first, board [a,f,h] [b,e,i] .first, board [b,f,i] [a,e,h] .first]
def remaining (s : Rules.Position) : List Rules.Position :=
  (Rules.successors s).filter fun t => !(Rules.winner t == none && (c0 t.val || (Rules.successors t).any safeEntry))
def ssRows : List (Board × CellSet × Nat) :=
  [(board [a,c,e] [b,f,g] .first, CellSet.ofList [c,d,e], 0), (board [a,c,e] [f,g,h] .first, CellSet.ofList [c,d,e], 0),
   (board [a,c,e] [f,g,j] .first, CellSet.ofList [c,d,e], 1), (board [a,e,i] [b,f,g] .first, CellSet.ofList [d,e,i], 0),
   (board [a,e,i] [f,g,h] .first, CellSet.ofList [d,e,i], 2), (board [a,f,i] [d,e,h] .first, CellSet.ofList [a,i,j], 0),
   (board [b,e,i] [c,f,g] .first, CellSet.ofList [a,b,e], 2)]
def why : Nat → Rules.Position → Bool
  | 0, s => keeps s && !(orbits deepLosses).contains s.val && !qEntry s
  | 1, s => (orbits deepLosses).contains s.val
  | _, s => (remaining s).any fun t => Rules.winner t == none && concession t
def ssOk (r : Board × CellSet × Nat) : Bool :=
  kindS r.1 && onLive (fun s => !concession s && decide ((remaining s).map (fun t => t.val.black) = [r.2.1]) &&
    why r.2.2 s) r.1
example : siRows.all (fun x => kindS x && onLive concession x) = true := by decide +kernel
example : ssRows.all ssOk = true := by decide +kernel
-- The witnesses of the S-CURRENT false claims: SS4 is kept with one more ply, and abe/dfg needs R.
example : onLive (fun s => keeps s && !guards s) (board [a,e,i] [b,f,g] .first) = true := by decide +kernel
example : onLive (fun s => guards s && !c0 s.val && !c1 s) (board [a,b,e] [d,f,g] .first) = true := by decide +kernel
""", None),

    'the_prose_tables': (0, PROSE_PREFIX + PROSE_DEFS + """
example : everyBoard efGeneral = true := ef_general
example : everyBoard complete = true := complete_all
example : everyBoard quiet = true := quiet_all
example : everyBoard doubleCheck = true := double_all
example : everyBoard pushCheck = true := push_all
example (t : Rules.Position) (live : Rules.winner t = none) (kind : kindE t.val = true)
    (imm : RMemory.immediate t.val = false) (notK : (orbits StructuralEDirect.kE).contains t.val = false) :
    ruleHeld t = true ∧ L t = false := e_not_L_rule t live kind imm notK
example : rows17.length = 17 := by decide +kernel
example : pairs.eraseDups.length = 48 := by decide +kernel
example : ((List.range 10).filter fun k => decide ((pairsWithout k).eraseDups.length < 48)) = [6, 7] := by
  decide +kernel
example : (orbits doubles).eraseDups.length = 40 := by decide +kernel
example : (inventory.filter fun (_, _, _, cl) => match cl with | .exit => true | _ => false).length = 10 := by decide
example : (inventory.filter fun (_, _, _, cl) => match cl with | .none => true | _ => false).length = 9 := by decide
example : (inventory.filter fun (_, _, _, cl) => match cl with | .one _ => true | _ => false).length = 7 := by decide
example : onLive (fun s => (remaining s).length == 4) (board [e,a,h] [f,g,c] .first) = true := by decide +kernel
example : onLive (fun s => (remaining s).length == 3) (board [e,b,h] [f,g,c] .first) = true := by decide +kernel
example : (kindS (board [a,c,e] [b,f,g] .first) && !RMemory.immediate (board [a,c,e] [b,f,g] .first) &&
    onLive pushes (board [a,c,e] [b,f,g] .second) && normal (board [a,c,e] [b,f,g] .first)) = true := by decide +kernel
""", None),
}

NEGATIVES = {
    'bx7_claimed_a_win': (1, PREFIX + """
example : onLive winLow bx7 = true := by decide +kernel
""", 'proved that the proposition'),
    'deep_win_claimed_a_loss': (1, PREFIX + """
example : onLive lossLow deepWinS = true := by decide +kernel
""", 'proved that the proposition'),
    't1_claimed_an_n_win': (1, PREFIX + BOARDS + """
example : onLive winN t1 = true := by decide +kernel
""", 'proved that the proposition'),
    'candidate_claimed_a_win': (1, PREFIX + BOARDS + """
example : onLive sWin drawn = true := by decide +kernel
""", 'proved that the proposition'),
    'candidate_claimed_a_loss': (1, PREFIX + BOARDS + """
example : onLive sLoss drawn = true := by decide +kernel
""", 'proved that the proposition'),
    'drawn_s_claimed_decided': (1, PREFIX + BOARDS + """
example : onLive (fun s => sWin s || sLoss s) drawnS = true := by decide +kernel
""", 'proved that the proposition'),
    'drawn_n_claimed_decided': (1, PREFIX + BOARDS + """
example : onLive (fun s => sWin s || sLoss s) drawnN = true := by decide +kernel
""", 'proved that the proposition'),
    'drawn_e_claimed_decided': (1, PREFIX + BOARDS + """
example : onLive (fun s => sWin s || sLoss s) drawnE = true := by decide +kernel
""", 'proved that the proposition'),
    'deep_losses_claimed_concessions': (1, PREFIX + """
example : (deepLosses.any (onLive concession)) = true := by decide +kernel
""", 'proved that the proposition'),
    'bx1_bx5_claimed_ordinary': (1, PREFIX + """
example : (deepWinsB.any (onLive fun s => c0 s.val || c1 s || qEntry s)) = true := by decide +kernel
""", 'proved that the proposition'),
    'deep_win_claimed_ordinary': (1, PREFIX + """
example : onLive (fun s => c0 s.val || c1 s || qEntry s) deepWinS = true := by decide +kernel
""", 'proved that the proposition'),
    'shallow_claimed_c0_or_c1': (1, PREFIX + """
example : (shallowStarts.any (onLive fun s => c0 s.val || c1 s)) = true := by decide +kernel
""", 'proved that the proposition'),
    'shallow_claimed_within_six': (1, PREFIX + """
example : ((orbits shallowStarts).all (onLive (entryLe 6))) = true := by decide +kernel
""", 'proved that the proposition'),
    'bx_tactic_without_the_q_entry': (1, PREFIX + """
example : ((orbits deepWinsB).all (onLive fun y => (Rules.successors y).any fun t =>
    Rules.winner t == none && (Rules.successors t).all fun u =>
      Rules.winner u == none && conceded u)) = true := by decide +kernel
""", 'proved that the proposition'),
    'xstar_claimed_within_nine': (1, PREFIX + """
example : ((orbit xStar).all (onLive (entryLe 9))) = true := by decide +kernel
""", 'proved that the proposition'),
    'np_row_removed': (1, PREFIX + """
example : reverseCheck (orbits npBoards.tail) (orbits (deepWinsB ++ [deepWinS])) = true := by decide +kernel
""", 'proved that the proposition'),
    'nx_long_form_removed': (1, PREFIX + """
example : reverseCheck (orbits (nxBoards.take 1)) (orbit xStar) = true := by decide +kernel
""", 'proved that the proposition'),
    'eb_row_removed': (1, PREFIX + """
example : reverseCheck (orbits ebBoards.tail) (orbits longLosses) = true := by decide +kernel
""", 'proved that the proposition'),
    'bypass_claimed_within_eight': (1, PREFIX + """
example : ((orbits ebBoards).all (onLive (entryLe 8))) = true := by decide +kernel
""", 'proved that the proposition'),
    'n_claimed_to_arrive_only_in_b': (1, PREFIX + """
example : ((orbits npBoards).all (onLive fun y => (Rules.successors y).all fun t =>
    Rules.winner t != none || kindB t.val)) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'escapes_without_r': (1, PREFIX + """
example : (orbits drawsB).all (onLive fun s => (Rules.successors s).all fun t => c0 t.val || c1 t) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'r_protecting_gray_only': (1, PREFIX + """
example : (orbits drawsB).all (onLive fun s => (Rules.successors s).all fun t =>
    c0 t.val || c1 t || RSource.protectedSource .second t.val) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'draws_held_for_black_only': (1, PREFIX + """
example : (orbits drawsB).all (onLive fun s => RSource.protectedSource .first s.val) = true := by decide +kernel
""", 'proved that the proposition'),
    'r_without_c': (1, PREFIX + """
example : (orbits drawsB).all (onLive fun s => (Rules.successors s).all fun t =>
    c0 t.val || c1 t || RSource.r0 (Board.normalize t.val.turn t.val)) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'candidates_without_one_of_the_nine': (1, PREFIX + """
def bScan (named : List Board) : Bool :=
  XFoundation.triples.all fun bl => XFoundation.triples.all fun gr =>
    [Player.first, Player.second].all fun tn =>
      let x : Board := ⟨bl, gr, tn⟩
      !(Rules.liveBoard x && kindB x) || c0 x || (orbits named).contains x || onLive c1 x
example : bScan (candidatesB.filter (· != board [c,e,h] [g,i,j] .first)) = true := by decide +kernel
""", 'proved that the proposition'),
    'e_entry_without_r': (1, PREFIX + """
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (heldBy fun v => c0 v.val || c1 v) (board [a,b,d] [c,g,h] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'e_entry_r_without_c': (1, PREFIX + """
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (heldBy fun v => c0 v.val || c1 v || RSource.r0 (Board.normalize v.val.turn v.val))
    (board [a,b,i] [c,g,h] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'e_entry_r_alone': (1, PREFIX + """
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (heldBy fun v => RSource.protectedSource v.val.turn v.val) (board [a,b,c] [d,g,h] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'e_waiting_moves_only': (1, PREFIX + """
example : onLive (fun t => (Rules.successors t).any fun u => kindE u.val && !c0 u.val && (Rules.successors u).all guards)
    (board [a,b,c] [d,g,h] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'ef_without_the_exit': (1, PREFIX + """
example : onLive (fun s => (Rules.successors s).all fun t => !(kindE t.val && (orbits kE).contains t.val))
    (board [a,b,g] [c,d,h] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'a_k_copy_claimed_held': (1, PREFIX + """
example : kE.any (onLive held) = true := by decide +kernel
""", 'proved that the proposition'),
    'outer_triples_without_one': (1, PREFIX + """
example : XFoundation.triples.all (fun bl => !noCenter bl ||
    (outerTriples.erase (CellSet.ofList [b,d,i])).contains bl) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_kept_without_r': (1, PREFIX + """
def noR (t : Rules.Position) : Bool := c0 t.val || c1 t
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (fun s => (Rules.successors s).all fun t => noR t || (!StructuralWin.lle 0 t && heldBy noR t))
    (board [a,b,e] [c,d,f] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_kept_r_alone': (1, PREFIX + """
def rOnly (t : Rules.Position) : Bool := RSource.protectedSource t.val.turn t.val
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (fun s => (Rules.successors s).all fun t => rOnly t || (!StructuralWin.lle 0 t && heldBy rOnly t))
    (board [a,b,e] [c,f,g] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_one_ply': (1, PREFIX + """
example : onLive (fun s => (Rules.successors s).all guards) (board [a,c,e] [b,f,j] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_without_q': (1, PREFIX + """
example : onLive (fun s => c0 s.val || c1 s || (Rules.successors s).all keeps) (board [a,c,e] [b,f,h] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_without_f70': (1, PREFIX + """
example : onLive (fun s => c0 s.val || c1 s || qEntry s || (Rules.successors s).all keeps) deepWinS = true := by
  decide +kernel
""", 'proved that the proposition'),
    'split_triples_without_one': (1, PREFIX + """
example : XFoundation.triples.all (fun bl => !RMemory.oneCenter bl ||
    (splitTriples.erase (CellSet.ofList [a,b,e])).contains bl) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'a_draw_claimed_c1': (1, PREFIX + """
example : (orbits drawsB).any (onLive c1) = true := by decide +kernel
""", 'proved that the proposition'),
    'candidates_without_the_nine': (1, PREFIX + """
def bScan (named : List Board) (entry : Bool) : Bool :=
  XFoundation.triples.all fun bl => XFoundation.triples.all fun gr =>
    [Player.first, Player.second].all fun tn =>
      let x : Board := ⟨bl, gr, tn⟩
      !(Rules.liveBoard x && kindB x) || c0 x || (orbits named).contains x || (entry && onLive c1 x)
example : bScan (shallowStarts ++ deepWinsB ++ [bx7]) true = true := by decide +kernel
""", 'proved that the proposition'),
    'candidates_without_bx7': (1, PREFIX + """
def bScan (named : List Board) (entry : Bool) : Bool :=
  XFoundation.triples.all fun bl => XFoundation.triples.all fun gr =>
    [Player.first, Player.second].all fun tn =>
      let x : Board := ⟨bl, gr, tn⟩
      !(Rules.liveBoard x && kindB x) || c0 x || (orbits named).contains x || (entry && onLive c1 x)
example : bScan (shallowStarts ++ deepWinsB ++ drawsB) true = true := by decide +kernel
""", 'proved that the proposition'),
    'candidates_without_c1': (1, PREFIX + """
def bScan (named : List Board) (entry : Bool) : Bool :=
  XFoundation.triples.all fun bl => XFoundation.triples.all fun gr =>
    [Player.first, Player.second].all fun tn =>
      let x : Board := ⟨bl, gr, tn⟩
      !(Rules.liveBoard x && kindB x) || c0 x || (orbits named).contains x || (entry && onLive c1 x)
example : bScan candidatesB false = true := by decide +kernel
""", 'proved that the proposition'),
    's_current_without_deep': (1, PREFIX + """
example : onLive (fun s => concession s || keeps s) (board [a,c,e] [f,g,j] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    's_current_double_threat_kept': (1, PREFIX + """
example : onLive keeps (board [c,f,i] [a,b,e] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    's_current_one_ply': (1, PREFIX + """
example : onLive (fun s => concession s || guards s) (board [a,e,i] [b,f,g] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    's_current_r_for_black_only': (1, PREFIX + """
def blackOnly (t : Rules.Position) : Bool := c0 t.val || c1 t || RSource.protectedSource .first t.val
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (fun s => concession s || blackOnly s || (!StructuralWin.lle 0 s && heldBy blackOnly s))
    (board [a,b,e] [c,d,f] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    's_current_without_r': (1, PREFIX + """
def noR (t : Rules.Position) : Bool := c0 t.val || c1 t
def heldBy (g : Rules.Position → Bool) (t : Rules.Position) : Bool :=
  (Rules.successors t).any fun u => !c0 u.val && (Rules.successors u).all g
example : onLive (fun s => concession s || noR s || (!StructuralWin.lle 0 s && heldBy noR s))
    (board [a,b,e] [d,f,g] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'ed1_without_its_exceptions': (1, PROSE_PREFIX + """
def rule1 (o y : CellSet) : Option CellSet :=
  let is := fun (cs : List Cell10) => o == CellSet.ofList cs
  if is [a,b,c] || is [a,b,d] || is [a,b,g] || is [a,b,h] || is [a,b,i] || is [a,b,j] then some (shift o [a,b] [e,f])
  else rule o y
def held1 (t : Rules.Position) : Bool :=
  let ts := Frame4.all.filterMap fun fr =>
    (rule1 (CellSet.transform fr (RMemory.own t.val)) (CellSet.transform fr (RMemory.other t.val))).map
      (CellSet.transform fr)
  !ts.isEmpty && ts.all (ruleBlocks t)
example : onLive held1 (board [a,b,h] [d,i,j] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'aci_claimed_four_images': (1, PROSE_PREFIX + """
example : (Frame4.all.map fun fr => CellSet.transform fr (CellSet.ofList [a,c,i])).eraseDups.length = 4 := by
  decide +kernel
""", 'proved that the proposition'),
    'ef_without_d': (1, PROSE_PREFIX + """
example : onLive (fun s => (Rules.successors s).all fun t =>
    !(kindE t.val && t.val.black.has a && t.val.black.has b && t.val.gray.has c) ||
      (s.val.black.has a && s.val.black.has b && s.val.gray.has c)) (board [b,d,g] [c,h,i] .first) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'dn_s_without_row_seven': (1, PROSE_PREFIX + PROSE_DEFS + """
example : onLive (fun s => (Rules.successors s).all fun t =>
    !(orbits deepLosses).contains t.val || (pairsWithout 6).contains (s.val, t.val)) (board [a,c,e] [b,f,g] .second) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'doubles_without_si6': (1, PROSE_PREFIX + """
example : ((orbits (doubles.take 5)).contains (board [b,f,i] [a,e,h] .first) ||
    decide ((damage (board [b,f,i] [a,e,h] .first)).length < 2)) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'push_normal_form_with_a_only': (1, PROSE_PREFIX + """
example : (Frame4.all.any fun fr =>
    let t := transform fr (board [a,c,e] [b,f,g] .first)
    (RMemory.own t).has e && (RMemory.other t).has f && (RMemory.other t).has g &&
      !(RMemory.own t).has d && !(RMemory.other t).has d && (RMemory.other t).has a) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'inventory_cell_changed': (1, PROSE_PREFIX + """
example : cellOk (a, c, h, .one [c,d,e]) = true := by decide +kernel
""", 'proved that the proposition'),
    'ed8_without_its_middle_branch': (1, PROSE_PREFIX + """
def rule8 (o y : CellSet) : Option CellSet :=
  if o == CellSet.ofList [a,d,j] then
    if !y.has i then some (shift o [a] [e]) else some (shift o [j] [f])
  else rule o y
def held8 (t : Rules.Position) : Bool :=
  let ts := Frame4.all.filterMap fun fr =>
    (rule8 (CellSet.transform fr (RMemory.own t.val)) (CellSet.transform fr (RMemory.other t.val))).map
      (CellSet.transform fr)
  !ts.isEmpty && ts.all (ruleBlocks t)
example : onLive held8 (board [a,d,j] [b,c,i] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'seventeen_with_a_wrong_row': (1, PROSE_PREFIX + """
def rowsBad : List (CellSet × List CellSet) :=
  rows17.map fun (r, row) => if r == CellSet.ofList [a,c,i] then (r, [CellSet.ofList [a,c,i], CellSet.ofList [b,h,i]]) else (r, row)
example : (rowsBad.all fun (r, row) => (row.all fun x => Frame4.all.any fun fr => CellSet.transform fr r == x) &&
    (Frame4.all.all fun fr => row.contains (CellSet.transform fr r))) = true := by decide +kernel
""", 'proved that the proposition'),
    'inventory_two_witnesses_claimed_exact': (1, PROSE_PREFIX + """
example : onLive (fun s => (remaining s).length == 2) (board [e,a,h] [f,g,c] .first) = true := by decide +kernel
""", 'proved that the proposition'),
}

REST_PREFIX = """import Abalone.StructuralProseRest
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter
open Abalone.StructuralArgument (onLive)
open Abalone.StructuralProse (remaining pushes img dnsRows inventory)
open Abalone.StructuralProseRest
set_option maxRecDepth 100000
def F60 : Board := board [a,e,h] [c,f,j] .first
"""

# A kernel decision on the search masks that does not evaluate to true.
KERNEL_FALSE = '(kernel) application type mismatch\n  id (eq.refl true)'

POSITIVES.update({
    'the_rest_tables': (0, REST_PREFIX + """
example : (deepLosses.map fun x => (okPreds x).length) = [6, 2, 2] := by decide +kernel
example : (deepLosses.map fun x => [Why.off, .black, .own, .noCenter, .notMove].map fun w =>
    ((revs x).filter (·.2.2.1 == w)).length) = [[12, 3, 6, 3, 0], [16, 8, 8, 2, 0], [9, 9, 2, 2, 0]] := by
  decide +kernel
example : ((revs F60).map (·.1)).eraseDups.length = 5 ∧ !((revs F60).any (·.1 == [c, j])) = true := by
  decide +kernel
example : drawImgs.length = 32 ∧ lossImgs.length = 8 ∧ winImgs.length = 16 := by decide +kernel
example : threatened (board [a,e,i] [f,g,j] .first) = true ∧
    onLive (fun s => (remaining s).length == 3) (board [a,e,i] [f,g,j] .first) = true := by decide +kernel
example : ((UpperSearch.masks 12).2.testBit (UpperSearch.idx (board [a,e,i] [f,g,j] .first)) ||
    (UpperSearch.masks 12).2.testBit (UpperSearch.idx (board [a,c,e] [b,f,g] .first))) = false := by decide +kernel
example (s : Rules.Position) (live : Rules.winner s = none) (h : threatened s.val = true) :
    2 ≤ (remaining s).length → Nonloss Rules.game s.val.turn s := (threat_cases s live h).2.2
example (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (move : t ∈ Rules.successors s) (deep : t.val ∈ deepLosses) : s.val ∈ rowPreds t.val :=
  reverse_complete s t live kind move deep
""", None),
})

NEGATIVES.update({
    'single_exit_other_move': (1, REST_PREFIX + """
example : exitOk ⟨board [a,c,e] [b,f,g] .first, CellSet.ofList [a,c,d], .rPred⟩ = true := by decide +kernel
""", 'proved that the proposition'),
    'ss4_claimed_in_r': (1, REST_PREFIX + """
example : exitOk ⟨board [a,e,i] [b,f,g] .first, CellSet.ofList [d,e,i], .rPred⟩ = true := by decide +kernel
""", 'proved that the proposition'),
    'ss6_claimed_robust': (1, REST_PREFIX + """
example : exitOk ⟨board [a,f,i] [d,e,h] .first, CellSet.ofList [a,i,j], .robustBase⟩ = true := by decide +kernel
""", 'proved that the proposition'),
    'cells_without_ss7': (1, REST_PREFIX + """
example : (oneCells.all fun x => ssRows.dropLast.any fun r => Frame4.all.any fun fr => transform fr r.board == x) = true := by
  decide +kernel
""", 'proved that the proposition'),
    'f60_five_predecessors': (1, REST_PREFIX + """
example : (okPreds F60).length = 5 := by decide +kernel
""", 'proved that the proposition'),
    'several_exits_claimed_single': (1, REST_PREFIX + """
example : ssImgs.contains (board [a,e,i] [f,g,j] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'several_exits_claimed_lost': (1, REST_PREFIX + """
example : (UpperSearch.masks 12).2.testBit (UpperSearch.idx (board [a,e,i] [f,g,j] .first)) = true := by decide +kernel
""", KERNEL_FALSE),
    'r_exit_claimed_lost': (1, REST_PREFIX + """
example : (UpperSearch.masks 12).2.testBit (UpperSearch.idx (board [a,c,e] [b,f,g] .first)) = true := by decide +kernel
""", KERNEL_FALSE),
})

DEF_PREFIX = """import Abalone.StructuralSDefense
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter
open Abalone.StructuralArgument (onLive)
open Abalone.StructuralProseRest (ssImgs ssRows after)
open Abalone.StructuralSDefense
set_option maxRecDepth 100000
def xBoards : List Board := Frame4.all.flatMap fun f => RSource.exceptionSeeds.map (transform f)
def coverWithout (refugeToo qEntryToo : Bool) (x : Board) : Bool :=
  RMemory.immediate x || onLive concession x || deep x || RSource.protectedSource .first x ||
    (refugeToo && refuge x) || (qEntryToo && onLive StructuralClasses.qEntry x)
"""

POSITIVES.update({
    'the_s_defense': (0, DEF_PREFIX + """
example : ssB.length = 28 ∧ (ssB.all fun x => (RSource.category x == .III || RSource.category x == .IV) &&
    RSource.answerCount x == 1) = true := by decide +kernel
example : (xBoards.filter kindS).eraseDups.length = 4 ∧ (xBoards.filter kindS).all deep = true := by decide +kernel
example : (ssB.filter fun x => !RSource.protectedSource .first x && refuge x).length = 12 ∧
    (ssB.filter fun x => !refuge x && onLive StructuralClasses.qEntry x).length = 4 := by decide +kernel
example : ssB.all (coverWithout true false) = false := by decide +kernel
example (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (conc : concession s = false) (dp : deep s.val = false) : Nonloss Rules.game s.val.turn s :=
  current_nonloss s live kind conc dp
example (s : Rules.Position) (live : Rules.winner s = none) (nw : ¬ UpperSearch.has (UpperSearch.masks 12).1 s)
    (nl : ¬ UpperSearch.has (UpperSearch.masks 12).2 s) :
    Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s := draw_prose s live nw nl
""", None),
})

NEGATIVES.update({
    'x_adi_claimed_s': (1, DEF_PREFIX + """
example : kindS (board [a,d,i] [c,f,j] .first) = true := by decide
""", 'proved that the proposition'),
    'x_on_s_claimed_r': (1, DEF_PREFIX + """
example : RSource.protectedSource .first (board [a,e,h] [c,f,j] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'single_exits_claimed_r': (1, DEF_PREFIX + """
example : ssB.all (RSource.protectedSource .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'cover_without_refuge': (1, DEF_PREFIX + """
example : ssB.all (coverWithout false true) = true := by decide +kernel
""", 'proved that the proposition'),
    'cover_without_q_entry': (1, DEF_PREFIX + """
example : ssB.all (coverWithout true false) = true := by decide +kernel
""", KERNEL_FALSE),
})

ROUND_PREFIX = """import Abalone.StructuralRound
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter
open Abalone.StructuralArgument (onLive)
open Abalone.StructuralRound
set_option maxRecDepth 100000
def heldWithout (x : Board) : Bool := safe0 x && (RSource.targets x).all fun y => Rules.liveBoard y && safe0 y
"""

POSITIVES.update({
    'the_round': (0, ROUND_PREFIX + """
example : (src (board [a,b,c] [d,e,g] .first), RSource.protectedSource .first (board [a,b,c] [d,e,g] .first),
    src (board [a,b,c] [e,g,h] .first), RSource.protectedSource .first (board [a,b,c] [e,g,h] .first)) =
    (true, true, false, false) := by decide +kernel
example : (safe0 (board [a,b,c] [e,g,h] .first), round1 (board [a,b,c] [e,g,h] .first),
    held (board [a,b,c] [e,g,h] .first)) = (false, true, true) := by decide +kernel
example : (safe0 (board [a,c,d] [b,g,h] .first), heldWithout (board [a,c,d] [b,g,h] .first),
    held (board [a,c,d] [b,g,h] .first)) = (true, false, true) := by decide +kernel
example : (held (board [a,b,c] [d,e,f] .first), onLive StructuralClasses.sLoss (board [a,b,c] [d,e,f] .first),
    held (board [a,b,c] [d,f,h] .first), onLive StructuralClasses.sWin (board [a,b,c] [d,f,h] .first),
    src (board [a,b,c] [d,f,h] .first)) = (false, true, false, true, true) := by decide +kernel
example (s : Rules.Position) (live : Rules.winner s = none) (h : ok s.val = true) :
    Nonloss Rules.game s.val.turn s := ok_nonloss s live h
example (s : Rules.Position) (live : Rules.winner s = none) (nw : StructuralClasses.sWin s = false)
    (nl : StructuralClasses.sLoss s = false) : Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s :=
  z_draw s live nw nl
example (s : Rules.Position) (live : Rules.winner s = none) :
    Won s.val.turn s 12 ∨ Won s.val.turn.other s 12 ∨
      (Nonloss Rules.game .first s ∧ Nonloss Rules.game .second s) := trichotomy s live
""", None),
})

NEGATIVES.update({
    'round_not_needed_for_the_mover': (1, ROUND_PREFIX + """
example : safe0 (board [a,b,c] [e,g,h] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'round_not_needed_for_the_replies': (1, ROUND_PREFIX + """
example : heldWithout (board [a,c,d] [b,g,h] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'draw_claimed_r_source': (1, ROUND_PREFIX + """
example : src (board [a,b,c] [e,g,h] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'loss_claimed_held': (1, ROUND_PREFIX + """
example : held (board [a,b,c] [d,e,f] .first) = true := by decide +kernel
""", 'proved that the proposition'),
    'r_source_win_claimed_held': (1, ROUND_PREFIX + """
example : held (board [a,b,c] [d,f,h] .first) = true := by decide +kernel
""", 'proved that the proposition'),
})

FIXTURES = {**POSITIVES, **NEGATIVES}
