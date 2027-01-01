r"""Compare the printed rule tables of paper/abalone223.tex with the Lean sources and with the
transcriptions of proofs_v2_en/verify_ledgers.py (read-only).

A. Compared directly with the Lean sources (RBaseGates, EBDefense, SDefense, LowerHuman; every compared
   Lean definition block is matched verbatim after whitespace normalization):
  T5   Table 5  (BR3 brace rule)             vs RBaseGates.braceRule  (all 174 framed non-blockade non-W0 turns; the
                                                                       seven shapes, each once and in order). The column
                                                                       that applies is tracked: a W1-column move must
                                                                       arrive at a W1 (97 turns), the default and the
                                                                       exception moves at a foundation Gray turn that
                                                                       is not a W1 (77 turns); every printed clause
                                                                       must apply at one of the 174 turns at least
  T6   Table 6  (seven gates & conditions)   vs RBaseGates.gates      (all 7 x 35 = 245 pairs; col 4 against Table 24)
  T7   Table 7  (EE rule, col 3 & col 4)     vs EBDefense.eeRule      (the eleven EE shapes, each once and in order;
                                                                       all 11 x 10 = 110 outer pairs + 106 arrivals)
  T9   Table 9  (SP rule & W0 column)        vs SDefense.spRule       (the nine SP shapes, each once and in order;
                                                                       all 9 x 15 = 135 pairs; 81 non-W0). Conditions
                                                                       are read on the full board: a cell that Black
                                                                       occupies cannot be named, "both are Gray" is
                                                                       true only when Gray holds the two cells tested
                                                                       before it, and at every board one printed
                                                                       clause must apply
  BR4  the pre-blockade triples of ade, cde  vs RBaseGates.preBlockRows (full definition matched; Section 3.2: both
       (Section 3.2) and of adf (D.1)                                  lists in order, 26 representatives, 104 states;
                                                                       D.1: the sixteen triples of adf in fixed layout)
  SH   the five shuttle states (K0-K2,       vs RBaseGates.cycles,    (both full definitions matched; Section 3.2
       A0-A1) and end-pair move ij->fg          RBaseGates.cycleRule   paragraph and Appendix D.2 sentence: all five
                                                                       states, escapes, answers, K1 frame copy, and
                                                                       dispatch to gate/brace/end-pair rules)
  D.2  Table 24 (seven gates moves & col 4)  vs RBaseGates.gateRule   (all 245 pairs + 247 reachable arrivals, parsing
                                                                       every printed Gray triple, \con{}{} pair, and
                                                                       condition; the triple named as unreached must
                                                                       belong to its line and be reached from no
                                                                       admissible turn of the gate)
  D.3  Table 25 (50-row lower-bound table)   vs LowerHuman.rows       (full definition matched; Black, Gray, arrival, exact 50/50 first-use
                                                                       tree/role labels in V3->V5->M1->M2 order,
                                                                       mirrors and their row numbers 20, 21, 23, 40;
                                                                       printed line k holds rows k and k+25)

B. Checked directly against the printed text itself (parsed, replayed from the rules of Section 2.1 and recomputed)
   and bound to proofs_v2_en/verify_ledgers.py rather than parsed from Lean (note: Lean modules EBDefense.bxRows,
   nineRows, nineGrayRows and SDefense.sdRows encode corresponding route-B data separately, not parsed here):
  L    Table 8 (K_E and BX), Table 11 (the start: moves, arrivals and Gray's closing), Table 14 (BX1 and BX5: the two
       block headers, all 8 + 8 Gray moves, each answer with its W0, its W1 with push, third marble and ejecting pairs,
       or its yielding state with q and the two ejections, and the bounds 1, 7, 7, 3), Table 15 (SD1-SD3: moves,
       reached state and class, the reason cell, q and Gray's bound), the six lines SD1-SD6 of Theorem 3.7(ii) (six
       items, three groups, unique identifiers and keys, each replayed), the two B9 rules (bound on their whole
       domain: the nine printed candidates for Black's rule and all 15 Black moves after which Gray has no W0 for
       Gray's rule), and VL.shuttle_answer bound across all 15 non-W0 Gray replies reaching 14 distinct Black turns
       from the five shuttles. The rule functions of verify_ledgers.py for Tables 5, 6, 7, 9, 24 and its copy of
       Table 25 are compared with the Lean rules of part A on their whole domains. This binds every prescribed move
       of the English ledgers to the paper.
       The BR4 item, the shuttle paragraph/sentence, the B9 passage, the sentence of SD1-SD6 and the D.3 mirror
       sentence are running text: each is fixed text around its parsed tokens and must occur exactly once.

Every printed move token \mv{x}{y} of Tables 5, 7, 9, 24 and 25 and of the shuttle prescriptions is checked when it is
parsed, before any branch is selected: a straight contiguous group of Black's shape, every cell translated by the same
unit step, onto the board (so ab->cb is rejected even behind a condition that never holds). The moves of Tables 8, 11,
14, 15 and of the SD lines are replayed as legal moves. Cells and triples named in the conditions of Tables 5, 6, 7, 9
and 24 must lie outside Black's shape (Table 7: among the outer cells).

Not judged for content:
  - captions and column headings of all tables, and the prose around them;
  - Table 9 column 4 ("purpose") and Table 11 column 5 ("uses"): explanatory prose; its text is pinned by SHA-256
    (PINNED_PROSE_SHA256), so it cannot change unnoticed, but the script does not judge it;
  - Table 5 outside the 174 turns where BR3 applies (blockades and turns with a Black W0): two printed conditions
    that agree on the 174 turns are not told apart (the geometry of every printed move token is checked all the same).
Layout: the lines around the rule rows of Tables 24 and 25 and the D.1 block are fixed; every other table checked
here is the only tabular of its table environment (whitespace-split \begin/\end{tabular} is forbidden anywhere, no
other environments, no '&' or '\\' before \toprule, exactly one single-line header row between \toprule and \midrule,
nothing between \bottomrule and \end{table}).

Trust boundary (restricted raw-TeX grammar): the script reads raw TeX tokens after removing unescaped % comments; it
does not inspect the typeset PDF. Within this restricted grammar it
  - pins verbatim the four preamble definitions of \mv, \con, \pos and \ej, checks macro declarations (with whitespace-
    tolerant starred forms and letter-only control-word boundaries (?![A-Za-z]), \makeatletter forbidden), and pins
    the entire comment-stripped preamble (all non-empty lines before \begin{document}) by SHA-256 (PINNED_PREAMBLE_SHA256);
  - rejects any of the listed declaration commands after \begin{document}, whatever it declares;
  - rejects a fixed regex list of control words and environments (\iffalse, \begin{comment}, \catcode, \csname,
    \ExplSyntaxOn, \makeatletter, \@namedef, \@namelet, \input, \include, \InputIfFileExists, \openin, \read,
    \verbatiminput, \tabularnewline, \cr, \crcr, \halign, \noalign, \expandafter, \scantokens, \AtBeginDocument,
    \AddToHook, \AddToHookNext, \NewHook), whitespace-split \begin/\end{document}, \begin/\end{table} or
    \begin/\end{tabular}, and any non-whitespace text after \end{document}.
It does not claim that every possible TeX redefinition is found: a package, a class option or a low-level alias made
by means outside this restricted grammar is not examined. The assumption is that LaTeX and the packages loaded in the
pinned preamble render the listed tokens as defined.

Negative controls: after the checks pass, NEGATIVE_CONTROLS re-runs them in memory on mutated copies of the TeX
source, of the Lean source, or of the ledger transcription (nothing is written), and requires each mutation to be
rejected with the stated diagnostic (plus positive controls for harmless TeX comments mentioning \begin{document}).
All checks use explicit need() (no assert), so -O and -OO execute every check identically. Nothing is written.
"""
from itertools import combinations
from pathlib import Path
import hashlib
import importlib.util
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
gates_lean = (ROOT / "formal" / "Abalone" / "RBaseGates.lean").read_text(encoding="utf-8")
eb_lean = (ROOT / "formal" / "Abalone" / "EBDefense.lean").read_text(encoding="utf-8")
s_lean = (ROOT / "formal" / "Abalone" / "SDefense.lean").read_text(encoding="utf-8")
lower_lean = (ROOT / "formal" / "Abalone" / "LowerHuman.lean").read_text(encoding="utf-8")

CELLS = "abcdefghij"
COORD = ((0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (1, 1), (2, 1), (-1, 2), (0, 2), (1, 2))
DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
AT = {c: i for i, c in enumerate(COORD)}
STEP = [[AT.get((q + dq, r + dr)) for dq, dr in DIRS] for q, r in COORD]
C2I = {c: i for i, c in enumerate(CELLS)}

SYMS = {
    "I": dict(zip("abcdefghij", "abcdefghij")),
    "L": dict(zip("abcdefghij", "cbagfedjih")),
    "H": dict(zip("abcdefghij", "hijdefgabc")),
    "R": dict(zip("abcdefghij", "jihgfedcba")),
}
FRAME_ORDER = ("I", "L", "H", "R")
EJECT_PAIRS = [
    ("a", "bc"), ("a", "ei"), ("b", "eh"), ("b", "fj"),
    ("c", "ab"), ("c", "fi"), ("d", "ef"), ("g", "ef"),
    ("h", "be"), ("h", "ij"), ("i", "ae"), ("i", "cf"),
    ("j", "bf"), ("j", "hi"),
]


def need(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)


def tf_word(fr, w):
    m = SYMS[fr]
    return "".join(sorted(m[c] for c in w))


def tf_move(fr, mv):
    src, dst = mv.split("->")
    m = SYMS[fr]
    pairs = sorted((m[s], m[d]) for s, d in zip(src, dst))
    return "".join(s for s, _ in pairs) + "->" + "".join(d for _, d in pairs)


def has_w0(own, other):
    oset, tset = set(own), set(other)
    for tgt, pair in EJECT_PAIRS:
        if tgt in tset and pair[0] in oset and pair[1] in oset:
            return True
    return False


def legal_successors(own_w, other_w):
    own = {C2I[c] for c in own_w}
    other = {C2I[c] for c in other_w}
    out = set()
    for d in range(6):
        for tail in own:
            grp = [tail]
            front = tail
            while True:
                head = STEP[front][d]
                if head is None:
                    break
                if head in own:
                    grp.append(head)
                    front = head
                    if len(grp) > 3:
                        break
                    continue
                if head not in other:
                    dst = [STEP[c][d] for c in grp]
                    out.add(("".join(CELLS[i] for i in sorted((own - set(grp)) | set(dst))), other_w, False))
                    break
                pushed = [head]
                beyond = STEP[head][d]
                while beyond is not None and beyond in other:
                    pushed.append(beyond)
                    beyond = STEP[beyond][d]
                if len(pushed) < len(grp) and (beyond is None or beyond not in own):
                    dst = [STEP[c][d] for c in grp]
                    new_other = (other - set(pushed)) | {
                        STEP[c][d] for c in pushed if STEP[c][d] is not None
                    }
                    out.add((
                        "".join(CELLS[i] for i in sorted((own - set(grp)) | set(dst))),
                        "".join(CELLS[i] for i in sorted(new_other)),
                        beyond is None,
                    ))
                break
    for axis in range(3):
        for first in own:
            grp = [first]
            while len(grp) < 3:
                nxt = STEP[grp[-1]][axis]
                if nxt is None or nxt not in own:
                    break
                grp.append(nxt)
                for d in range(6):
                    if d % 3 == axis:
                        continue
                    dst = [STEP[c][d] for c in grp]
                    if all(x is not None and x not in own and x not in other for x in dst):
                        out.add(("".join(CELLS[i] for i in sorted((own - set(grp)) | set(dst))), other_w, False))
    return out


def verify_directional_move(bl, gr, x, y, allow_push=False, check_legal=True, ctx=""):
    """Verify paired source->destination unit-step translation on a straight contiguous group."""
    need(len(x) == len(y) and len(x) in (1, 2, 3), f"{ctx}: bad move length {x}->{y}")
    need(len(set(x)) == len(x) and len(set(y)) == len(y), f"{ctx}: duplicate cell in {x}->{y}")
    need(set(x) <= set(bl), f"{ctx}: source {x} not subset of Black {bl}")
    sidx = [C2I[c] for c in x]
    didx = [C2I[c] for c in y]
    vecs = {(COORD[d][0] - COORD[s][0], COORD[d][1] - COORD[s][1]) for s, d in zip(sidx, didx)}
    need(len(vecs) == 1, f"{ctx}: paired cells of {x}->{y} do not share one translation vector")
    dvec = next(iter(vecs))
    need(dvec in DIRS, f"{ctx}: translation vector {dvec} of {x}->{y} is not a unit step")
    if len(sidx) > 1:
        coords = sorted(COORD[i] for i in sidx)
        diffs = {(coords[k + 1][0] - coords[k][0], coords[k + 1][1] - coords[k][1]) for k in range(len(coords) - 1)}
        need(len(diffs) == 1 and next(iter(diffs)) in DIRS, f"{ctx}: source {x} not straight contiguous")
    entering = [i for i in didx if i not in sidx]
    bl_set = {C2I[c] for c in bl}
    gr_set = {C2I[c] for c in gr}
    need(not (set(entering) & (bl_set - set(sidx))), f"{ctx}: {x}->{y} collides with own marble")
    new_bl = "".join(CELLS[i] for i in sorted((bl_set - set(sidx)) | set(didx)))
    if not check_legal:
        return new_bl, gr, False
    if not (set(entering) & gr_set):
        new_gr, ej = gr, False
    else:
        need(allow_push, f"{ctx}: {x}->{y} enters Gray cell (unexpected push)")
        need(len(entering) == 1, f"{ctx}: {x}->{y} broadside push")
        d = DIRS.index(dvec)
        front = entering[0]
        pushed = [front]
        beyond = STEP[front][d]
        while beyond is not None and beyond in gr_set:
            pushed.append(beyond)
            beyond = STEP[beyond][d]
        need(len(pushed) < len(sidx) and (beyond is None or beyond not in bl_set), f"{ctx}: illegal push {x}->{y}")
        new_gr = "".join(CELLS[i] for i in sorted((gr_set - set(pushed)) | {STEP[c][d] for c in pushed if STEP[c][d] is not None}))
        ej = beyond is None
    need((new_bl, new_gr, ej) in legal_successors(bl, gr), f"{ctx}: {x}->{y} not a legal move at {bl}/{gr}")
    return new_bl, new_gr, ej


# Negative control: ab->cb at abh/def MUST be rejected
def _self_test_directional():
    rejected = False
    try:
        verify_directional_move("abh", "def", "ab", "cb", allow_push=False, check_legal=False, ctx="self-test")
    except SystemExit:
        rejected = True
    need(rejected, "directional negative control failed: ab->cb was accepted")


BRACE_RULE_LEAN = """def braceRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [d,e,g] then some <|
    if !G f then go [g] [f]                                    -- W1
    else if !G a && !(G b && G c) then go [d] [a]
    else if !G h then go [d] [h] else go [g] [c]
  else if isWord bl [b,d,e] then some <|
    if !G f then go [d,e] [e,f]                                -- W1
    else if !G g then pushFG                                   -- W1
    else if G a then go [b,e] [e,h] else go [b] [a]
  else if isWord bl [b,d,f] then some <|
    if !G e then go [b] [e]                                    -- W1
    else if G h && G i then go [b] [c] else go [b,f] [f,j]
  else if isWord bl [c,d,f] then some <|
    if G a && G e then (if G g then go [c] [b] else go [c] [g]) else go [c,f] [f,i]
  else if isWord bl [a,d,e] then some <|
    if G c && G f then (if !G g then pushFG else go [a] [b])  -- pushFG: W1
    else go [a,e] [e,i]
  else if isWord bl [a,d,f] then some <|
    if !G e then go [a] [e] else go [a] [b]                    -- a\u2192e: W1
  else if isWord bl [c,d,e] then some <|
    if !G f then go [c] [f]                                    -- W1
    else if !G g && !(G a && G b) then pushFG                  -- W1
    else if G b then go [c] [g]
    else if isWord gr [f,g,j] then go [d,e] [h,i]
    else go [c] [b]
  else none
"""

PREBLOCK_ROWS_LEAN = """def preBlockRows : List (List Cell10 \u00d7 List (List Cell10)) :=
  [([a,d,e], [[b,f,g], [b,f,i], [b,g,j], [c,f,j]]),
   ([c,d,e], [[a,f,g], [b,f,j], [b,g,i], [b,g,j], [b,i,j], [f,g,j]]),
   ([a,d,f], [[b,e,g], [b,e,h], [b,e,j], [c,e,g], [c,e,h], [c,e,j], [e,g,h], [e,h,j],
              [b,g,h], [b,g,i], [b,h,i], [b,h,j], [b,i,j], [c,h,i], [g,h,i], [h,i,j]])]"""

CYCLES_LEAN = """def cycles : List (List Cell10 \u00d7 List Cell10) :=
  [([a,i,j], [d,e,h]), ([a,f,g], [b,d,e]), ([a,i,j], [b,e,h]), ([a,c,e], [d,f,j]), ([a,b,e], [d,f,g])]"""

CYCLE_RULE_LEAN = """def cycleRule (bl : CellSet) : Option Step :=
  if isWord bl [a,i,j] then some (go [i,j] [f,g]) else none"""

GATES_LEAN_BLOCK = """def gates : List Gate :=
  [\u27e8[a,c,e], fun w => !(isWord w [b,g,j] || isWord w [g,i,j]), 1\u27e9,
   \u27e8[a,f,i], fun w => w.has e && !w.has d && !w.has h, 1\u27e9,
   \u27e8[a,b,f], fun w => w.has c || w.has g, 1\u27e9,
   \u27e8[a,b,e], fun w => w.has d || isWord w [c,f,g], 2\u27e9,
   \u27e8[a,e,j], fun w => !isWord w [b,g,i], 2\u27e9,
   \u27e8[a,e,h], fun w => !(isWord w [b,f,j] || isWord w [c,f,i] || isWord w [c,g,j]), 3\u27e9,
   \u27e8[b,e,i], fun w => !isWord w [c,g,j], 3\u27e9]
"""

EE_RULE_LEAN = """def eeRule (bl gr : CellSet) : Option Step :=
  let W := isWord gr
  if isWord bl [a,c,d] then some (if W [b,g,j] || W [g,i,j] then go [c] [f] else go [d] [e])
  else if isWord bl [a,c,h] then some (if W [b,g,j] then go [a] [e] else go [h] [e])
  else if isWord bl [a,c,i] then some (if W [b,g,j] then go [i] [f] else go [i] [e])
  else if isWord bl [a,d,g] then some (go [a] [e])
  else if isWord bl [b,d,g] then some (go [b] [e])
  else if isWord bl [b,d,h] then some (go [h] [e])
  else if isWord bl [b,d,i] then some (go [i] [e])
  else if isWord bl [b,d,j] then some (go [j] [f])
  else if isWord bl [c,d,j] then some (if gr.has a && gr.has b then go [c] [f] else go [j] [f])
  else if isWord bl [a,d,h] then
    some (if W [b,g,j] || (gr.has b && gr.has c) then go [a] [e] else go [h] [e])
  else if isWord bl [c,d,h] then some <|
    if W [b,g,i] || W [b,i,j] then go [d,h] [a,e] else if W [b,g,j] then go [c] [f] else go [h] [e]
  else none
"""

SP_RULE_LEAN = """def spRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [a,b,e] then some (go [b] [c])
  else if isWord bl [a,c,e] then some <|
    if !G g then go [c] [g] else if !G d then go [a] [d] else go [c] [b]
  else if isWord bl [a,e,h] then some <|
    if !G d then go [a] [d] else if G j then go [a,e] [e,i] else go [e,h] [b,e]
  else if isWord bl [a,e,i] then some <|
    if !G c && !G d then go [a] [d] else if !G h then go [i] [h] else go [i] [j]
  else if isWord bl [a,e,j] then some <|
    if !G g then go [j] [g] else if G c then go [e] [b] else go [a,e] [e,i]
  else if isWord bl [b,c,e] then some (if G i then go [c] [g] else go [b] [a])
  else if isWord bl [b,e,i] then some (if G j then go [b,e] [e,h] else go [e,i] [a,e])
  else if isWord bl [b,e,j] then some (if isWord gr [c,f,g] then go [e] [a] else go [b,e] [e,h])
  else if isWord bl [c,e,j] then some (if G b then go [j] [i] else go [c] [b])
  else none
"""

GATE_RULE = """def gateRule (bl gr : CellSet) : Option Step :=
  let G := gr.has
  if isWord bl [a,c,e] then some <|
    if !G f then go [c] [f]                                    -- EX1, W1
    else if !G g then go [c] [g] else if !G d then go [a] [d] else go [c] [b]
  else if isWord bl [a,f,i] then some <|
    if !G e then go [a] [e] else go [a] [d]                    -- a\u2192e: W1
  else if isWord bl [a,b,f] then some <|
    if !G e then go [a] [e]                                    -- W1
    else if G i then go [a] [d] else if G h then go [b] [c] else go [a,b] [b,c]
  else if isWord bl [a,b,e] then some <|
    if !G f then go [b] [f] else go [b] [c]                    -- b\u2192f: W1
  else if isWord bl [a,e,j] then some <|
    if G b && G c then (if G d then go [a,e] [e,i] else go [a] [d])
    else if G f && G g then (if G c then go [e] [b] else go [a,e] [e,i])
    else if !G f then go [j] [f] else go [j] [g]               -- j\u2192f: W1
  else if isWord bl [a,e,h] then some <|
    if isWord gr [c,g,j] then go [h] [d]
    else if G f && G j then go [a,e] [e,i] else go [e,h] [b,e]
  else if isWord bl [b,e,i] then some <|
    if !G f then go [i] [f]                                    -- W1
    else if G j then go [b,e] [e,h] else go [e,i] [a,e]
  else none
"""

LOWER_ROWS_LEAN = """def rows : List (List Cell10 \u00d7 List Cell10 \u00d7 List Cell10) :=
  [
   ([a,c,i], [b,d,e], [a,c,f]),  -- aci/bde;B i\u2192f (V3 floor)
   ([a,c,i], [b,d,f], [a,c,e]),  -- aci/bdf;B i\u2192e (V3 floor)
   ([a,c,i], [b,f,h], [a,c,e]),  -- aci/bfh;B i\u2192e (V3 floor)
   ([a,c,i], [e,f,h], [a,c,j]),  -- aci/efh;B i\u2192j (V3 floor)
   ([a,b,j], [d,e,f], [a,b,i]),  -- abj/def;B j\u2192i (V5 row)
   ([a,b,i], [d,e,g], [a,c,i]),  -- abi/deg;B b\u2192c (V5 floor)
   ([a,b,i], [d,f,g], [a,c,i]),  -- abi/dfg;B b\u2192c (V5 floor)
   ([a,b,i], [e,f,g], [a,c,i]),  -- abi/efg;B b\u2192c (V5 floor)
   ([a,b,i], [d,f,h], [a,c,i]),  -- abi/dfh;B b\u2192c (V5 floor)
   ([a,b,i], [e,f,h], [a,c,i]),  -- abi/efh;B b\u2192c (V5 floor)
   ([a,b,i], [d,e,j], [a,c,i]),  -- abi/dej;B b\u2192c (V5 floor)
   ([a,b,j], [d,e,g], [a,b,f]),  -- abj/deg;B j\u2192f (V5 entry)
   ([a,b,j], [d,f,g], [a,e,j]),  -- abj/dfg;B b\u2192e (V5 entry)
   ([a,b,j], [f,g,h], [a,b,i]),  -- abj/fgh;B j\u2192i (V5 row)
   ([a,b,i], [e,g,h], [a,c,i]),  -- abi/egh;B b\u2192c (V5 floor)
   ([a,b,i], [f,h,j], [a,c,i]),  -- abi/fhj;B b\u2192c (V5 floor)
   ([a,b,i], [g,h,j], [a,c,i]),  -- abi/ghj;B b\u2192c (V5 floor)
   ([a,b,j], [e,g,i], [b,d,j]),  -- abj/egi;B a\u2192d (V5 row)
   ([b,d,j], [a,e,g], [b,h,j]),  -- bdj/aeg;B d\u2192h (V5 floor)
   ([b,d,j], [e,f,g], [a,b,j]),  -- bdj/efg;B d\u2192a (V5 floor)
   ([b,d,j], [e,g,h], [d,f,j]),  -- bdj/egh;B b\u2192f (V5 floor)
   ([b,d,j], [c,e,i], [b,h,j]),  -- bdj/cei;B d\u2192h (V5 floor)
   ([b,d,j], [e,f,i], [b,h,j]),  -- bdj/efi;B d\u2192h (V5 floor)
   ([b,d,j], [a,g,i], [b,h,j]),  -- bdj/agi;B d\u2192h (V5 floor)
   ([b,d,j], [f,g,i], [b,h,j]),  -- bdj/fgi;B d\u2192h (V5 floor)
   ([b,d,j], [g,h,i], [b,d,f]),  -- bdj/ghi;B j\u2192f (V5 floor)
   ([a,b,j], [f,g,i], [d,e,j]),  -- abj/fgi;B ab\u2192de (V5 entry)
   ([a,b,j], [g,h,i], [a,b,f]),  -- abj/ghi;B j\u2192f (V5 entry)
   ([a,b,h], [d,e,g], [a,f,h]),  -- abh/deg;B b\u2192f (M1 row)
   ([a,f,h], [c,d,e], [a,b,h]),  -- afh/cde;B f\u2192b (M1 row)
   ([a,b,h], [d,e,f], [b,c,h]),  -- abh/def;B ab\u2192bc (M1 row)
   ([a,f,h], [b,d,g], [a,e,f]),  -- afh/bdg;B h\u2192e (M1 entry)
   ([a,c,h], [d,e,g], [a,f,h]),  -- ach/deg;B c\u2192f (M1 row)
   ([c,h,j], [a,b,d], [f,h,j]),  -- chj/abd;B c\u2192f (M2 row)
   ([f,h,j], [a,c,d], [e,f,j]),  -- fhj/acd;B h\u2192e (M2 entry)
   ([f,h,j], [a,d,e], [f,g,h]),  -- fhj/ade;B j\u2192g (M2 row)
   ([f,g,h], [a,b,d], [e,f,g]),  -- fgh/abd;B h\u2192e (M2 entry)
   ([f,g,h], [b,d,e], [f,g,i]),  -- fgh/bde;B h\u2192i (M2 entry)
   ([f,g,h], [a,d,i], [e,f,g]),  -- fgh/adi;B h\u2192e (M2 entry)
   ([f,g,h], [d,e,i], [b,g,h]),  -- fgh/dei;B f\u2192b (M2 row)
   ([b,g,h], [a,d,e], [b,c,h]),  -- bgh/ade;B g\u2192c (M2 entry)
   ([b,g,h], [a,d,i], [b,e,g]),  -- bgh/adi;B h\u2192e (M2 entry)
   ([b,g,h], [a,e,i], [b,c,h]),  -- bgh/aei;B g\u2192c (M2 entry)
   ([b,g,h], [d,f,i], [b,e,g]),  -- bgh/dfi;B h\u2192e (M2 entry)
   ([b,g,h], [d,e,j], [f,g,h]),  -- bgh/dej;B b\u2192f (M2 row)
   ([f,g,h], [a,b,j], [d,f,g]),  -- fgh/abj;B h\u2192d (M2 floor)
   ([f,g,h], [a,d,j], [e,f,g]),  -- fgh/adj;B h\u2192e (M2 floor)
   ([f,g,h], [b,d,j], [e,f,g]),  -- fgh/bdj;B h\u2192e (M2 floor)
   ([f,g,h], [a,e,j], [d,f,g]),  -- fgh/aej;B h\u2192d (M2 floor)
   ([f,g,h], [d,i,j], [e,f,g])   -- fgh/dij;B h\u2192e (M2 floor)
  ]
"""

def words(s):
    return [w.replace(",", "") for w in re.findall(r"\[([a-j,]+)\]", s)]


norm = lambda s: " ".join(s.split())

EE_SHAPES = ["acd", "ach", "aci", "adg", "bdg", "bdh", "bdi", "bdj", "cdj", "adh", "cdh"]
SP_SHAPES = ["abe", "ace", "aeh", "aei", "aej", "bce", "bei", "bej", "cej"]

MARKERS = ("% D1-BEGIN", "% D1-END", "% D2-BEGIN", "% D2-END", "% D3-BEGIN", "% D3-END")
_TEX_COMMENT = re.compile(r"(?<!\\)((?:\\\\)*)%.*")


def strip_tex_comments(text):
    """Remove every unescaped % comment (to the end of its line); keep the six marker lines."""
    out = []
    for line in text.split("\n"):
        if line.strip() in MARKERS:
            out.append(line.strip())
        else:
            out.append(_TEX_COMMENT.sub(lambda m: m.group(1), line))
    return "\n".join(out)


def check_d1_block(block):
    """D.1 in its fixed layout: the rows 'with e (8)' and 'without e (8)', eight triples each."""
    t = r"\\\(([a-j]{3})\\\)"
    row = t + (r", " + t) * 7
    m = re.fullmatch(
        r"\n\\begin\{center\}\\small\n\\begin\{tabular\}\{@\{\}ll@\{\}\}\n"
        r"with \\\(e\\\) \(8\)&" + row + r"\\\\\n"
        r"without \\\(e\\\) \(8\)&" + row + r"\n"
        r"\\end\{tabular\}\n\\end\{center\}\n", block)
    need(m is not None, "D.1 block is not the two printed rows 'with e (8)' and 'without e (8)' in the fixed layout")
    return list(m.groups())


def check_block_layout(name, block, head, tail):
    """The block is head + rule rows + tail, with no layout line and no blank line among the rows."""
    lines = block.split("\n")
    layout = set(head) | set(tail)
    need(tuple(lines[:len(head)]) == tuple(head) and tuple(lines[-len(tail):]) == tuple(tail),
         f"{name}: the lines around the rule rows differ from the fixed table layout")
    need(not any(ln.strip() in layout for ln in lines[len(head):-len(tail)]),
         f"{name}: a layout line or a blank line stands among the rule rows")


def state_class(own, other):
    """Class of a state with `own` to move (Section 3.3): A, B, S, N or E by the centre cells e, f."""
    mine, theirs = sum(c in own for c in "ef"), sum(c in other for c in "ef")
    return {(1, 0): "B", (1, 1): "S", (0, 1): "N", (0, 0): "E"}.get((mine, theirs), "A")


# Explanatory prose that is not checked for content; its text is pinned so that it cannot change unnoticed.
PINNED_PROSE_SHA256 = {
    "Table 9 column 4 (purpose)": "cbb21bd5170e2f30bcf09c6ab69e1cd7579fda09aeade80d5288d80309a5c0ec",
    "Table 11 column 5 (uses)": "16f58ae55a46229fe5bdd6bc06e21a84e6af679607077c43357ffe7a364fef19",
}
COUNT_WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight", 9: "nine", 10: "ten"}


def check_pinned(name, cells):
    digest = hashlib.sha256("\n".join(cells).encode("ascii")).hexdigest()
    need(digest == PINNED_PROSE_SHA256[name],
         f"{name}: the explanatory text differs from the pinned text (SHA-256 {digest})")


# The printed meaning of the tokens this script reads: preamble definitions, pinned verbatim.
MACRO_DEFS = {
    "con": r"\newcommand{\con}[2]{#1/#2}",
    "pos": r"\newcommand{\pos}[3]{#1/#2;\mathrm{#3}}",
    "mv": r"\newcommand{\mv}[2]{\mbox{\(#1\!\to\!#2\)}}",
    "ej": r"\newcommand{\ej}[2]{\mbox{\(#1\!\Rightarrow\!#2\)}}",
}
FIXED_TOKENS = ("texttt", "langle", "rangle", "to", "Rightarrow", "mbox", "mathrm")
# Forbidden TeX/LaTeX control words (matched on letter-only control-word boundaries because \makeatletter
# itself is forbidden), plus @-commands and the comment environment.
FORBIDDEN_CMDS = (
    "iffalse", "catcode", "csname", "ExplSyntaxOn", "makeatletter",
    "input", "include", "InputIfFileExists", "openin", "read", "verbatiminput",
    "tabularnewline", "cr", "crcr", "halign", "noalign", "expandafter", "scantokens",
    "AtBeginDocument", "AddToHook", "AddToHookNext", "NewHook",
    "newenvironment", "renewenvironment", "lowercase", "uppercase",
    "lccode", "uccode", "mathcode", "sbox", "savebox", "setbox",
)
_FORBIDDEN_PATTERNS = (
    tuple((f"\\{c}", re.compile(r"\\" + c + r"(?![A-Za-z])")) for c in FORBIDDEN_CMDS)
    + (
        (r"\@namedef", re.compile(r"\\@namedef(?![A-Za-z@])")),
        (r"\@namelet", re.compile(r"\\@namelet(?![A-Za-z@])")),
        (r"\begin{comment}", re.compile(r"\\begin\s*\{\s*comment\s*\}")),
        (r"^^", re.compile(r"\^\^")),
    )
)
# Exact SHA-256 of all non-empty comment-stripped preamble lines before \begin{document}.
PINNED_PREAMBLE_SHA256 = "d7028106de92b7c850674fe6feb4adb6b905e8c3b416640d253b2e4b82373d15"

# The declaration commands this script looks for (LaTeX2e kernel, xparse, etoolbox, letltxmacro, xargs),
# the TeX primitives, and the LaTeX3 function families. Because \makeatletter is forbidden, '@' is not a
# letter in control-word boundaries (so \let\to@ is recognized as redefining \to). Anything else in the
# preamble is also caught by PINNED_PREAMBLE_SHA256.
DECLARATORS = (
    "newcommand", "renewcommand", "providecommand", "DeclareRobustCommand", "DeclareMathOperator",
    "NewDocumentCommand", "RenewDocumentCommand", "ProvideDocumentCommand", "DeclareDocumentCommand",
    "NewExpandableDocumentCommand", "RenewExpandableDocumentCommand", "ProvideExpandableDocumentCommand",
    "DeclareExpandableDocumentCommand", "NewCommandCopy", "RenewCommandCopy", "DeclareCommandCopy",
    "LetLtxMacro", "GlobalLetLtxMacro", "newrobustcmd", "renewrobustcmd", "providerobustcmd",
    "newcommandx", "renewcommandx", "providecommandx", "DeclareMathSymbol", "DeclareMathDelimiter",
    "DeclareTextCommand", "ProvideTextCommand", "DeclareTextFontCommand", "DeclareOldFontCommand",
)
PRIMITIVES = ("def", "gdef", "edef", "xdef", "let", "futurelet", "chardef", "mathchardef")
_DECL = "|".join(DECLARATORS)
_PRIM = "|".join(PRIMITIVES)
_L3 = r"cs_(?:g?set|new|undefine|generate_variant)[A-Za-z_]*:[A-Za-z]*"
_ANY_DECLARATION = re.compile(r"\\(?:%s|%s)(?![A-Za-z])|\\%s" % (_DECL, _PRIM, _L3))


def macro_definitions(tex, name):
    pat = (
        r"\\(?:%s)\s*\*?\s*(?:\[[^\]]*\]\s*)?\{?\s*\\%s\s*\}?(?![A-Za-z])"
        r"|\\(?:%s)\s*\\%s(?![A-Za-z])"
        r"|\\%s\s*\\%s(?![A-Za-z])"
    ) % (_DECL, name, _PRIM, name, _L3, name)
    return [m.start() for m in re.finditer(pat, tex)]


def check_macros(tex):
    """tex: the source without comments. Preamble is pinned and body forbids declarations."""
    need(tex.count("\\begin{document}") == 1 and len(re.findall(r"\\begin\s*\{\s*document\s*\}", tex)) == 1,
         "\\begin{document} must occur exactly once")
    need(tex.count("\\end{document}") == 1 and len(re.findall(r"\\end\s*\{\s*document\s*\}", tex)) == 1
         and not tex[tex.index("\\end{document}") + len("\\end{document}"):].strip(),
         "\\end{document} must occur exactly once, with nothing but white space after it")
    need(len(re.findall(r"\\begin\s*\{\s*table\s*\}", tex)) == tex.count("\\begin{table}")
         and len(re.findall(r"\\end\s*\{\s*table\s*\}", tex)) == tex.count("\\end{table}"),
         "whitespace-split \\begin/\\end{table} is forbidden")
    preamble_lines = [ln.rstrip() for ln in tex[:tex.index("\\begin{document}")].split("\n")]
    for name, line in MACRO_DEFS.items():
        need(preamble_lines.count(line) == 1,
             "macro \\%s: the preamble must contain exactly once the line %s" % (name, line))
        need(len(macro_definitions(tex, name)) == 1, "macro \\%s is defined or redefined more than once" % name)
    for name in FIXED_TOKENS:
        need(not macro_definitions(tex, name), "macro \\%s is redefined" % name)
    for label, pat in _FORBIDDEN_PATTERNS:
        need(pat.search(tex) is None,
             "the TeX source contains %s, which can hide or alter printed text" % label)
    pre_norm = "\n".join(ln for ln in preamble_lines if ln.strip())
    pre_sha = hashlib.sha256(pre_norm.encode("ascii")).hexdigest()
    need(pre_sha == PINNED_PREAMBLE_SHA256,
         f"the TeX preamble differs from the pinned preamble (SHA-256 {pre_sha})")
    body = tex[tex.index("\\begin{document}"):]
    found = _ANY_DECLARATION.search(body)
    need(found is None, "a declaration command (%s) stands after \\begin{document}; all macro definitions "
         "belong to the preamble" % (found.group(0) if found else ""))


_LEDGER_MODULE = None


def ledger_module():
    """Load proofs_v2_en/verify_ledgers.py (its rule-table transcriptions) without running it."""
    global _LEDGER_MODULE
    if _LEDGER_MODULE is None:
        path = ROOT / "proofs_v2_en" / "verify_ledgers.py"
        need(path.is_file(), "proofs_v2_en/verify_ledgers.py is missing")
        sys.dont_write_bytecode = True
        spec = importlib.util.spec_from_file_location("abalone223_verify_ledgers", path)
        _LEDGER_MODULE = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_LEDGER_MODULE)
    return _LEDGER_MODULE


def _run_checks(tex_raw, emit, vl=None, gates_src=None, lower_src=None):
    """All checks on one TeX source text. Raises SystemExit("FAIL: ...") at the first failure."""
    need("\r" not in tex_raw, "bare carriage return in TeX source")
    gates_text = gates_src if gates_src is not None else gates_lean
    lower_text = lower_src if lower_src is not None else lower_lean
    tex = strip_tex_comments(tex_raw)
    check_macros(tex)
    VL = vl if vl is not None else ledger_module()
    flat_all = norm(tex)

    def once(pattern, what):
        """The single match of a pattern in the running text (white space normalized); a second copy is rejected."""
        found = list(re.finditer(pattern, flat_all))
        need(len(found) == 1, f"{what}: expected exactly once in the text, found {len(found)} times")
        return found[0]

    def literal_once(literal, what):
        need(flat_all.count(literal) == 1,
             f"{what}: expected exactly once in the text, found {flat_all.count(literal)} times")

    def between(a, b):
        need(tex.count(a) == 1 and tex.count(b) == 1, "markers %s %s" % (a, b))
        return tex[tex.index(a) + len(a):tex.index(b)]

    def table_environment(pos, what, tail=""):
        """The table environment around pos holds one tabular, no other environment, and nothing after it but `tail`."""
        start = tex.rfind("\\begin{table}", 0, pos)
        end = tex.find("\\end{table}", pos)
        need(start >= 0 and end >= 0 and "\\end{table}" not in tex[start:pos], f"{what}: not inside a table environment")
        env = tex[start:end]
        need(len(re.findall(r"\\begin\s*\{[^}]*\}", env)) == 2
             and len(re.findall(r"\\end\s*\{[^}]*\}", env)) == 1
             and len(re.findall(r"\\begin\s*\{\s*tabularx?\s*\}", env)) == 1
             and len(re.findall(r"\\end\s*\{\s*tabularx?\s*\}", env)) == 1
             and re.search(r"\\(?:end)?tabularx?(?![A-Za-z])", env) is None
             and env.count("\\toprule") == 1 and env.count("\\bottomrule") == 1,
             f"{what}: its table environment does not hold exactly one tabular with one \\toprule and one \\bottomrule")
        pre_top = env[:env.index("\\toprule")]
        need("&" not in pre_top and "\\\\" not in pre_top,
             f"{what}: cell separator or row break stands before \\toprule")
        need(re.search(r"\\bottomrule\n\\end\{tabularx?\}\n" + re.escape(tail) + r"$", env) is not None,
             f"{what}: text stands between the \\bottomrule of its tabular and \\end{{table}}")

    def extract_table_body(label_name):
        marker = r"\label{" + label_name + "}"
        need(tex.count(marker) == 1, f"table label {label_name} count != 1")
        pos = tex.index(marker)
        table_environment(pos, f"table {label_name}")
        m_mid = tex.index(r"\midrule", pos)
        m_bot = tex.index(r"\bottomrule", m_mid)
        head = tex[pos:m_mid]
        need(head.count(r"\toprule") == 1 and head.count("\\\\") == 1
             and len(re.findall(r"\\begin\s*\{\s*tabularx?\s*\}", head)) == 1,
             f"table {label_name}: the lines before its \\midrule are not one tabular with one header row")
        hdr = head[head.index(r"\toprule") + len(r"\toprule"):]
        hdr_lines = [ln.strip() for ln in hdr.splitlines() if ln.strip()]
        need(len(hdr_lines) == 1 and hdr_lines[0].endswith("\\\\") and "\\\\" not in hdr_lines[0][:-2]
             and all(tok not in hdr_lines[0] for tok in ("\\mv{", "\\pos{", "\\ej{")),
             f"table {label_name}: header region between \\toprule and \\midrule is not one plain header row: {hdr_lines!r}")
        need(tex.startswith("\n\\end{tabular", m_bot + len(r"\bottomrule")),
             f"table {label_name}: its \\bottomrule is not followed by the end of its tabular")
        return tex[m_mid + len(r"\midrule"):m_bot].strip()

    def data_rows(label_name, what):
        """The lines of a table body, each ending with exactly one row end \\\\ (which is removed)."""
        rows = []
        for line in extract_table_body(label_name).splitlines():
            line = line.strip()
            if not line:
                continue
            need(line.endswith("\\\\") and not line.endswith("\\\\\\"), f"{what}: row does not end with \\\\: {line!r}")
            rows.append(line[:-2].strip())
        return rows

    def need_cells(cells, shape, ctx, universe=CELLS):
        """Cells named in a condition: cells of `universe` that Black's shape does not occupy."""
        for c in cells:
            need(c in universe and c not in shape,
                 f"{ctx}: the condition names the cell {c}, which is not a cell Gray can hold beside Black {shape}")

    def need_triple(w, shape, ctx, universe=CELLS):
        need(len(w) == 3 and "".join(sorted(set(w))) == w, f"{ctx}: {w} is not three distinct cells in alphabetical order")
        need_cells(w, shape, ctx, universe)

    def need_geometry(shape, x, y, ctx):
        """A printed move token, checked before any branch is selected: a straight group of Black's
        shape, every cell translated by the same unit step, onto the board and not onto Black."""
        verify_directional_move(shape, "", x, y, allow_push=False, check_legal=False, ctx=ctx)

    # ============================================================================
    # T5: Table 5 (BR3) vs RBaseGates.braceRule
    # ============================================================================
    src_br = gates_text[gates_text.index("def braceRule"):gates_text.index("/-- 2.5, BR4:")]
    need(norm(src_br) == norm(BRACE_RULE_LEAN), "RBaseGates.braceRule differs from transcription")


    def lean_brace_rule(bl, gr):
        G = lambda c: c in gr
        if bl == "deg":
            if not G("f"): return ("g", "f", False)
            if not G("a") and not (G("b") and G("c")): return ("d", "a", False)
            if not G("h"): return ("d", "h", False)
            return ("g", "c", False)
        if bl == "bde":
            if not G("f"): return ("de", "ef", False)
            if not G("g"): return ("de", "ef", True)
            return ("be", "eh", False) if G("a") else ("b", "a", False)
        if bl == "bdf":
            if not G("e"): return ("b", "e", False)
            return ("b", "c", False) if (G("h") and G("i")) else ("bf", "fj", False)
        if bl == "cdf":
            if G("a") and G("e"): return ("c", "b", False) if G("g") else ("c", "g", False)
            return ("cf", "fi", False)
        if bl == "ade":
            if G("c") and G("f"): return ("de", "ef", True) if not G("g") else ("a", "b", False)
            return ("ae", "ei", False)
        if bl == "adf":
            return ("a", "e", False) if not G("e") else ("a", "b", False)
        if bl == "cde":
            if not G("f"): return ("c", "f", False)
            if not G("g") and not (G("a") and G("b")): return ("de", "ef", True)
            if G("b"): return ("c", "g", False)
            if gr == "fgj": return ("de", "hi", False)
            return ("c", "b", False)
        raise SystemExit("FAIL: unknown brace shape " + bl)


    def parse_t5_cond(expr, shape, ctx):
        """A Table 5 condition on Gray's cells; every cell it names must lie outside Black's shape."""
        expr = expr.strip()
        m = re.fullmatch(r"\\\(([a-j])\\\) empty", expr)
        if m:
            c = m.group(1)
            need_cells(c, shape, ctx)
            return lambda gr, c=c: c not in gr
        m = re.fullmatch(r"\\\(([a-j])\\\) or \\\(([a-j])\\\) empty", expr)
        if m:
            c1, c2 = m.groups()
            need_cells(c1 + c2, shape, ctx)
            return lambda gr, c1=c1, c2=c2: (c1 not in gr) or (c2 not in gr)
        m = re.fullmatch(r"Gray holds \\\(([a-j]+)\\\), \\\(([a-j])\\\) empty", expr)
        if m:
            cs, e = m.groups()
            need_cells(cs + e, shape, ctx)
            return lambda gr, cs=cs, e=e: all(c in gr for c in cs) and (e not in gr)
        m = re.fullmatch(r"\\\(([a-j])\\\) empty, Gray not on both \\\(([a-j]),([a-j])\\\)", expr)
        if m:
            e, c1, c2 = m.groups()
            need_cells(e + c1 + c2, shape, ctx)
            return lambda gr, e=e, c1=c1, c2=c2: (e not in gr) and not (c1 in gr and c2 in gr)
        m = re.fullmatch(r"Gray \\\(=([a-j]{3})\\\)", expr)
        if m:
            w = m.group(1)
            need_triple(w, shape, ctx)
            return lambda gr, w=w: gr == w
        m = re.fullmatch(r"\\\(([a-j])\\\) or both \\\(([a-j]{2})\\\)", expr)
        if m:
            c1, pair = m.groups()
            need_cells(c1 + pair, shape, ctx)
            return lambda gr, c1=c1, pair=pair: (c1 in gr) or (pair[0] in gr and pair[1] in gr)
        m = re.fullmatch(r"Gray (?:holds|has) \\\(([a-j]+)\\\)", expr)
        if m:
            cs = m.group(1)
            need_cells(cs, shape, ctx)
            return lambda gr, cs=cs: all(c in gr for c in cs)
        m = re.fullmatch(r"both \\\(([a-j]{2})\\\)", expr)
        if m:
            pair = m.group(1)
            need_cells(pair, shape, ctx)
            return lambda gr, pair=pair: (pair[0] in gr) and (pair[1] in gr)
        raise SystemExit("FAIL: unknown Table 5 condition: " + repr(expr))


    def parse_t5_clauses(col, shape, ctx):
        col = col.strip()
        if col == "none":
            return []
        out = []
        for part in col.split(";"):
            part = part.strip()
            if part.startswith("else "):
                part = part[5:].strip()
            m = re.fullmatch(r"\\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\)\s+if\s+(.+)", part)
            need(m is not None, f"Table 5 clause: {part!r}")
            need_geometry(shape, m.group(1), m.group(2), f"{ctx}, move {m.group(1)}->{m.group(2)}")
            out.append((parse_t5_cond(m.group(3), shape, ctx), (m.group(1), m.group(2))))
        return out


    BLOCKADE_REPS = {
        ("ade", "bcf"), ("cde", "bfg"),
        *{("adf", "".join(sorted(("e", x, y))))
          for x in ("b", "h") for y in CELLS if y not in "adfe" and y != x},
    }
    t5_rules = {}
    for line in data_rows("br:rule", "Table 5"):
        cols = [c.strip() for c in line.split("&")]
        need(len(cols) == 4, f"Table 5 row columns: {line}")
        sh = re.fullmatch(r"\\\(([a-j]{3})\\\)", cols[0])
        need(sh is not None, f"Table 5 shape: {cols[0]}")
        shape = sh.group(1)
        w1_cl = parse_t5_clauses(cols[1], shape, f"Table 5 {shape} W1 column")
        dm = re.fullmatch(r"\\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\)", cols[2])
        need(dm is not None, f"Table 5 default: {cols[2]}")
        default_mv = (dm.group(1), dm.group(2))
        need_geometry(shape, default_mv[0], default_mv[1], f"Table 5 {shape} default move")
        exc_cl = parse_t5_clauses(cols[3], shape, f"Table 5 {shape} exception column")
        need(shape not in t5_rules, f"Table 5 shape {shape} is listed twice")
        t5_rules[shape] = (w1_cl, exc_cl, default_mv)

    need(list(t5_rules.keys()) == ["deg", "bde", "bdf", "cdf", "ade", "adf", "cde"], f"Table 5 shapes: {list(t5_rules)}")
    t5_checked = 0
    t5_arrivals = []   # (shape, gr, column that applied, arrival Black, arrival Gray): judged after T6
    t5_used = set()
    for shape, (w1_cl, exc_cl, default_mv) in t5_rules.items():
        rest = [c for c in CELLS if c not in shape]
        for gr_t in combinations(rest, 3):
            gr = "".join(gr_t)
            if has_w0(shape, gr) or (shape, gr) in BLOCKADE_REPS:
                continue
            mv, col_used = None, None
            for k, (cond, m_) in enumerate(w1_cl):
                if cond(gr):
                    mv, col_used = m_, ("W1", k)
                    break
            if mv is None:
                for k, (cond, m_) in enumerate(exc_cl):
                    if cond(gr):
                        mv, col_used = m_, ("exception", k)
                        break
            if mv is None:
                mv, col_used = default_mv, ("default", 0)
            lx, ly, lpush = lean_brace_rule(shape, gr)
            need(mv == (lx, ly), f"T5 {shape}/{gr}: paper {mv} vs Lean {(lx, ly)}")
            nbl, ngr, ej = verify_directional_move(shape, gr, mv[0], mv[1], allow_push=lpush, check_legal=True, ctx=f"T5 {shape}/{gr}")
            need(not ej, f"T5 {shape}/{gr}: the move ejects")
            t5_arrivals.append((shape, gr, col_used[0], nbl, ngr))
            t5_used.add((shape,) + col_used)
            t5_checked += 1
    need(t5_checked == 174, f"T5 count {t5_checked}")
    for shape, (w1_cl, exc_cl, default_mv) in t5_rules.items():
        for col_name, n_clauses in (("W1", len(w1_cl)), ("exception", len(exc_cl)), ("default", 1)):
            for k in range(n_clauses):
                need((shape, col_name, k) in t5_used,
                     f"Table 5 {shape}: clause {k + 1} of the {col_name} column applies at none of the 174 turns (dead text)")
    emit(f"T5 ok: Table 5 (BR3) agrees with RBaseGates.braceRule on all {t5_checked} non-blockade non-W0 framed turns")

    # ============================================================================
    # T6: Table 6 (Seven gates) vs RBaseGates.gates
    # ============================================================================
    src_gates = gates_text[gates_text.index("def gates : List Gate :="):gates_text.index("def gateAt")]
    need(norm(src_gates) == norm(GATES_LEAN_BLOCK), "RBaseGates.gates differs from transcription")

    LEAN_GATES = [
        ("ace", 1, lambda gr: gr not in ("bgj", "gij")),
        ("afi", 1, lambda gr: "e" in gr and "d" not in gr and "h" not in gr),
        ("abf", 1, lambda gr: "c" in gr or "g" in gr),
        ("abe", 2, lambda gr: "d" in gr or gr == "cfg"),
        ("aej", 2, lambda gr: gr != "bgi"),
        ("aeh", 3, lambda gr: gr not in ("bfj", "cfi", "cgj")),
        ("bei", 3, lambda gr: gr != "cgj"),
    ]


    def parse_t6_cond(txt, shape):
        txt = txt.strip()
        ctx = f"Table 6 gate {shape}"
        if txt.startswith("not "):
            need(re.fullmatch(r"not \\\(([a-j]{3})\\\)(?:,\s*\\\(([a-j]{3})\\\))*", txt) is not None,
                 f"T6 not-cond with text outside the list of triples: {txt!r}")
            ws = re.findall(r"\\\(([a-j]{3})\\\)", txt)
            need(len(ws) >= 1 and len(set(ws)) == len(ws), f"T6 not-cond: {txt}")
            for w in ws:
                need_triple(w, shape, ctx)
            return lambda gr, ws=set(ws): gr not in ws
        m = re.fullmatch(r"\\\(([a-j])\\\) Gray, \\\(([a-j])\\\) and \\\(([a-j])\\\) empty", txt)
        if m:
            g1, e1, e2 = m.groups()
            need_cells(g1 + e1 + e2, shape, ctx)
            return lambda gr, g1=g1, e1=e1, e2=e2: (g1 in gr) and (e1 not in gr) and (e2 not in gr)
        m = re.fullmatch(r"\\\(([a-j])\\\) or \\\(([a-j])\\\) Gray", txt)
        if m:
            c1, c2 = m.groups()
            need_cells(c1 + c2, shape, ctx)
            return lambda gr, c1=c1, c2=c2: (c1 in gr) or (c2 in gr)
        m = re.fullmatch(r"\\\(([a-j])\\\) Gray, or exactly \\\(([a-j]{3})\\\)", txt)
        if m:
            c1, w = m.groups()
            need_cells(c1, shape, ctx)
            need_triple(w, shape, ctx)
            return lambda gr, c1=c1, w=w: (c1 in gr) or (gr == w)
        raise SystemExit("FAIL: unknown Table 6 condition: " + repr(txt))


    t6_rows = []
    for line in data_rows("br:gates", "Table 6"):
        cols = [c.strip() for c in line.split("&")]
        need(len(cols) == 4, f"Table 6 columns: {line}")
        need(re.fullmatch(r"[1-3]", cols[0]) is not None, f"Table 6 height: {cols[0]!r}")
        h = int(cols[0])
        gm = re.fullmatch(r"\\\(\\langle ([a-j]{3})\\rangle\\\)", cols[1])
        need(gm is not None, f"Table 6 gate: {cols[1]}")
        t6_rows.append((gm.group(1), h, parse_t6_cond(cols[2], gm.group(1))))

    need(len(t6_rows) == 7, f"Table 6 row count {len(t6_rows)}")
    t6_pairs = 0
    for (ps, ph, pcond), (ls, lh, lcond) in zip(t6_rows, LEAN_GATES):
        need((ps, ph) == (ls, lh), f"T6 header {(ps, ph)} vs Lean {(ls, lh)}")
        rest = [c for c in CELLS if c not in ps]
        for gr_t in combinations(rest, 3):
            gr = "".join(gr_t)
            need(pcond(gr) == lcond(gr), f"T6 cond mismatch at {ps}/{gr}")
            t6_pairs += 1
    need(t6_pairs == 7 * 35, f"T6 pair count {t6_pairs}")
    emit(f"T6 ok: Table 6 (seven gates) agrees with RBaseGates.gates on all {t6_pairs} (gate, Gray triple) pairs")

    # Closing-region predicates (derived from RBaseGates.preBlockRows + RBaseGates.gates).
    # All three pre-blockade lists (ade, cde, adf) are read from the Lean source.
    need(gates_text.count("def preBlockRows") == 1 and gates_text.count("def preBlock (x : Board)") == 1,
         "RBaseGates.preBlockRows not found")
    pb_block = gates_text[gates_text.index("def preBlockRows"):gates_text.index("def preBlock (x : Board)")]
    need(norm(pb_block) == norm(PREBLOCK_ROWS_LEAN), "RBaseGates.preBlockRows differs from transcription")
    pb_rows = re.findall(r"\(\[([a-j,]+)\], \[((?:\[[a-j,]+\](?:,\s*)?)+)\]\)", pb_block)
    PREBLOCK_LISTS = {w.replace(",", ""): words(body) for w, body in pb_rows}
    need([w.replace(",", "") for w, _ in pb_rows] == ["ade", "cde", "adf"]
         and [len(PREBLOCK_LISTS[s]) for s in ("ade", "cde", "adf")] == [4, 6, 16]
         and all(len(set(v)) == len(v) for v in PREBLOCK_LISTS.values()),
         f"RBaseGates.preBlockRows is not the three lists of 4, 6 and 16 triples: {PREBLOCK_LISTS}")
    lean16 = PREBLOCK_LISTS["adf"]
    PREBLOCKS = {s: set(v) for s, v in PREBLOCK_LISTS.items()}
    # BR4 in Section 3.2 prints the lists of ade and cde and the numbers of representatives and states.
    # The whole item is fixed text around the two lists and the two numbers, and it is printed once.
    br4_found = list(re.finditer(
        re.escape("\\item[BR4 (pre-blockades).] A \\emph{pre-blockade} is an admissible Gray triple from which Gray "
                  "completes a blockade in one move; only non-sturdy shapes have them (")
        + r"(\d+) representatives, (\d+) states\): "
        r"Gray \\\(([a-j,]+)\\\) against \\\(ade\\\); \\\(([a-j,]+)\\\) against \\\(cde\\\); "
        r"sixteen against \\\(adf\\\) \(Appendix~\\ref\{app:adf\}\)\. "
        + re.escape("At an admissible Gray turn of braced Black that is not a pre-blockade, after every Gray move "
                    "(pass included) Black braces and is not in a blockade. \\end{description}"), flat_all))
    need(len(br4_found) == 1, "BR4: the item listing the pre-blockade triples of ade and cde was not found exactly once "
         "with its fixed text (found %d times)" % len(br4_found))
    m_br4 = br4_found[0]
    for br4_anchor in ("BR4 (pre-blockades)", "only non-sturdy shapes have them", "against \\(ade\\)", "against \\(cde\\)",
                       "against \\(adf\\) (Appendix~\\ref{app:adf})"):
        literal_once(br4_anchor, "BR4: the phrase %r" % br4_anchor)
    need(m_br4.group(3).split(",") == PREBLOCK_LISTS["ade"],
         f"BR4: printed pre-blockades of ade {m_br4.group(3)} differ from RBaseGates.preBlockRows {PREBLOCK_LISTS['ade']}")
    need(m_br4.group(4).split(",") == PREBLOCK_LISTS["cde"],
         f"BR4: printed pre-blockades of cde {m_br4.group(4)} differ from RBaseGates.preBlockRows {PREBLOCK_LISTS['cde']}")
    pb_states = {(tf_word(fr, s), tf_word(fr, g)) for s, v in PREBLOCK_LISTS.items() for g in v for fr in FRAME_ORDER}
    need((int(m_br4.group(1)), int(m_br4.group(2))) == (sum(len(v) for v in PREBLOCK_LISTS.values()), len(pb_states)),
         f"BR4: printed {m_br4.group(1)} representatives and {m_br4.group(2)} states, computed "
         f"{sum(len(v) for v in PREBLOCK_LISTS.values())} and {len(pb_states)}")
    # Shuttles (Section 3.2 and Appendix D.2) vs RBaseGates.cycles and RBaseGates.cycleRule.
    need(gates_text.count("def cycles :") == 1 and gates_text.count("def cycle (x : Board)") == 1,
         "RBaseGates.cycles not found")
    cyc_block = gates_text[gates_text.index("def cycles :"):gates_text.index("def cycle (x : Board)")]
    need(norm(cyc_block) == norm(CYCLES_LEAN), "RBaseGates.cycles differs from transcription")
    lean_cycles = [
        (b.replace(",", ""), g.replace(",", ""))
        for b, g in re.findall(r"\(\[([a-j,]+)\],\s*\[([a-j,]+)\]\)", cyc_block)
    ]
    need(len(lean_cycles) == 5, f"RBaseGates.cycles has {len(lean_cycles)} entries, expected 5")
    need(gates_text.count("def cycleRule") == 1 and gates_text.count("/-! ## 4. The seven gates -/") == 1,
         "RBaseGates.cycleRule not found")
    cr_block = gates_text[gates_text.index("def cycleRule"):gates_text.index("/-! ## 4. The seven gates -/")]
    need(norm(cr_block) == norm(CYCLE_RULE_LEAN), "RBaseGates.cycleRule differs from transcription")
    m_cr = re.search(r"isWord bl \[([a-j,]+)\] then some \(go \[([a-j,]+)\] \[([a-j,]+)\]\) else none", norm(cr_block))
    need(m_cr is not None, "RBaseGates.cycleRule body not parsed")
    lean_cycle_shape = m_cr.group(1).replace(",", "")
    lean_cycle_mv = (m_cr.group(2).replace(",", ""), m_cr.group(3).replace(",", ""))
    need_geometry(lean_cycle_shape, lean_cycle_mv[0], lean_cycle_mv[1], "RBaseGates.cycleRule")

    m_sh32 = once(
        re.escape(r"\smallskip\noindent\textbf{Two shuttles.} The \emph{end-pair shuttle} has three named Gray turns, K0 ")
        + r"\\\(=\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\), "
        + r"K1 \\\(=\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\) and "
        + r"K2 \\\(=\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\); "
        + re.escape(r"Black's \(a\) and Gray's \(e\) stay throughout. "
                    r"K0 and K1 are the two Gray turns of a cycle of four states, and K2 is an entry state outside that cycle. "
                    r"Black threatens ")
        + r"\\\(\\ej\{([a-j]{2})\}\{([a-j])\}\\\) at K0 and K2\. "
        + r"Gray's escapes are \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) at K0 and \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) at K2; "
        + r"both reach \\\(\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\), "
        + r"where Black answers \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) and reaches K1\. "
        + r"In a frame K1 is \\\(\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\), already a brace foundation; "
        + r"there Gray's \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) \(in the frame \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\)\) "
        + r"is answered by \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) \(in the frame the move \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) of BR3\), "
        + re.escape(r"which returns to K0. Section~\ref{sec:rare} lists every move at the four states of the cycle. "
                    r"In the \emph{four-move shuttle} A0 ")
        + r"\\\(=\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\), "
        + r"A1 \\\(=\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\\\) "
        + re.escape(r"(Black \(a,e\), Gray \(d,f\) stay), at each of these two states each of Gray's seven moves "
                    r"opens a Black ejection, allows W1, or is met by a move to a brace foundation or to the other state. "
                    r"So Black does not lose there. A \emph{foundation} is a \emph{brace foundation} "
                    r"(admissible Gray turn, Black braced, not a pre-blockade; K1 is one) or one of K0, K2, A0, A1."),
        "SH: the Section 3.2 'Two shuttles.' paragraph")
    for sh_anchor in (r"\textbf{Two shuttles.}", r"The \emph{end-pair shuttle} has three named Gray turns",
                      r"In the \emph{four-move shuttle}", "At the Black turns of the four-move shuttle"):
        literal_once(sh_anchor, "SH: the phrase %r" % sh_anchor)
    k0_b, k0_g, k0_t = m_sh32.group(1, 2, 3)
    k1_b, k1_g, k1_t = m_sh32.group(4, 5, 6)
    k2_b, k2_g, k2_t = m_sh32.group(7, 8, 9)
    sh_ej_p, sh_ej_t = m_sh32.group(10, 11)
    k0_esc = m_sh32.group(12, 13)
    k2_esc = m_sh32.group(14, 15)
    sh_mid_b, sh_mid_g, sh_mid_t = m_sh32.group(16, 17, 18)
    sh32_ans = m_sh32.group(19, 20)
    k1f_b, k1f_g, k1f_t = m_sh32.group(21, 22, 23)
    k1_gmv, k1f_gmv = m_sh32.group(24, 25), m_sh32.group(26, 27)
    k1_bmv, k1f_bmv = m_sh32.group(28, 29), m_sh32.group(30, 31)
    a0_b, a0_g, a0_t = m_sh32.group(32, 33, 34)
    a1_b, a1_g, a1_t = m_sh32.group(35, 36, 37)
    need((k0_t, k1_t, k2_t, a0_t, a1_t) == ("G", "G", "G", "G", "G"), "SH: shuttle states must be Gray turns")
    printed_shuttles = [(k0_b, k0_g), (k1_b, k1_g), (k2_b, k2_g), (a0_b, a0_g), (a1_b, a1_g)]
    need(printed_shuttles == lean_cycles,
         f"SH: printed shuttle states {printed_shuttles} differ from RBaseGates.cycles {lean_cycles}")
    SHUTTLES = dict(zip(("K0", "K1", "K2", "A0", "A1"), printed_shuttles))

    # Replay Section 3.2 end-pair shuttle threats, escapes, answer and K1 frame copy.
    need((sh_ej_t, sh_ej_p) in EJECT_PAIRS
         and sh_ej_p[0] in k0_b and sh_ej_p[1] in k0_b and sh_ej_t in k0_g
         and sh_ej_p[0] in k2_b and sh_ej_p[1] in k2_b and sh_ej_t in k2_g,
         f"SH: printed threat {sh_ej_p}=>{sh_ej_t} not valid at K0 and K2")
    need(sh_mid_t == "B", f"SH: intermediate state turn {sh_mid_t} != B")
    r_k0g, r_k0b, r_k0e = verify_directional_move(k0_g, k0_b, k0_esc[0], k0_esc[1], allow_push=True, check_legal=True, ctx="SH K0 escape")
    r_k2g, r_k2b, r_k2e = verify_directional_move(k2_g, k2_b, k2_esc[0], k2_esc[1], allow_push=True, check_legal=True, ctx="SH K2 escape")
    need(not r_k0e and not r_k2e and (r_k0b, r_k0g) == (sh_mid_b, sh_mid_g) == (r_k2b, r_k2g),
         f"SH: K0/K2 escapes reach {(r_k0b, r_k0g)} and {(r_k2b, r_k2g)}, printed {(sh_mid_b, sh_mid_g)}")
    need_geometry(sh_mid_b, sh32_ans[0], sh32_ans[1], "SH Section 3.2 Black answer")
    need((sh_mid_b, sh32_ans) == (lean_cycle_shape, lean_cycle_mv),
         f"SH: Section 3.2 Black answer {(sh_mid_b, sh32_ans)} differs from RBaseGates.cycleRule {(lean_cycle_shape, lean_cycle_mv)}")
    r_ab, r_ag, r_ae = verify_directional_move(sh_mid_b, sh_mid_g, sh32_ans[0], sh32_ans[1], allow_push=True, check_legal=True, ctx="SH Section 3.2 Black answer")
    need(not r_ae and (r_ab, r_ag) == (k1_b, k1_g), f"SH: Black answer reaches {(r_ab, r_ag)}, expected K1 {(k1_b, k1_g)}")
    k1_frames = [fr for fr in FRAME_ORDER if tf_word(fr, k1_b) == k1f_b and tf_word(fr, k1_g) == k1f_g]
    need(k1f_t == "G" and len(k1_frames) == 1, f"SH: framed K1 {k1f_b}/{k1f_g};{k1f_t} is not a unique symmetry copy of K1")
    k1_fr = k1_frames[0]
    need(tf_move(k1_fr, f"{k1_gmv[0]}->{k1_gmv[1]}") == f"{k1f_gmv[0]}->{k1f_gmv[1]}"
         and tf_move(k1_fr, f"{k1_bmv[0]}->{k1_bmv[1]}") == f"{k1f_bmv[0]}->{k1f_bmv[1]}",
         "SH: framed K1 moves do not match K1 moves under its symmetry frame")
    r_k1g, r_k1b, r_k1e = verify_directional_move(k1_g, k1_b, k1_gmv[0], k1_gmv[1], allow_push=True, check_legal=True, ctx="SH K1 Gray move")
    need(not r_k1e, "SH: K1 Gray move ejects")
    need(lean_brace_rule(tf_word(k1_fr, r_k1b), tf_word(k1_fr, r_k1g))[:2] == k1f_bmv,
         f"SH: framed K1 answer {k1f_bmv} differs from BR3")
    r_k1b2, r_k1g2, r_k1e2 = verify_directional_move(r_k1b, r_k1g, k1_bmv[0], k1_bmv[1], allow_push=True, check_legal=True, ctx="SH K1 Black answer")
    need(not r_k1e2 and (r_k1b2, r_k1g2) == (k0_b, k0_g), f"SH: K1 Black answer reaches {(r_k1b2, r_k1g2)}, expected K0 {(k0_b, k0_g)}")
    need(len(legal_successors(a0_g, a0_b)) == 7 and len(legal_successors(a1_g, a1_b)) == 7,
         "SH: A0 and A1 must each have seven legal Gray moves")

    # Appendix D.2 shuttle prescription sentence.
    m_shd2 = once(
        re.escape("At the Black turns of the four-move shuttle (Black on ")
        + r"\\\(([a-j]{3})\\\) or \\\(([a-j]{3})\\\)\) Black plays the lines of "
        + r"\\\(\\langle ([a-j]{3})\\rangle\\\) and \\\(\\langle ([a-j]{3})\\rangle\\\), "
        + re.escape("and at the Black turn of the end-pair shuttle with Black on ")
        + r"\\\(([a-j]{3})\\\) Black plays \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) "
        + re.escape(r"(Section~\ref{sec:brace})."),
        "SH: the Appendix D.2 shuttle prescription sentence")
    sh_four_shapes = (m_shd2.group(1), m_shd2.group(2))
    sh_four_gates = (m_shd2.group(3), m_shd2.group(4))
    sh_end_shape = m_shd2.group(5)
    sh_end_mv = (m_shd2.group(6), m_shd2.group(7))
    need_geometry(sh_end_shape, sh_end_mv[0], sh_end_mv[1], "SH Appendix D.2 end-pair move")
    need(sh_four_shapes == (a0_b, a1_b) and sh_four_gates == sh_four_shapes,
         f"SH: D.2 four-move shuttle shapes/gates {sh_four_shapes}/{sh_four_gates} differ from A0/A1 {(a0_b, a1_b)}")
    need((sh_end_shape, sh_end_mv) == (lean_cycle_shape, lean_cycle_mv) == (sh_mid_b, sh32_ans),
         f"SH: D.2 end-pair prescription {(sh_end_shape, sh_end_mv)} differs from Section 3.2 / RBaseGates.cycleRule")
    COPY_FRAME = {"left--right": "L", "top--bottom": "H", "half-turn": "R"}


    def permitted_gray(bl, gr):
        if has_w0(gr, bl) or ("e" in gr and "f" in gr):
            return False
        return not any(
            not ej and "e" in ngr and "f" in ngr and not has_w0(nbl, ngr) for ngr, nbl, ej in legal_successors(gr, bl)
        )


    def is_braced_foundation(bl, gr):
        if not permitted_gray(bl, gr):
            return False
        if not ((("e" in bl) ^ ("f" in bl)) and ("d" in bl or "g" in bl)):
            return False
        return not any(tf_word(fr, bl) in PREBLOCKS and tf_word(fr, gr) in PREBLOCKS[tf_word(fr, bl)] for fr in FRAME_ORDER)


    def is_shuttle_named(bl, gr, name, req_fr=None):
        sbl, sgr = SHUTTLES[name]
        frs = (req_fr,) if req_fr else FRAME_ORDER
        return any(tf_word(fr, bl) == sbl and tf_word(fr, gr) == sgr for fr in frs)


    def is_gate_named(bl, gr, gshape, gh=None, req_fr=None):
        if not permitted_gray(bl, gr):
            return False
        gcond = next(c for s, h, c in LEAN_GATES if s == gshape and (gh is None or h == gh))
        frs = (req_fr,) if req_fr else FRAME_ORDER
        return any(tf_word(fr, bl) == gshape and gcond(tf_word(fr, gr)) for fr in frs)


    need(is_braced_foundation(k1f_b, k1f_g), f"SH: framed K1 {k1f_b}/{k1f_g};G is not a brace foundation")
    emit("SH ok: Section 3.2 and Appendix D.2 shuttle states (K0-K2, A0-A1) and end-pair rule agree with RBaseGates.cycles and RBaseGates.cycleRule")

    # Table 5 again: the meaning of its columns (BR3). A move of the W1 column must arrive at a W1
    # (Black on e and f, no Gray W0); the default move and the exceptions must not, and must arrive at
    # a foundation Gray turn (a brace foundation or a shuttle state).
    t5_w1 = t5_foundation = 0
    for shape, gr, col_name, nbl, ngr in t5_arrivals:
        is_w1 = "e" in nbl and "f" in nbl and not has_w0(ngr, nbl)
        if col_name == "W1":
            need(is_w1, f"T5 {shape}/{gr}: the W1 column applies, but the arrival {nbl}/{ngr};G is not a W1 "
                        "(Black on both centre cells and no Gray W0)")
            t5_w1 += 1
        else:
            need(not is_w1 and (is_braced_foundation(nbl, ngr)
                                or any(is_shuttle_named(nbl, ngr, nm) for nm in ("K0", "K2", "A0", "A1"))),
                 f"T5 {shape}/{gr}: the {col_name} move applies, but the arrival {nbl}/{ngr};G is not a foundation Gray turn")
            t5_foundation += 1
    need((t5_w1, t5_foundation) == (97, 77), f"T5 arrivals: {t5_w1} W1 and {t5_foundation} foundation arrivals, expected 97 and 77")
    emit(f"T5 ok: the W1 column arrives at a W1 on all {t5_w1} turns where it applies; "
         f"the default and exception moves arrive at a foundation Gray turn on the other {t5_foundation}")


    def verify_t7_col4_clause(nbl, ngr, clause, ctx):
        """Verify Table 7 Column 4 arrival clause against the actual reached Gray turn (nbl/ngr;G)."""
        clause = clause.strip()
        fr = "I"
        m_cp = re.match(r"(left--right|top--bottom|half-turn) copy of (.+)", clause)
        if m_cp:
            fr = COPY_FRAME[m_cp.group(1)]
            clause = m_cp.group(2).strip()
        m_g = re.fullmatch(r"gate \$\\langle ([a-j]{3})\\rangle\$", clause)
        if m_g:
            need(is_gate_named(nbl, ngr, m_g.group(1), req_fr=fr), f"{ctx}: T7 col4 {clause!r} failed at {nbl}/{ngr}")
            return
        m_b = re.fullmatch(r"brace \$([a-j]{3})\$", clause)
        if m_b:
            need(is_braced_foundation(nbl, ngr) and tf_word(fr, nbl) == m_b.group(1),
                 f"{ctx}: T7 col4 {clause!r} (fr={fr}) failed at {nbl}/{ngr}")
            return
        raise SystemExit(f"FAIL: unhandled Table 7 col4 clause {clause!r} at {ctx}")

    # ============================================================================
    # T7: Table 7 (EE rule) vs EBDefense.eeRule
    # ============================================================================
    src_ee = eb_lean[eb_lean.index("def eeRule"):eb_lean.index("def eShapes")]
    need(norm(src_ee) == norm(EE_RULE_LEAN), "EBDefense.eeRule differs from transcription")


    def lean_ee_rule(bl, gr):
        G = lambda c: c in gr
        if bl == "acd": return ("c", "f") if gr in ("bgj", "gij") else ("d", "e")
        if bl == "ach": return ("a", "e") if gr == "bgj" else ("h", "e")
        if bl == "aci": return ("i", "f") if gr == "bgj" else ("i", "e")
        if bl == "adg": return ("a", "e")
        if bl == "bdg": return ("b", "e")
        if bl == "bdh": return ("h", "e")
        if bl == "bdi": return ("i", "e")
        if bl == "bdj": return ("j", "f")
        if bl == "cdj": return ("c", "f") if (G("a") and G("b")) else ("j", "f")
        if bl == "adh": return ("a", "e") if (gr == "bgj" or (G("b") and G("c"))) else ("h", "e")
        if bl == "cdh":
            if gr in ("bgi", "bij"): return ("dh", "ae")
            if gr == "bgj": return ("c", "f")
            return ("h", "e")
        raise SystemExit("FAIL: unknown EE shape " + bl)


    OUTER = "abcdghij"

    def parse_t7_cond(txt, shape):
        """A Table 7 condition; it may name only outer cells that Black's shape does not occupy."""
        txt = txt.strip()
        ctx = f"Table 7 {shape}"
        m = re.fullmatch(r"Gray is \$([a-j]{3})\$", txt)
        if m:
            w = m.group(1)
            need_triple(w, shape, ctx, OUTER)
            return lambda gr, w=w: gr == w
        m = re.fullmatch(r"Gray is \$([a-j]{3})\$ or \$([a-j]{3})\$", txt)
        if m:
            w1, w2 = m.groups()
            need_triple(w1, shape, ctx, OUTER)
            need_triple(w2, shape, ctx, OUTER)
            need(w1 != w2, f"{ctx}: the triple {w1} is named twice")
            return lambda gr, w1=w1, w2=w2: gr in (w1, w2)
        m = re.fullmatch(r"Gray holds \$([a-j]),([a-j])\$", txt)
        if m:
            c1, c2 = m.groups()
            need_cells(c1 + c2, shape, ctx, OUTER)
            return lambda gr, c1=c1, c2=c2: (c1 in gr) and (c2 in gr)
        m = re.fullmatch(r"Gray is \$([a-j]{3})\$ or holds \$([a-j]),([a-j])\$", txt)
        if m:
            w, c1, c2 = m.groups()
            need_triple(w, shape, ctx, OUTER)
            need_cells(c1 + c2, shape, ctx, OUTER)
            return lambda gr, w=w, c1=c1, c2=c2: gr == w or (c1 in gr and c2 in gr)
        raise SystemExit("FAIL: unknown Table 7 condition: " + repr(txt))


    KE_SET = set()
    for kb, kg in (("abh", "gij"), ("abj", "dhi"), ("ach", "gij"), ("adj", "bhi"), ("adj", "chi"), ("adj", "ghi")):
        for fr in FRAME_ORDER:
            KE_SET.add((tf_word(fr, kb), tf_word(fr, kg)))

    t7_rows = []
    for line in data_rows("tab:ee", "Table 7"):
        cols = [c.strip() for c in line.split("&")]
        need(len(cols) == 4, f"Table 7 columns: {line}")
        sh = re.fullmatch(r"\$([a-j]{3})\$", cols[0])
        need(sh is not None, f"Table 7 shape: {cols[0]}")
        shape = sh.group(1)
        parts = [p.strip() for p in cols[1].split(";")]
        dm = re.fullmatch(r"\$\\mv\{([a-j]+)\}\{([a-j]+)\}\$", parts[0])
        need(dm is not None, f"Table 7 default: {parts[0]}")
        default_mv = (dm.group(1), dm.group(2))
        need_geometry(shape, default_mv[0], default_mv[1], f"Table 7 {shape} default move")
        conds = []
        for p in parts[1:]:
            cm = re.fullmatch(r"if\s+(.+),\s*\$\\mv\{([a-j]+)\}\{([a-j]+)\}\$", p)
            need(cm is not None, f"Table 7 clause: {p}")
            need_geometry(shape, cm.group(2), cm.group(3), f"Table 7 {shape}, move {cm.group(2)}->{cm.group(3)}")
            conds.append((parse_t7_cond(cm.group(1), shape), (cm.group(2), cm.group(3))))
        arr_bl = []
        for s in cols[2].split(";"):
            am = re.fullmatch(r"\$([a-j]{3})\$", s.strip())
            need(am is not None, f"Table 7 col 3 item: {s!r}")
            arr_bl.append(am.group(1))
        arr_cl = [s.strip() for s in cols[3].split(";")]
        need(len(arr_bl) == 1 + len(conds) and len(arr_cl) == 1 + len(conds), f"Table 7 col 3/4 length at {shape}")
        t7_rows.append((shape, default_mv, conds, arr_bl, arr_cl))

    need(len(t7_rows) == 11, f"Table 7 row count {len(t7_rows)}")
    need(EE_SHAPES == [w.replace(",", "") for w in re.findall(r"isWord bl \[([a-j,]+)\]", EE_RULE_LEAN)],
         "EE_SHAPES differs from the shapes of EBDefense.eeRule")
    need([r[0] for r in t7_rows] == EE_SHAPES,
         f"Table 7 shapes {[r[0] for r in t7_rows]} are not the eleven EE shapes, each once and in order")
    t7_pairs = 0
    t7_col4_checked = 0
    for shape, default_mv, conds, arr_bl, arr_cl in t7_rows:
        outer = [c for c in OUTER if c not in shape]
        t7_used = set()
        for gr_t in combinations(outer, 3):
            gr = "".join(gr_t)
            chosen_idx = 0
            mv = default_mv
            for k, (cond, cmv) in enumerate(conds, 1):
                if cond(gr):
                    mv = cmv
                    chosen_idx = k
                    break
            need(mv == lean_ee_rule(shape, gr), f"T7 {shape}/{gr}: paper {mv} vs Lean {lean_ee_rule(shape, gr)}")
            is_excluded = has_w0(shape, gr) or (shape, gr) in KE_SET
            nbl, ngr, ej = verify_directional_move(
                shape, gr, mv[0], mv[1], allow_push=False, check_legal=not is_excluded, ctx=f"T7 {shape}/{gr}"
            )
            need(nbl == arr_bl[chosen_idx], f"T7 {shape}/{gr} col3 arrival {nbl} vs {arr_bl[chosen_idx]}")
            if not is_excluded:
                verify_t7_col4_clause(nbl, ngr, arr_cl[chosen_idx], f"T7 {shape}/{gr}")
                t7_col4_checked += 1
                t7_used.add(chosen_idx)
            t7_pairs += 1
        need(t7_used == set(range(1 + len(conds))),
             f"Table 7 {shape}: a printed clause applies at none of the checked arrivals (dead text): used {sorted(t7_used)}")
    need(t7_pairs == 11 * 10 and t7_col4_checked == 106, f"T7 pair/col4 counts {t7_pairs}/{t7_col4_checked}")
    emit(f"T7 ok: Table 7 (EE rule) agrees with EBDefense.eeRule on all {t7_pairs} outer pairs + col 3 & {t7_col4_checked} col 4 arrivals")

    # ============================================================================
    # T9: Table 9 (SP rule) vs SDefense.spRule
    # ============================================================================
    src_sp = s_lean[s_lean.index("def spRule"):s_lean.index("/-- 2.5: BR3")]
    need(norm(src_sp) == norm(SP_RULE_LEAN), "SDefense.spRule differs from transcription")


    def lean_sp_rule(bl, gr):
        G = lambda c: c in gr
        if bl == "abe": return ("b", "c")
        if bl == "ace":
            if not G("g"): return ("c", "g")
            if not G("d"): return ("a", "d")
            return ("c", "b")
        if bl == "aeh":
            if not G("d"): return ("a", "d")
            if G("j"): return ("ae", "ei")
            return ("eh", "be")
        if bl == "aei":
            if not G("c") and not G("d"): return ("a", "d")
            if not G("h"): return ("i", "h")
            return ("i", "j")
        if bl == "aej":
            if not G("g"): return ("j", "g")
            if G("c"): return ("e", "b")
            return ("ae", "ei")
        if bl == "bce": return ("c", "g") if G("i") else ("b", "a")
        if bl == "bei": return ("be", "eh") if G("j") else ("ei", "ae")
        if bl == "bej": return ("e", "a") if gr == "cfg" else ("be", "eh")
        if bl == "cej": return ("j", "i") if G("b") else ("c", "b")
        raise SystemExit("FAIL: unknown SP shape " + bl)


    def parse_t9_cond(txt, shape, empties):
        """A Table 9 condition, read on the full board: Black holds `shape`, Gray holds the cells of gr.

        A cell named by a condition must lie outside Black's shape; then "empty" and "not Gray" both
        mean that Gray does not hold it. `empties` collects, in order, the cells of the conditions
        "$c$ is empty" of the row; "both are Gray" refers to them: it is read only after exactly two
        such conditions and is true exactly when Gray holds both cells (it is no unconditional fallback).
        """
        txt = txt.strip()
        ctx = f"Table 9 {shape}"
        m = re.fullmatch(r"\$([a-j])\$ is empty", txt)
        if m:
            c = m.group(1)
            need_cells(c, shape, ctx)
            need(c not in empties, f"{ctx}: the cell {c} is tested twice")
            empties.append(c)
            return lambda gr, c=c: c not in shape and c not in gr
        m = re.fullmatch(r"\$([a-j])\$ is Gray", txt)
        if m:
            c = m.group(1)
            need_cells(c, shape, ctx)
            return lambda gr, c=c: c in gr
        m = re.fullmatch(r"both are Gray", txt)
        if m:
            need(len(empties) == 2, f"{ctx}: 'both are Gray' must follow exactly two conditions '$c$ is empty' (found {empties})")
            c1, c2 = empties
            return lambda gr, c1=c1, c2=c2: c1 in gr and c2 in gr
        m = re.fullmatch(r"\$([a-j])\$ is not Gray and \$([a-j])\$ is empty", txt)
        if m:
            c1, c2 = m.groups()
            need_cells(c1 + c2, shape, ctx)
            need(c1 != c2, f"{ctx}: the cell {c1} is named twice")
            return lambda gr, c1=c1, c2=c2: (c1 not in gr) and (c2 not in shape and c2 not in gr)
        m = re.fullmatch(r"Gray is \$([a-j]{3})\$", txt)
        if m:
            w = m.group(1)
            need_triple(w, shape, ctx)
            return lambda gr, w=w: gr == w
        raise SystemExit("FAIL: unknown Table 9 condition: " + repr(txt))


    def parse_t9_rule(col, shape):
        """Return (clauses, eval): eval(gr) is (move, index of the clause that applies); a board at
        which no printed clause applies is a failure."""
        col = col.strip()
        p_mv = r"\$\\mv\{([a-j]+)\}\{([a-j]+)\}\$"
        always = lambda gr: True
        clauses, empties = [], []
        dm = re.fullmatch(p_mv, col)
        if dm:
            clauses.append((always, (dm.group(1), dm.group(2))))
        else:
            for p in (p.strip() for p in col.split(";")):
                # Special "else $i->h$, but $i->j$ if $h$ is Gray"
                m_but = re.fullmatch(r"else\s+" + p_mv + r",\s*but\s+" + p_mv + r"\s+if\s+(.+)", p)
                if m_but:
                    d1, d2, b1, b2, bc = m_but.groups()
                    clauses.append((parse_t9_cond(bc, shape, empties), (b1, b2)))
                    clauses.append((always, (d1, d2)))
                    continue
                m_if = re.fullmatch(r"(?:else\s+)?if\s+(.+),\s*" + p_mv, p)
                if m_if:
                    clauses.append((parse_t9_cond(m_if.group(1), shape, empties), (m_if.group(2), m_if.group(3))))
                    continue
                m_else = re.fullmatch(r"else\s+" + p_mv, p)
                if m_else:
                    clauses.append((always, (m_else.group(1), m_else.group(2))))
                    continue
                raise SystemExit("FAIL: unparsed Table 9 clause: " + repr(p))
        for _, (x, y) in clauses:
            need_geometry(shape, x, y, f"Table 9 {shape}, move {x}->{y}")

        def eval_rule(gr, clauses=clauses):
            for k, (cond, mv) in enumerate(clauses):
                if cond(gr):
                    return mv, k
            raise SystemExit(f"FAIL: Table 9 {shape}: no printed clause applies with Gray on {gr}")

        return clauses, eval_rule


    t9_rows = []
    for line in data_rows("tab:sp", "Table 9"):
        cols = [c.strip() for c in line.split("&")]
        need(len(cols) == 4, f"Table 9 columns: {line}")
        sm = re.fullmatch(r"\$([a-j]{3})\$", cols[0])
        need(sm is not None, f"Table 9 shape: {cols[0]!r}")
        shape = sm.group(1)
        # Column 2: W0 cells + (rem), and nothing else
        m_rem = re.fullmatch(r"(none|\$[a-j]\$(?:, \$[a-j]\$)*) \((\d+)\)", cols[1])
        need(m_rem is not None, f"Table 9 col2 (W0 cells and count): {cols[1]!r}")
        rem_cnt = int(m_rem.group(2))
        w0_cells = set(re.findall(r"\$([a-j])\$", m_rem.group(1)))
        need_cells("".join(sorted(w0_cells)), shape, f"Table 9 {shape} column 2")
        rule_fn = parse_t9_rule(cols[2], shape)
        t9_rows.append((shape, w0_cells, rem_cnt, rule_fn))

    need(len(t9_rows) == 9, f"Table 9 row count {len(t9_rows)}")
    need(SP_SHAPES == [w.replace(",", "") for w in re.findall(r"isWord bl \[([a-j,]+)\]", SP_RULE_LEAN)],
         "SP_SHAPES differs from the shapes of SDefense.spRule")
    need([r[0] for r in t9_rows] == SP_SHAPES,
         f"Table 9 shapes {[r[0] for r in t9_rows]} are not the nine SP shapes, each once and in order")
    t9_pairs = 0
    t9_nonw0 = 0
    BLOCKED_N0 = {("bce", "fgi"), ("cej", "bfi")}
    for shape, w0_cells, rem_cnt, (t9_clauses, rule_fn) in t9_rows:
        rest = [c for c in CELLS if c not in shape and c != "f"]
        nonw0_here = 0
        t9_used = set()
        for g2 in combinations(rest, 2):
            gr = "".join(sorted(("f",) + g2))
            w0_actual = has_w0(shape, gr)
            w0_claimed = any(c in gr for c in w0_cells)
            need(w0_actual == w0_claimed, f"T9 {shape}/{gr} W0 mismatch: actual={w0_actual}, col2={w0_claimed}")
            mv, clause_idx = rule_fn(gr)
            if not w0_actual:
                nonw0_here += 1
                t9_used.add(clause_idx)
            need(mv == lean_sp_rule(shape, gr), f"T9 {shape}/{gr}: paper {mv} vs Lean {lean_sp_rule(shape, gr)}")
            is_legal_check = (not w0_actual) and ((shape, gr) not in BLOCKED_N0)
            verify_directional_move(shape, gr, mv[0], mv[1], allow_push=False, check_legal=is_legal_check, ctx=f"T9 {shape}/{gr}")
            t9_pairs += 1
        need(nonw0_here == rem_cnt, f"T9 {shape} remaining count {nonw0_here} vs {rem_cnt}")
        need(t9_used == set(range(len(t9_clauses))),
             f"Table 9 {shape}: a printed clause applies at none of the non-W0 boards (dead text): used {sorted(t9_used)}")
        t9_nonw0 += nonw0_here
    need(t9_pairs == 9 * 15 and t9_nonw0 == 81, f"T9 totals {t9_pairs}/{t9_nonw0}")
    emit(f"T9 ok: Table 9 (SP rule) agrees with SDefense.spRule on all {t9_pairs} pairs ({t9_nonw0} non-W0)")

    # ============================================================================
    # D.1: 16 pre-blockade triples of adf
    # ============================================================================
    tex16 = check_d1_block(between("% D1-BEGIN", "% D1-END"))
    need(len(lean16) == 16 and tex16 == lean16, "D.1 differs: %s vs %s" % (tex16, lean16))
    need(all("e" in w for w in tex16[:8]) and all("e" not in w for w in tex16[8:]), "D.1 split by e")
    emit("D.1 ok: 16 triples, same order as RBaseGates.preBlockRows")

    # ============================================================================
    # D.2: Table 24 (seven gates moves + col 4 arrival verification)
    # ============================================================================
    src = gates_text[gates_text.index("def gateRule"):gates_text.index("/-! ## Black's move on the board -/")]
    need(norm(src) == norm(GATE_RULE), "RBaseGates.gateRule differs from the transcription in this script")


    def lean_rule(bl, gr):
        G = lambda x: x in gr
        if bl == "ace":
            if not G("f"): return ("c", "f")
            if not G("g"): return ("c", "g")
            if not G("d"): return ("a", "d")
            return ("c", "b")
        if bl == "afi":
            return ("a", "e") if not G("e") else ("a", "d")
        if bl == "abf":
            if not G("e"): return ("a", "e")
            if G("i"): return ("a", "d")
            if G("h"): return ("b", "c")
            return ("ab", "bc")
        if bl == "abe":
            return ("b", "f") if not G("f") else ("b", "c")
        if bl == "aej":
            if G("b") and G("c"): return ("ae", "ei") if G("d") else ("a", "d")
            if G("f") and G("g"): return ("e", "b") if G("c") else ("ae", "ei")
            return ("j", "f") if not G("f") else ("j", "g")
        if bl == "aeh":
            if gr == "cgj": return ("h", "d")
            return ("ae", "ei") if G("f") and G("j") else ("eh", "be")
        if bl == "bei":
            if not G("f"): return ("i", "f")
            return ("be", "eh") if G("j") else ("ei", "ae")
        raise SystemExit("no gate " + bl)


    def condition(text, shape):
        """A Table 24 condition on Gray's cells; every cell it names must lie outside the gate's shape."""
        text = text.strip()
        ctx = f"D.2 gate {shape}"
        if text == "otherwise":
            return lambda gr: True
        m = re.fullmatch(r"\\\(([a-j](?:,[a-j])*)\\\) not Gray", text)
        if m:
            cs = m.group(1).replace(",", "")
            need_cells(cs, shape, ctx)
            need(len(set(cs)) == len(cs), f"{ctx}: a cell is named twice in {text!r}")
            return lambda gr, cs=cs: not any(c in gr for c in cs)
        m = re.fullmatch(r"\\\(([a-j](?:,[a-j])*)\\\) Gray", text)
        if m:
            cs = m.group(1).replace(",", "")
            need_cells(cs, shape, ctx)
            need(len(set(cs)) == len(cs), f"{ctx}: a cell is named twice in {text!r}")
            return lambda gr, cs=cs: all(c in gr for c in cs)
        m = re.fullmatch(r"Gray is \\\(([a-j]{3})\\\)", text)
        if m:
            w = m.group(1)
            need_triple(w, shape, ctx)
            return lambda gr, w=w: gr == w
        raise SystemExit("FAIL: unknown condition %r" % text)


    table = {}
    gate = None
    heights = {}
    D2_STRUCTURE = (
        "", r"\begin{tabularx}{\textwidth}{@{}ll l >{\raggedright\arraybackslash}X@{}}", r"\toprule",
        r"gate & Gray's cells & move & arrival\\", r"\midrule", r"\bottomrule", r"\end{tabularx}",
    )
    check_block_layout("D.2", between("% D2-BEGIN", "% D2-END"), D2_STRUCTURE[:5], D2_STRUCTURE[5:] + ("",))
    table_environment(tex.index("% D2-BEGIN"), "Table 24", "% D2-END\n")
    need(tex[tex.rfind("\\begin{table}", 0, tex.index("% D2-BEGIN")):tex.index("% D2-BEGIN")].count("\\label{tab:gaterule}") == 1,
         "Table 24: the block D2 is not the tabular of the table labelled tab:gaterule")
    for line in between("% D2-BEGIN", "% D2-END").split("\n"):
        if line.strip() in D2_STRUCTURE:
            continue
        cols = line.split("&")
        need(len(cols) == 4, "D.2 row with %d columns: %s" % (len(cols), line))
        head = cols[0].strip()
        g = re.fullmatch(r"\\\(\\langle ([a-j]{3})\\rangle_(\d)\\\)", head)
        need(g is not None or head == "", "D.2 gate cell %r" % head)
        if g:
            need(g.group(1) not in table, "D.2 gate %s is listed twice" % g.group(1))
            gate = g.group(1)
            heights[gate] = int(g.group(2))
            table[gate] = []
        mv = re.fullmatch(r"\\mv\{([a-j]+)\}\{([a-j]+)\}", cols[2].strip())
        need(mv is not None and gate is not None, "D.2 move: " + line)
        need_geometry(gate, mv.group(1), mv.group(2), f"D.2 gate {gate}, move {mv.group(1)}->{mv.group(2)}")
        need(re.search(r"[^\\]\\\\(\[2pt\])?$", cols[3]) is not None, "D.2 row does not end with \\\\ or \\\\[2pt]: " + line)
        arr_txt = re.sub(r"\\\\(\[2pt\])?$", "", cols[3].strip()).strip()
        table[gate].append((condition(cols[1], gate), (mv.group(1), mv.group(2)), arr_txt))

    m = re.search(r"def gates : List Gate :=\n(.*?)\n\ndef gateAt", gates_text, re.S)
    lean_gates = re.findall(r"\u27e8\[([a-j,]+)\],.*?, (\d)\u27e9", m.group(1))
    need([(w.replace(",", ""), int(h)) for w, h in lean_gates] == list(heights.items()),
         "D.2 gates/heights differ from RBaseGates.gates: %s" % heights)

    count = 0
    for bl, lines in table.items():
        rest = [c for c in CELLS if c not in bl]
        for gr in ("".join(x) for x in combinations(rest, 3)):
            printed, arr_txt = next((move, at) for cond, move, at in lines if cond(gr))
            need(printed == lean_rule(bl, gr), "D.2 %s/%s: table %s, Lean %s" % (bl, gr, printed, lean_rule(bl, gr)))
            verify_directional_move(bl, gr, printed[0], printed[1], allow_push=False, check_legal=False, ctx=f"D.2 {bl}/{gr}")
            count += 1
    need(count == 7 * 35, "D.2 count %d" % count)
    need(sum(len(v) for v in table.values()) == 24, "D.2 has %d rule lines, expected 24" % sum(len(v) for v in table.values()))

    # Verify Column 4 (arrival text) on all 247 reachable non-W0 gate-reply incidences,
    # parsing EVERY printed Gray triple, \con{bl}{gr} pair, symmetry copy, and condition!
    def verify_d2_line(gshape, src_h, mv, arr_txt, reached_pairs, idx, gate_lines, gate_turns):
        """Exact full-grammar check of one Table 24 line's Column 4 against its reached (nbl, ngr) set."""
        need(len(reached_pairs) > 0, f"D.2 line {gshape}_{src_h} {mv} has no reached incidences")
        grs = {g for _, g in reached_pairs}
        bls = {b for b, _ in reached_pairs}
        need(len(bls) == 1, f"D.2 line {gshape}_{src_h} {mv} reached multiple Black shapes {bls}")
        nbl = next(iter(bls))

        # 1. W1 [ (Black \(bl\)[; Gray on \(gr\)]) ]
        m = re.fullmatch(
            r"W1(?: \(Black \\\(([a-j]{3})\\\)(?:; Gray on \\\(([a-j]{3})\\\))?\))?", arr_txt
        )
        if m:
            pbl, pgr = m.groups()
            for b, g in reached_pairs:
                need("e" in b and "f" in b and not has_w0(g, b), f"D.2 W1 failed at {b}/{g}")
            if pbl is not None:
                need(nbl == pbl, f"D.2 W1 Black {nbl} vs printed {pbl}")
            if pgr is not None:
                need(grs == {pgr}, f"D.2 W1 Gray set {sorted(grs)} vs printed {{{pgr}}}")
            return

        # 2. brace foundation \(bl\) [ (copy / Gray on ...) ]
        m = re.fullmatch(r"brace foundation \\\(([a-j]{3})\\\)(?: \((.+)\))?", arr_txt)
        if m:
            pbl, note = m.groups()
            need(nbl == pbl, f"D.2 brace Black {nbl} vs printed {pbl}")
            for b, g in reached_pairs:
                need(is_braced_foundation(b, g), f"D.2 brace foundation failed at {b}/{g}")
            if note is not None:
                m_cp = re.fullmatch(r"(left--right|top--bottom|half-turn) copy of \\\(([a-j]{3})\\\)", note)
                m_g2 = re.fullmatch(r"Gray on \\\(([a-j]{3})\\\) or \\\(([a-j]{3})\\\); not a pre-blockade", note)
                m_g1 = re.fullmatch(r"Gray on \\\(([a-j]{3})\\\)", note)
                if m_cp:
                    fr = COPY_FRAME[m_cp.group(1)]
                    need(tf_word(fr, nbl) == m_cp.group(2), f"D.2 brace copy {tf_word(fr, nbl)} vs {m_cp.group(2)}")
                elif m_g2:
                    need(grs == {m_g2.group(1), m_g2.group(2)}, f"D.2 brace Gray {sorted(grs)} vs {m_g2.groups()}")
                elif m_g1:
                    need(grs == {m_g1.group(1)}, f"D.2 brace Gray {sorted(grs)} vs {m_g1.group(1)}")
                else:
                    raise SystemExit(f"FAIL: unhandled D.2 brace note {note!r}")
            return

        # 3. brace foundation, <frame> copy of \(\con{b0}{g0}\) (Gray on \(g_unr\) gives \(\con{b1}{g1}\), which is not reached from an admissible gate)
        m = re.fullmatch(
            r"brace foundation, (left--right|top--bottom|half-turn) copy of \\\(\\con\{([a-j]{3})\}\{([a-j]{3})\}\\\) "
            r"\(Gray on \\\(([a-j]{3})\\\) gives \\\(\\con\{([a-j]{3})\}\{([a-j]{3})\}\\\), "
            r"which is not reached from an admissible gate\)",
            arr_txt,
        )
        if m:
            fr_lbl, b0, g0, g_unr, b1, g1 = m.groups()
            fr = COPY_FRAME[fr_lbl]
            for b, g in reached_pairs:
                need(is_braced_foundation(b, g), f"D.2 brace copy failed at {b}/{g}")
            need({(tf_word(fr, b), tf_word(fr, g)) for b, g in reached_pairs} == {(b0, g0)},
                 f"D.2 brace copy set mismatch vs ({b0}, {g0})")
            # The triple named as unreached must be a Gray triple of THIS line (first line of the gate
            # whose condition it meets, Black without W0) that no admissible turn of the gate reaches.
            need(len(set(g_unr)) == 3 and "".join(sorted(g_unr)) == g_unr and not (set(g_unr) & set(gshape)),
                 f"D.2 unreached note: {g_unr} is not a Gray triple beside {gshape}")
            first = next((i for i, (cond, _, _) in enumerate(gate_lines) if cond(g_unr)), None)
            need(first == idx, f"D.2 unreached note: Gray on {g_unr} does not belong to this line (it is read on line {first} of the gate, not {idx})")
            need(not has_w0(gshape, g_unr), f"D.2 unreached note: Black has W0 against Gray on {g_unr}")
            need(g_unr not in gate_turns, f"D.2 unreached note: Gray on {g_unr} IS reached from an admissible {gshape} gate turn")
            ubl, ugr, uej = verify_directional_move(gshape, g_unr, mv[0], mv[1], allow_push=False, check_legal=True, ctx="D.2 unreached")
            need(not uej and (tf_word(fr, ubl), tf_word(fr, ugr)) == (b1, g1),
                 f"D.2 unreached image {(tf_word(fr, ubl), tf_word(fr, ugr))} vs ({b1}, {g1})")
            return

        # 4. shuttle state <S> (Gray on \(g\))
        m = re.fullmatch(r"shuttle state ([AK][0-2]) \(Gray on \\\(([a-j]{3})\\\)\)", arr_txt)
        if m:
            sh, pgr = m.groups()
            need(grs == {pgr}, f"D.2 shuttle {sh} Gray {sorted(grs)} vs {{{pgr}}}")
            need(is_shuttle_named(nbl, pgr, sh, "I"), f"D.2 shuttle {sh} failed at {nbl}/{pgr}")
            return

        # 5. <frame> copy of <S> [ (Gray on \(g\)) ]
        m = re.fullmatch(r"(left--right|top--bottom|half-turn) copy of ([AK][0-2])(?: \(Gray on \\\(([a-j]{3})\\\)\))?", arr_txt)
        if m:
            fr_lbl, sh, pgr = m.groups()
            fr = COPY_FRAME[fr_lbl]
            if pgr is not None:
                need(grs == {pgr}, f"D.2 shuttle copy {sh} Gray {sorted(grs)} vs {{{pgr}}}")
            for b, g in reached_pairs:
                need(is_shuttle_named(b, g, sh, fr), f"D.2 shuttle copy {sh} ({fr}) failed at {b}/{g}")
            return

        # 6. <S> if Gray is on \(g1\); gate \(\langle gs\rangle_gh\) if Gray is on \(g2\)
        m = re.fullmatch(
            r"([AK][0-2]) if Gray is on \\\(([a-j]{3})\\\); gate \\\(\\langle ([a-j]{3})\\rangle_(\d)\\\) if Gray is on \\\(([a-j]{3})\\\)",
            arr_txt,
        )
        if m:
            sh, g1, gs, gh_s, g2 = m.groups()
            gh = int(gh_s)
            need(gh < src_h, f"D.2 gate height {gh} not < {src_h}")
            need(grs == {g1, g2}, f"D.2 split Gray {sorted(grs)} vs {{{g1}, {g2}}}")
            need(is_shuttle_named(nbl, g1, sh, "I"), f"D.2 split shuttle {sh} failed at {nbl}/{g1}")
            need(is_gate_named(nbl, g2, gs, gh, "I"), f"D.2 split gate <{gs}>_{gh} failed at {nbl}/{g2}")
            return

        # 7. gate \(\langle gs\rangle_gh\), or <S> if Gray is on \(g1\)
        m = re.fullmatch(
            r"gate \\\(\\langle ([a-j]{3})\\rangle_(\d)\\\), or ([AK][0-2]) if Gray is on \\\(([a-j]{3})\\\)",
            arr_txt,
        )
        if m:
            gs, gh_s, sh, g1 = m.groups()
            gh = int(gh_s)
            need(gh < src_h, f"D.2 gate height {gh} not < {src_h}")
            need(g1 in grs, f"D.2 conditional shuttle Gray {g1} not reached in {sorted(grs)}")
            for b, g in reached_pairs:
                if g == g1:
                    need(is_shuttle_named(b, g, sh, "I"), f"D.2 conditional shuttle {sh} failed at {b}/{g}")
                else:
                    need(is_gate_named(b, g, gs, gh, "I"), f"D.2 conditional gate <{gs}>_{gh} failed at {b}/{g}")
            return

        # 8. <frame> copy/copies of gate \(\langle gs\rangle_gh\) [ (\(\con{b}{g}\), ...) ]
        m = re.fullmatch(
            r"(left--right|top--bottom|half-turn) cop(?:y|ies) of gate \\\(\\langle ([a-j]{3})\\rangle_(\d)\\\)(?: \((.+)\))?",
            arr_txt,
        )
        if m:
            fr_lbl, gs, gh_s, con_list = m.groups()
            fr, gh = COPY_FRAME[fr_lbl], int(gh_s)
            need(gh < src_h, f"D.2 gate height {gh} not < {src_h}")
            for b, g in reached_pairs:
                need(is_gate_named(b, g, gs, gh, fr), f"D.2 gate copy <{gs}>_{gh} ({fr}) failed at {b}/{g}")
            if con_list is not None:
                parts = [p.strip() for p in con_list.split(",")]
                parsed = set()
                for p in parts:
                    mc = re.fullmatch(r"\\\(\\con\{([a-j]{3})\}\{([a-j]{3})\}\\\)", p)
                    need(mc is not None, f"D.2 bad \\con item {p!r}")
                    parsed.add((mc.group(1), mc.group(2)))
                actual = {(tf_word(fr, b), tf_word(fr, g)) for b, g in reached_pairs}
                need(actual == parsed, f"D.2 gate copy \\con set {sorted(actual)} vs printed {sorted(parsed)}")
            return

        raise SystemExit(f"FAIL: unhandled D.2 col4 text: {arr_txt!r}")


    d2_incidences = 0
    d2_reached = {(gshape, idx): set() for gshape, _, _ in LEAN_GATES for idx in range(len(table[gshape]))}
    d2_turns = {gshape: set() for gshape, _, _ in LEAN_GATES}
    for gshape, gh, gcond in LEAN_GATES:
        rest = [c for c in CELLS if c not in gshape]
        for gr_t in combinations(rest, 3):
            gr = "".join(gr_t)
            if not gcond(gr) or not permitted_gray(gshape, gr):
                continue
            if is_braced_foundation(gshape, gr) or any(is_shuttle_named(gshape, gr, s) for s in SHUTTLES):
                continue
            for ngr, nbl, ej in legal_successors(gr, gshape):
                need(not ej, f"D.2 ejection at admissible gate {gshape}/{gr}")
                if has_w0(nbl, ngr):
                    continue
                need(nbl == gshape, f"D.2 non-W0 centre push at {gshape}/{gr}")
                d2_turns[gshape].add(ngr)
                for idx, (cond, printed, arr_txt) in enumerate(table[gshape]):
                    if cond(ngr):
                        nbl2, ngr2, ej2 = verify_directional_move(
                            gshape, ngr, printed[0], printed[1], allow_push=False, check_legal=True, ctx=f"D.2 inc {gshape}/{ngr}"
                        )
                        need(not ej2, "D.2 unexpected ejection")
                        d2_reached[(gshape, idx)].add((nbl2, ngr2))
                        d2_incidences += 1
                        break
    need(d2_incidences == 247, f"D.2 arrival incidence count {d2_incidences}")
    for gshape, gh, _ in LEAN_GATES:
        for idx, (_, mv, arr_txt) in enumerate(table[gshape]):
            verify_d2_line(gshape, gh, mv, arr_txt, d2_reached[(gshape, idx)], idx, table[gshape], d2_turns[gshape])
    emit(
        f"D.2 ok: 7 gates with heights, {count} pairs agree with RBaseGates.gateRule; "
        f"all {d2_incidences} reachable incidences & all 24 Table 24 arrival lines (every printed triple/condition) verified"
    )

    # ============================================================================
    # D.3: Table 25 (50-row lower-bound table) vs LowerHuman.rows
    # ============================================================================
    need(lower_text.count("def rows :") == 1 and lower_text.count("def board (bl gr") == 1,
         "LowerHuman.rows not found")
    block = lower_text[lower_text.index("def rows :"):lower_text.index("def board (bl gr")]
    need(norm(block) == norm(LOWER_ROWS_LEAN), "LowerHuman.rows differs from transcription")
    lean_rows = [tuple(w.replace(",", "") for w in r)
                 for r in re.findall(r"\(\[([a-j,]+)\], \[([a-j,]+)\], \[([a-j,]+)\]\)", block)]
    need(len(lean_rows) == 50, "LowerHuman.rows has %d rows" % len(lean_rows))
    cell = re.compile(r"(\d+)&\\texttt\{([a-j]{3})/([a-j]{3});B\}&\\mv\{([a-j]+)\}\{([a-j]+)\}&([^&\\]*)")
    found = {}
    D3_STRUCTURE = (
        "", r"\begin{tabular}{@{}rlll@{\qquad\qquad}rlll@{}}", r"\toprule", r"&state&move&role&&state&move&role\\",
        r"\midrule", r"\bottomrule", r"\end{tabular}",
    )
    check_block_layout("D.3", between("% D3-BEGIN", "% D3-END"), D3_STRUCTURE[:5], D3_STRUCTURE[5:] + ("",))
    table_environment(tex.index("% D3-BEGIN"), "Table 25", "% D3-END\n")
    need(tex[tex.rfind("\\begin{table}", 0, tex.index("% D3-BEGIN")):tex.index("% D3-BEGIN")].count("\\label{tab:rows50}") == 1,
         "Table 25: the block D3 is not the tabular of the table labelled tab:rows50")
    d3_line = 0
    for line in between("% D3-BEGIN", "% D3-END").split("\n"):
        if line.strip() in D3_STRUCTURE:
            continue
        cells2 = cell.findall(line)
        rebuilt = "&".join("%s&\\texttt{%s/%s;B}&\\mv{%s}{%s}&%s" % c for c in cells2) + "\\\\"
        need(len(cells2) == 2 and rebuilt == line.strip(), "D.3 line is not two printed rows: %r" % line)
        d3_line += 1
        need([c[0] for c in cells2] == [str(d3_line), str(d3_line + 25)],
             "D.3: printed line %d holds the rows %s and %s, expected %d and %d (rows 1-25 left, 26-50 right, in order)"
             % (d3_line, cells2[0][0], cells2[1][0], d3_line, d3_line + 25))
        for n, bl, gr, x, y, role in cells2:
            need_geometry(bl, x, y, "D.3 row %s" % n)
            need(int(n) not in found, "D.3 row %s twice" % n)
            found[int(n)] = (bl, gr, x, y, role.strip())
    need(sorted(found) == list(range(1, 51)), "D.3 row numbers: %s" % sorted(found))
    t25_sym = {}
    for n in range(1, 51):
        bl, gr, x, y, role = found[n]
        lbl, lgr, lto = lean_rows[n - 1]
        need((bl, gr) == (lbl, lgr), "D.3 row %d state %s/%s vs Lean %s/%s" % (n, bl, gr, lbl, lgr))
        to, ngr, ej = verify_directional_move(
            bl, gr, x, y, allow_push=False, check_legal=True, ctx=f"D.3 row {n}"
        )
        need(not ej and ngr == gr and to == lto, "D.3 row %d arrival %s vs Lean %s" % (n, to, lto))
        need(re.fullmatch(r"(V3|V5|M1|M2) (row|entry|floor)(, root)?", role) is not None, "D.3 row %d role %r" % (n, role))
        need(("root" in role) == (n in (29, 33, 34)), "D.3 row %d root mark" % n)
        for fr in FRAME_ORDER:
            key = (tf_word(fr, bl), tf_word(fr, gr))
            if key not in t25_sym:
                t25_sym[key] = (n, tf_word(fr, to))
    need([found[n][:2] for n in (29, 33, 34)] == [("abh", "deg"), ("ach", "deg"), ("chj", "abd")], "D.3 roots")

    # Verify exact 50/50 first-use tree/role labels in presentation order (V3 -> V5 -> M1 top-down -> M2 top-down)
    def _is_closing_gray(bl, gr):
        if "e" in bl and "f" in bl and not has_w0(gr, bl):
            return True
        if is_braced_foundation(bl, gr):
            return True
        if any(is_shuttle_named(bl, gr, s) for s in SHUTTLES):
            return True
        return any(is_gate_named(bl, gr, gs, gh) for gs, gh, _ in LEAN_GATES)


    first_use = {}
    def _record_use(n, tree, kind):
        if n not in first_use:
            first_use[n] = f"{tree} {kind}"


    def _visit_gray_node(tree, bl, gr, is_floor):
        need(not has_w0(gr, bl), f"D.3 Gray node {bl}/{gr} has Gray W0")
        for ngr, nbl, ej in legal_successors(gr, bl):
            need(not ej, f"D.3 unexpected ejection at {bl}/{gr}")
            if has_w0(nbl, ngr):
                continue
            need((nbl, ngr) in t25_sym, f"D.3 missing Table 25 reply for {nbl}/{ngr}")
            rn, to = t25_sym[(nbl, ngr)]
            if is_floor:
                need(not has_w0(ngr, to), f"D.3 floor reply row {rn} allows Gray W0")
                _record_use(rn, tree, "floor")
            elif _is_closing_gray(to, ngr):
                _record_use(rn, tree, "entry")
            else:
                _record_use(rn, tree, "row")


    _visit_gray_node("V3", "aci", "bef", True)
    _visit_gray_node("V5", "abj", "efg", False)
    for _b, _g in (("abi", "def"), ("abi", "fgh"), ("bdj", "egi")):
        _visit_gray_node("V5", _b, _g, True)
    for _b, _g in (("abh", "deg"), ("ach", "deg")):
        _record_use(t25_sym[(_b, _g)][0], "M1", "row")
    _visit_gray_node("M1", "afh", "deg", False)
    _visit_gray_node("M1", "abh", "cde", False)
    _visit_gray_node("M1", "abh", "cde", True)
    _record_use(t25_sym[("chj", "abd")][0], "M2", "row")
    _visit_gray_node("M2", "fhj", "abd", False)
    _visit_gray_node("M2", "fgh", "ade", False)
    _visit_gray_node("M2", "bgh", "dei", False)
    _visit_gray_node("M2", "fgh", "dej", True)

    for n in range(1, 51):
        printed_role = found[n][4].replace(", root", "")
        need(first_use.get(n) == printed_role, f"D.3 row {n} role {printed_role!r} vs computed first-use {first_use.get(n)!r}")
    emit("D.3 ok: 50 rows agree with LowerHuman.rows (directional pairing, no push, roots 29/33/34, exact 50/50 first-use tree/role)")

    kinds = [found[n][4].split()[1].rstrip(",") for n in range(1, 51)]
    need((kinds.count("row"), kinds.count("entry"), kinds.count("floor")) == (11, 13, 26), "D.3 role counts %s" % kinds)
    need("(11 row moves, 13 entries, 26 floor replies)" in tex, "D.3 role sentence")
    MIRROR = SYMS["L"]
    flip = lambda w: "".join(sorted(MIRROR[c] for c in w))
    flip_move = lambda w: "".join(MIRROR[c] for c in w)
    m_mir = once(
        re.escape("Three rows are used a second time, through their left--right mirror images in the tree M2: rows ")
        + r"(\d+) and (\d+) as the row moves \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) at \\\(\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{B\}\\\) "
        + r"and \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) at \\\(\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{B\}\\\), "
        + r"and row (\d+) as the entry \\\(\\mv\{([a-j]+)\}\{([a-j]+)\}\\\) at \\\(\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{B\}\\\); "
        + r"row (\d+) also answers a Gray move at a floor\.",
        "D.3: the mirror-image sentence of Appendix D.3")
    r_m1, r_m2 = int(m_mir.group(1)), int(m_mir.group(2))
    r_m3, r_m4 = int(m_mir.group(11)), int(m_mir.group(16))
    mir_specs = (
        (r_m1, (m_mir.group(5), m_mir.group(6)), (m_mir.group(3), m_mir.group(4))),
        (r_m2, (m_mir.group(9), m_mir.group(10)), (m_mir.group(7), m_mir.group(8))),
        (r_m3, (m_mir.group(14), m_mir.group(15)), (m_mir.group(12), m_mir.group(13))),
    )
    need({r_m1, r_m2, r_m3} == {20, 21, 23} and r_m4 == 40,
         f"D.3: mirror sentence cites rows {r_m1}, {r_m2}, {r_m3} and {r_m4}, expected 20, 23, 21 and 40")
    for n, state, move in mir_specs:
        need(n in found, f"D.3 mirror row {n} not in Table 25")
        bl, gr, x, y, role = found[n]
        need((flip(bl), flip(gr)) == state and (flip_move(x), flip_move(y)) == move,
             f"D.3 mirror of row {n}: computed {(flip(bl), flip(gr), flip_move(x), flip_move(y))}, printed {state + move}")
        need(role.endswith("floor"), f"D.3 row {n} is listed as a floor reply")
    need(found[r_m4][:4] == ("fgh", "dei", "f", "b") and found[r_m4][4] == "M2 row", f"D.3 row {r_m4}")
    emit("D.3 ok: role counts 11/13/26; mirror images of rows 20, 21, 23 and row 40 bound to their printed IDs")

    # ============================================================================
    # L: the rule tables transcribed in proofs_v2_en/verify_ledgers.py
    # ============================================================================
    need(VL.EJECT_PAIRS == EJECT_PAIRS and VL.SYMS == SYMS, "L: ejection entries or symmetries differ")
    need(VL.SEVEN_SHAPES == list(t5_rules) and VL.EE_SHAPES == EE_SHAPES and VL.SP_SHAPES == SP_SHAPES, "L: shape lists differ")
    need(VL.PREBLOCKS == PREBLOCKS and VL.SHUTTLES == SHUTTLES and VL.BLOCKADE_REPS == BLOCKADE_REPS,
         "L: pre-blockades, shuttles or blockades differ")
    # Exhaustive binding of VL.shuttle_answer across every non-W0 Black turn reachable in one Gray move from K0-K2, A0-A1.
    sh_bound, sh_distinct = 0, set()
    for nm, (sbl, sgr) in SHUTTLES.items():
        need(permitted_gray(sbl, sgr), f"L: shuttle {nm} ({sbl}/{sgr};G) is not an admissible Gray turn")
        for ngr, nbl, ej in sorted(legal_successors(sgr, sbl)):
            need(not ej, f"L: Gray ejects at shuttle {nm}")
            if has_w0(nbl, ngr):
                continue
            if nbl == sh_end_shape:
                expected_mv = f"{sh_end_mv[0]}->{sh_end_mv[1]}"
            elif nbl in sh_four_shapes:
                expected_mv = "%s->%s" % lean_rule(nbl, ngr)
            else:
                expected_mv = None
                for fr in FRAME_ORDER:
                    fbl = tf_word(fr, nbl)
                    if fbl in t5_rules:
                        lx, ly, _ = lean_brace_rule(fbl, tf_word(fr, ngr))
                        expected_mv = tf_move(fr, f"{lx}->{ly}")
                        break
                need(expected_mv is not None, f"L: no paper shuttle rule applies at {nm} -> {nbl}/{ngr};B")
            got_mv = VL.shuttle_answer(nbl, ngr)
            need(got_mv == expected_mv,
                 f"L: shuttle_answer gives {got_mv} at {nm} -> {nbl}/{ngr};B, the printed paper rule gives {expected_mv}")
            ab, ag, aej = verify_directional_move(nbl, ngr, *expected_mv.split("->"), allow_push=True, check_legal=True,
                                                  ctx=f"L shuttle {nm} {nbl}/{ngr};B")
            need(not aej and (("e" in ab and "f" in ab and not has_w0(ag, ab))
                              or is_braced_foundation(ab, ag)
                              or any(is_shuttle_named(ab, ag, s) for s in SHUTTLES)),
                 f"L: shuttle {nm} answer {expected_mv} reaches {ab}/{ag};G, neither W1 nor a foundation")
            sh_bound += 1
            sh_distinct.add((nbl, ngr))
    need((sh_bound, len(sh_distinct)) == (15, 14), f"L: shuttle binding got {sh_bound} replies / {len(sh_distinct)} distinct turns, expected 15 / 14")
    l_pairs = 0
    for shape in t5_rules:
        for gr_t in combinations([c for c in CELLS if c not in shape], 3):
            gr = "".join(gr_t)
            lx, ly, _ = lean_brace_rule(shape, gr)
            need(VL.brace_rule(shape, gr) == f"{lx}->{ly}", f"L: brace_rule {shape}/{gr} differs from Table 5 / RBaseGates.braceRule")
            l_pairs += 1
    need([(s, h) for s, h, _ in VL.GATES] == [(s, h) for s, h, _ in LEAN_GATES], "L: gates or heights differ from Table 6")
    for (shape, _, lcond), (_, _, vcond) in zip(LEAN_GATES, VL.GATES):
        for gr_t in combinations([c for c in CELLS if c not in shape], 3):
            gr = "".join(gr_t)
            need(vcond(gr) == lcond(gr), f"L: gate condition {shape}/{gr} differs from Table 6")
            need(VL.gate_rule(shape, gr) == "%s->%s" % lean_rule(shape, gr), f"L: gate_rule {shape}/{gr} differs from Table 24 / RBaseGates.gateRule")
            l_pairs += 1
    for shape in EE_SHAPES:
        for gr_t in combinations([c for c in "abcdghij" if c not in shape], 3):
            gr = "".join(gr_t)
            need(VL.ee_rule(shape, gr) == "%s->%s" % lean_ee_rule(shape, gr), f"L: ee_rule {shape}/{gr} differs from Table 7 / EBDefense.eeRule")
            l_pairs += 1
    for shape in SP_SHAPES:
        for g2 in combinations([c for c in CELLS if c not in shape and c != "f"], 2):
            gr = "".join(sorted(("f",) + g2))
            need(VL.sp_rule(shape, gr) == "%s->%s" % lean_sp_rule(shape, gr), f"L: sp_rule {shape}/{gr} differs from Table 9 / SDefense.spRule")
            l_pairs += 1
    need(l_pairs == 245 + 245 + 110 + 135, f"L: pair count {l_pairs}")
    need(VL.TABLE25 == tuple((n, found[n][0], found[n][1], "%s->%s" % found[n][2:4]) for n in range(1, 51)),
         "L: TABLE25 differs from Table 25")

    P_POS = r"\$\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{([BG])\}\$"
    P_MV = r"\$\\mv\{([a-j]+)\}\{([a-j]+)\}\$"

    def table_rows(label_name, ncols):
        rows = []
        for line in extract_table_body(label_name).splitlines():
            line = line.strip()
            if not line:
                continue
            need(line.endswith("\\\\"), f"Table {label_name}: row does not end with \\\\: {line!r}")
            cols = [c.strip() for c in line[:-2].split("&")]
            need(len(cols) == ncols, f"Table {label_name}: row with {len(cols)} columns: {line!r}")
            rows.append(cols)
        return rows

    def play(own, other, x, y, ctx):
        nown, nother, ej = verify_directional_move(own, other, x, y, allow_push=True, check_legal=True, ctx=ctx)
        need(not ej, f"{ctx}: ejection")
        return nown, nother

    # Table 6 column 4 ("where Black goes"): the lower gate named there is the gate named in the arrival
    # cells of that gate in Table 24 (checked above); EX4 and DP are the rule names of Appendix D.2.
    literal_once("The lines of \\(\\langle ace\\rangle\\) are the rule EX4 and those of \\(\\langle aeh\\rangle\\) and "
                 "\\(\\langle bei\\rangle\\) the rule DP", "Appendix D.2: the sentence naming the rules EX4 and DP")
    t6_cells = table_rows("br:gates", 4)
    need([c[1] for c in t6_cells] == ["\\(\\langle %s\\rangle\\)" % s for s, _, _ in LEAN_GATES], "Table 6 column 2")
    for (gate6, _, _), cols in zip(LEAN_GATES, t6_cells):
        lower = sorted({g for _, _, at in table[gate6] for g in re.findall(r"\\langle ([a-j]{3})\\rangle", at)})
        need(len(lower) <= 1, f"Table 24: gate {gate6} names several lower gates {lower}")
        goes = ("\\(\\langle %s\\rangle\\) or " % lower[0] if lower else "") + "foundation"
        if gate6 == "ace":
            need(len(table[gate6]) == 4, "Table 24: gate ace does not have four lines")
            goes += " (four exits EX4)"
        elif gate6 in ("aeh", "bei"):
            goes += " (two diagonals DP)"
        need(cols[3] == goes, f"Table 6 column 4 of gate {gate6}: {cols[3]!r} differs from {goes!r}")
    # Table 9 column 4 ("purpose"): explanatory prose, pinned.
    check_pinned("Table 9 column 4 (purpose)", [cols[3] for cols in table_rows("tab:sp", 4)])

    # Table 8 (K_E and BX): parsed in full, replayed, and compared with KE_TABLE / BX_TABLE.
    ke_printed, bx_printed = [], []
    for cols in table_rows("cl:tab", 6):
        if cols[0] or cols[1] or cols[2]:
            e_id = re.fullmatch(r"EL(\d)", cols[0])
            e_st = re.fullmatch(P_POS, cols[1])
            e_rd = re.fullmatch(P_MV + ", " + P_MV + ": " + P_POS + r"( \$H_L\$)?", cols[2])
            need(e_id is not None and e_st is not None and e_rd is not None and e_st.group(3) == "B" and e_rd.group(7) == "B",
                 f"Table 8 K_E cells: {cols[:3]}")
            bl, gr = e_st.group(1), e_st.group(2)
            nbl, ngr = play(bl, gr, e_rd.group(1), e_rd.group(2), f"Table 8 {cols[0]} escape")
            ngr2, nbl2 = play(ngr, nbl, e_rd.group(3), e_rd.group(4), f"Table 8 {cols[0]} answer")
            need((nbl2, ngr2) == (e_rd.group(5), e_rd.group(6)), f"Table 8 {cols[0]}: reached {nbl2}/{ngr2}, printed {e_rd.group(5)}/{e_rd.group(6)}")
            ke_printed.append((cols[0], f"{bl}/{gr};B", "%s->%s" % e_rd.group(1, 2), "%s->%s" % e_rd.group(3, 4),
                               f"{nbl2}/{ngr2};B", "H_L" if e_rd.group(8) else "Q"))
        b_id = re.fullmatch(r"BX(\d)", cols[3])
        b_st = re.fullmatch(P_POS, cols[4])
        need(b_id is not None and b_st is not None and b_st.group(3) == "B", f"Table 8 BX cells: {cols[3:5]}")
        bl, gr = b_st.group(1), b_st.group(2)
        one = re.fullmatch(P_MV + ": " + P_POS, cols[5])
        three = re.fullmatch(P_MV + r" \[" + P_MV + ", " + P_MV + r"\]: " + P_POS, cols[5])
        if one:
            nbl, ngr = play(bl, gr, one.group(1), one.group(2), f"Table 8 {cols[3]}")
            need((nbl, ngr, "G") == one.group(3, 4, 5), f"Table 8 {cols[3]}: reached {nbl}/{ngr};G differs from the printed state")
            bx_printed.append((cols[3], f"{bl}/{gr};B", "%s->%s" % one.group(1, 2), None, f"{nbl}/{ngr};G"))
        elif three:
            nbl, ngr = play(bl, gr, three.group(1), three.group(2), f"Table 8 {cols[3]}")
            ngr2, nbl2 = play(ngr, nbl, three.group(3), three.group(4), f"Table 8 {cols[3]} Gray")
            nbl3, ngr3 = play(nbl2, ngr2, three.group(5), three.group(6), f"Table 8 {cols[3]} Black")
            need((nbl3, ngr3, "G") == three.group(7, 8, 9), f"Table 8 {cols[3]}: reached {nbl3}/{ngr3};G differs from the printed state")
            bx_printed.append((cols[3], f"{bl}/{gr};B", "%s->%s" % three.group(1, 2),
                               ("%s->%s" % three.group(3, 4), "%s->%s" % three.group(5, 6)), f"{nbl3}/{ngr3};G"))
        else:
            need(cols[5] == "itself Q", f"Table 8 {cols[3]}: cell {cols[5]!r}")
            bx_printed.append((cols[3], f"{bl}/{gr};B", None, None, None))
    need(tuple(ke_printed) == VL.KE_TABLE, f"L: KE_TABLE differs from Table 8: {ke_printed}")
    need(tuple(bx_printed) == VL.BX_TABLE, f"L: BX_TABLE differs from Table 8: {bx_printed}")
    need("Checks of $K_E$ (10, 8, 7, 4, 6, 5 Black moves)" in tex and VL.KE_COUNTS == (10, 8, 7, 4, 6, 5), "L: K_E move counts of Table 8")
    need({(tf_word(fr, st[0:3]), tf_word(fr, st[4:7])) for _, st, _, _, _, _ in VL.KE_TABLE for fr in FRAME_ORDER} == KE_SET,
         "L: K_E representatives differ")

    # Table 11 (the start cgj/adh;B): Black's move, Gray's answer, arrival.
    start_printed, start_uses = {}, []
    for cols in table_rows("st:tab", 5):
        s_b = re.fullmatch(P_MV, cols[0])
        s_g = re.fullmatch(P_MV, cols[1])
        s_a = re.fullmatch(P_POS, cols[2])
        need(s_b is not None and s_g is not None and s_a is not None and s_a.group(3) == "B", f"Table 11 cells: {cols[:3]}")
        nbl, ngr = play("cgj", "adh", s_b.group(1), s_b.group(2), f"Table 11 {cols[0]}")
        ngr2, nbl2 = play(ngr, nbl, s_g.group(1), s_g.group(2), f"Table 11 {cols[0]} answer")
        need((nbl2, ngr2) == s_a.group(1, 2), f"Table 11 {cols[0]}: arrival {nbl2}/{ngr2} differs from the printed state")
        key = "%s->%s" % s_b.group(1, 2)
        need(key not in start_printed, f"Table 11: move {key} twice")
        start_printed[key] = "%s->%s" % s_g.group(1, 2)
        # Column 4: Gray's closing after the colour swap (Gray's cells are the closing side), recomputed.
        label, _ = VL.closing_label(ngr2, nbl2)
        m_br = re.fullmatch(r"brace foundation ([a-j]{3})(?: \((left-right|top-bottom|half-turn)\))?", label or "")
        m_ga = re.fullmatch(r"gate `<([a-j]{3})>_(\d)`", label or "")
        if m_br is not None and m_br.group(2) is None:
            closing = "brace $\\con{%s}{%s}$" % (ngr2, nbl2)
        elif m_br is not None:
            fr_tex = m_br.group(2).replace("-", "--")
            closing = "brace $\\con{%s}{%s}$ (%s: $\\con{%s}{%s}$)" % (
                ngr2, nbl2, fr_tex, tf_word(COPY_FRAME[fr_tex], ngr2), tf_word(COPY_FRAME[fr_tex], nbl2))
        elif m_ga is not None:
            closing = "gate $\\langle %s\\rangle_%s$: $\\con{%s}{%s}$" % (m_ga.group(1), m_ga.group(2), ngr2, nbl2)
        else:
            raise SystemExit(f"FAIL: Table 11 {cols[0]}: the arrival {nbl2}/{ngr2};B is no brace foundation or gate for Gray ({label})")
        need(cols[3] == closing, f"Table 11 {cols[0]}: closing cell {cols[3]!r} differs from {closing!r}")
        start_uses.append(cols[4])
    check_pinned("Table 11 column 5 (uses)", start_uses)
    need(start_printed == VL.START_TABLE and len(start_printed) == len(legal_successors("cgj", "adh")),
         f"L: START_TABLE differs from Table 11: {start_printed}")

    # Theorem 3.7(ii): the six lines SD1-SD6.
    flat = flat_all
    seg_m = once(r"The six lines, each with Black's move and Gray's answer, are: (.*?)\. In \$H_W\$",
                 "L: the sentence listing SD1-SD6")
    need(len(re.findall(r"\(SD\d+\)", flat)) == len(re.findall(r"\(SD\d+\)", seg_m.group(1))),
         "L: a label (SDn) is printed outside the sentence listing SD1-SD6")
    sd_tok = (r"at \$\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{B\}\$"
              r"|\(SD(\d)\) \$\\mv\{([a-j]+)\}\{([a-j]+)\}\$, \$\\mv\{([a-j]+)\}\{([a-j]+)\}\$")
    need(not re.sub(sd_tok, "", seg_m.group(1)).strip(" ;,"), f"L: unparsed text in the SD1-SD6 sentence: {seg_m.group(1)!r}")
    # The printed items are kept as a list: six items, three groups of states, six different identifiers
    # and six different (state, move) keys are required before any lookup table is built, and every
    # printed item is replayed (a second item with the same key cannot be overwritten unnoticed).
    sd_items, sd_groups, sd_state = [], [], None
    for tok in re.finditer(sd_tok, seg_m.group(1)):
        if tok.group(1):
            sd_state = "%s/%s;B" % tok.group(1, 2)
            sd_groups.append(sd_state)
        else:
            need(sd_state is not None, "L: SD line before its state")
            sd_items.append((sd_state, "SD" + tok.group(3), "%s->%s" % tok.group(4, 5), "%s->%s" % tok.group(6, 7)))
    need(len(sd_items) == 6, f"L: Theorem 3.7(ii) prints {len(sd_items)} SD lines, expected exactly six")
    need(sd_groups == ["aeh/cfj;B", "ace/fgj;B", "afh/deg;B"] == list(VL.HL_REPS)
         and [it[0] for it in sd_items] == ["aeh/cfj;B"] * 3 + ["ace/fgj;B"] + ["afh/deg;B"] * 2,
         f"L: the SD lines are not grouped as three at aeh/cfj;B, one at ace/fgj;B and two at afh/deg;B: {sd_groups}")
    need([it[1] for it in sd_items] == ["SD%d" % i for i in range(1, 7)],
         f"L: the SD identifiers {[it[1] for it in sd_items]} are not SD1-SD6, each once and in order")
    need(len({(it[0], it[2]) for it in sd_items}) == 6, "L: two SD lines have the same state and Black move")
    sd_printed = {(st, bmv): (sid, ans) for st, sid, bmv, ans in sd_items}
    need(sd_printed == {k: v[:2] for k, v in VL.SD_TABLE.items()}, f"L: SD_TABLE differs from Theorem 3.7(ii): {sd_printed}")
    for sd_st, sd_id, sd_mv, sd_ans in sd_items:
        nbl, ngr = play(sd_st[0:3], sd_st[4:7], *sd_mv.split("->"), f"{sd_id} Black")
        need(not has_w0(ngr, nbl) and VL.cost_b(ngr, nbl) is None, f"L: {sd_id}: after Black's {sd_mv} Gray has a W0 or a W1")
        ngr2, nbl2 = play(ngr, nbl, *sd_ans.split("->"), f"{sd_id} Gray")
        need(f"{nbl2}/{ngr2};B" == VL.SD_TABLE[(sd_st, sd_mv)][2],
             f"L: {sd_id} reaches {nbl2}/{ngr2};B, SD_TABLE has {VL.SD_TABLE[(sd_st, sd_mv)][2]}")
        need(VL.cost_q(nbl2, ngr2) is not None, f"L: {sd_id}: the state reached {nbl2}/{ngr2};B is not yielding")

    # Table 15 (SD1-SD3 at aeh/cfj;B): moves, state reached, q, Gray's bound 1+q, and the W1 of SD2.
    t15 = table_rows("tw:sd", 6)
    need([c[0] for c in t15] == ["SD1", "SD2", "SD3"], f"Table 15 rows {[c[0] for c in t15]}")
    for cols in t15:
        t_b = re.fullmatch(P_MV, cols[1])
        t_g = re.fullmatch(P_MV, cols[2])
        t_r = re.fullmatch(r"\$\\pos\{([a-j]{3})\}\{([a-j]{3})\}\{B\}\$ \((?:S|N|S, a BR2 blockade)\)", cols[3])
        need(t_b is not None and t_g is not None and t_r is not None, f"Table 15 {cols[0]} cells: {cols[1:4]}")
        entry = VL.SD_TABLE.get(("aeh/cfj;B", "%s->%s" % t_b.group(1, 2)))
        need(entry is not None and entry[:3] == (cols[0], "%s->%s" % t_g.group(1, 2), "%s/%s;B" % t_r.group(1, 2)),
             f"L: Table 15 {cols[0]} differs from SD_TABLE: {entry}")
        q = VL.cost_q(t_r.group(1), t_r.group(2))
        need(q is not None and re.findall(r"\$q=(\d+)\$", cols[4]) == [str(q)] and cols[5] == str(1 + q),
             f"Table 15 {cols[0]}: printed q / bound differ from q={q}, bound {None if q is None else 1 + q}")
        # Column 4: class of the reached state and the blockade remark; column 5: the reason, recomputed.
        rb, rg = t_r.group(1), t_r.group(2)
        # The class is required; the remark "a BR2 blockade" is optional, but must be true where it is printed.
        tags = [state_class(rb, rg)] + ([state_class(rb, rg) + ", a BR2 blockade"] if VL.is_blockade(rb, rg) else [])
        need(cols[3] in ["$\\pos{%s}{%s}{B}$ (%s)" % (rb, rg, tag) for tag in tags],
             f"Table 15 {cols[0]}: reached-state cell {cols[3]!r} does not carry one of the tags {tags}")
        after = sorted((nb, ng) for nb, ng, ej in legal_successors(rb, rg) if not ej)
        need(len(after) == len(legal_successors(rb, rg)), f"Table 15 {cols[0]}: a Black move ejects")
        why_w0 = re.fullmatch(
            r"each of Black's ([a-z]+) moves allows a Gray W0 \(\$\\ej\{([a-j]{2})\}\{([a-j])\}\$ or \$\\ej\{([a-j]{2})\}\{([a-j])\}\$\); \$q=(\d+)\$", cols[4])
        why_w1 = re.fullmatch(
            r"Black has ([a-z]+) moves, " + P_MV + " and " + P_MV + r"; after each, Gray's W1 " + P_MV +
            r" gives Gray \$([a-j]),([a-j]),([a-j])\$ with third marble \$([a-j])\$ on a corner \(\$b=(\d+)\$\); \$q=(\d+)\$", cols[4])
        if why_w0 is not None:
            printed_ej = {(why_w0.group(3), why_w0.group(2)), (why_w0.group(5), why_w0.group(4))}
            need(len(printed_ej) == 2 and printed_ej <= set(EJECT_PAIRS), f"Table 15 {cols[0]}: the printed ejections are not two entries of the ejection table")
            need(why_w0.group(1) == COUNT_WORDS.get(len(after)), f"Table 15 {cols[0]}: Black has {len(after)} moves, printed {why_w0.group(1)!r}")
            used = set()
            for nb, ng in after:
                here = {(tgt, pair) for tgt, pair in printed_ej if tgt in nb and pair[0] in ng and pair[1] in ng}
                need(here, f"Table 15 {cols[0]}: after Black reaches {nb}/{ng};G neither printed ejection is available")
                used |= here
            need(used == printed_ej, f"Table 15 {cols[0]}: a printed ejection is available after no Black move")
            need(int(why_w0.group(6)) == q, f"Table 15 {cols[0]}: q")
        elif why_w1 is not None:
            need(why_w1.group(1) == COUNT_WORDS.get(len(after)) and len(after) == 2, f"Table 15 {cols[0]}: Black has {len(after)} moves")
            need(sorted(play(rb, rg, why_w1.group(i), why_w1.group(i + 1), f"Table 15 {cols[0]} Black") for i in (2, 4)) == after,
                 f"Table 15 {cols[0]}: the two printed Black moves are not Black's two legal moves")
            for nb, ng in after:
                ng2, nb2 = play(ng, nb, why_w1.group(6), why_w1.group(7), f"Table 15 {cols[0]} Gray W1")
                need("e" in ng2 and "f" in ng2 and tuple(ng2) == why_w1.group(8, 9, 10), f"Table 15 {cols[0]}: Gray's W1 gives Gray {ng2}")
                third = ng2.replace("e", "").replace("f", "")
                need(third == why_w1.group(11) and third in "achj", f"Table 15 {cols[0]}: third marble {third}")
                need(VL.cost_b(ng, nb) == int(why_w1.group(12)), f"Table 15 {cols[0]}: b={VL.cost_b(ng, nb)} at {ng}/{nb}, printed {why_w1.group(12)}")
            need(int(why_w1.group(13)) == q, f"Table 15 {cols[0]}: q")
        else:
            raise SystemExit(f"FAIL: Table 15 {cols[0]}: unparsed reason cell {cols[4]!r}")
    need("after each, Gray's W1 $\\mv{j}{f}$ gives Gray $c,e,f$ with third marble $c$ on a corner ($b=5$)" in flat
         and VL.SD2_WITNESS == "W1 j->f (->cef)", "L: Table 15 (SD2) does not print Gray's W1 j->f with Gray on c,e,f, or SD2_WITNESS differs")

    # The two B9 rules of Section 3.3.
    # The passage is fixed text around the list of the nine candidates and is printed once. Everything it states
    # besides the two rules is recomputed below: the arrivals of Black's rule (a brace foundation or the gate
    # <abf> of height 1), the three named moves and the ejection bc=>a that every other move allows, the numbers
    # 15 and 13, and Gray's closings (W1, brace foundation, K1, gate <aej> of height 2, gate <aeh> of height 3).
    B9_BLACK_RULE = "At the nine candidates Black plays ``$\\mv{a}{d}$ if $d$ is empty, else $\\mv{ae}{ei}$''"
    B9_GRAY_RULE = "Gray's rule ``after $\\mv{ae}{dh}$, $\\mv{bc}{ef}$; at $\\pos{dei}{bch}{G}$, $\\mv{bc}{fg}$; else $\\mv{b}{f}$''"
    m_nine = once(
        re.escape("They are BX1--BX7 (Table~\\ref{cl:tab}) and nine candidates, $(x,y)=")
        + r"((?:\([a-j],[a-j]\),? ?)+)"
        + re.escape("$. " + B9_BLACK_RULE + " and reaches a brace foundation or the gate $\\langle abf\\rangle$ of height 1. "
                    "For Gray's side, every Black move either leaves $a$ to Gray's $\\ej{bc}{a}$ or is one of $\\mv{a}{d}$, "
                    "$\\mv{ae}{ei}$, $\\mv{ae}{dh}$ (15 moves, 13 arrivals); against these, " + B9_GRAY_RULE
                    + " reaches a Gray W1 or a closing for Gray (a brace foundation, K1, or the gate $\\langle aej\\rangle$ "
                    "of height 2 or $\\langle aeh\\rangle$ of height 3). \\begin{table}[ht]\\footnotesize\\centering "
                    "\\caption{Checks of $K_E$"),  # the paragraph ends here: Table 8 follows
        "L: the B9 passage of Section 3.3 (nine candidates, Black's rule, Gray's rule and their closings)")
    for b9_anchor in ("nine candidates, $(x,y)=", "At the nine candidates", "Gray's rule ``", "(15 moves, 13 arrivals)"):
        literal_once(b9_anchor, "L: the B9 phrase %r" % b9_anchor)
    # Both rules are bound on their whole finite domain: the nine candidates printed in Section 3.3
    # (Black's rule) and every Black move there after which Gray has no W0 (Gray's rule; 15 moves).
    literal_once("Black $a,e,x$, $x\\in\\{d,g,i,j\\}$, with Gray $b,c,y$, $y\\ne i$ an empty outer cell (13)",
                 "L: the sentence defining the candidates Black a,e,x / Gray b,c,y")
    nine_xy = re.findall(r"\(([a-j]),([a-j])\)", m_nine.group(1))
    need(len(nine_xy) == 9 and len(set(nine_xy)) == 9 and all(x in "dgij" and y in "dghj" and x != y for x, y in nine_xy),
         f"L: the nine candidates {nine_xy} are not nine different pairs with x in d,g,i,j and y an outer cell other than i")

    def try_move(own, other, mv_txt):
        """The state after the named move, or None where it is not a legal move."""
        try:
            return verify_directional_move(own, other, *mv_txt.split("->"), allow_push=True, check_legal=True, ctx="B9")
        except SystemExit:
            return None

    b9_moves, b9_arrivals = 0, set()
    for x, y in nine_xy:
        bl, gr = "".join(sorted("ae" + x)), "".join(sorted("bc" + y))
        ctx = f"B9 {bl}/{gr};B"
        need(state_class(bl, gr) == "B" and VL.cost_b(bl, gr) is None, f"{ctx}: not a candidate (not in class B, or Black has a W0 or a W1)")
        printed_black = "a->d" if ("d" not in bl and "d" not in gr) else "ae->ei"
        need(VL.b9_black(bl, gr) == printed_black,
             f"L: b9_black gives {VL.b9_black(bl, gr)} at {bl}/{gr};B, the printed rule of Section 3.3 gives {printed_black}")
        nbl, ngr = play(bl, gr, *printed_black.split("->"), ctx + " Black")
        need(is_braced_foundation(nbl, ngr) or is_gate_named(nbl, ngr, "abf", 1),
             f"{ctx}: Black's rule reaches {nbl}/{ngr};G, neither a brace foundation nor the gate <abf> of height 1")
        named = {}
        for mv_txt in ("a->d", "ae->ei", "ae->dh"):
            res = try_move(bl, gr, mv_txt)
            if res is not None:
                need(res not in named, f"{ctx}: two named moves reach the same state")
                named[res] = mv_txt
        for succ in sorted(legal_successors(bl, gr)):
            sbl, sgr, sej = succ
            need(not sej, f"{ctx}: a Black move ejects")
            if succ not in named:
                need("a" in sbl and "b" in sgr and "c" in sgr,
                     f"{ctx}: the move to {sbl}/{sgr};G is none of a->d, ae->ei, ae->dh and does not leave a to Gray's bc=>a")
                continue
            need(not has_w0(sgr, sbl), f"{ctx}: after {named[succ]} Gray has a W0")
            arrival = f"{sbl}/{sgr};G"
            printed_gray = "bc->ef" if named[succ] == "ae->dh" else ("bc->fg" if arrival == "dei/bch;G" else "b->f")
            need(VL.b9_gray(named[succ], arrival) == printed_gray,
                 f"L: b9_gray gives {VL.b9_gray(named[succ], arrival)} after {named[succ]} at {arrival}, the printed rule gives {printed_gray}")
            ngr2, nbl2 = play(sgr, sbl, *printed_gray.split("->"), f"{ctx} {named[succ]}, Gray")
            label, _ = VL.closing_label(ngr2, nbl2)
            need(re.fullmatch(r"W1 \(.*\)|brace foundation [a-j]{3}(?: \(.*\))?|shuttle K1(?: / brace foundation)?(?: \(.*\))?"
                              r"|gate `<aej>_2`(?: \(.*\))?|gate `<aeh>_3`(?: \(.*\))?", label or "") is not None,
                 f"{ctx}: after {named[succ]} and Gray's {printed_gray} the state {nbl2}/{ngr2};B is not a Gray W1, a brace "
                 f"foundation, K1 or the gate <aej>_2 or <aeh>_3 for Gray ({label})")
            b9_moves += 1
            b9_arrivals.add(arrival)
    need((b9_moves, len(b9_arrivals)) == (15, 13), f"L: B9 has {b9_moves} safe Black moves and {len(b9_arrivals)} arrivals, expected 15 and 13")

    # Table 14: the eight Gray moves at the intermediate states of BX1 and BX5, parsed in full and replayed.
    P_EJ = r"\$\\ej\{([a-j]{2})\}\{([a-j])\}\$"
    bx_by_id = {row[0]: row for row in VL.BX_TABLE}
    t14_blocks = []
    for line in extract_table_body("tw:bx15").splitlines():
        line = line.strip()
        if not line:
            continue
        closes = line.endswith("\\midrule")
        if closes:
            line = line[:-len("\\midrule")]
        need(line.endswith("\\\\") and not line.endswith("\\\\\\"), f"Table 14: row does not end with \\\\: {line!r}")
        line = line[:-2].strip()
        t14_head = re.fullmatch(
            r"\\multicolumn\{3\}\{@\{\}l\}\{\\emph\{(BX\d)\} " + P_POS + ", " + P_MV + ": intermediate state " + P_POS +
            r" \(Black \$([a-j]),([a-j]),([a-j])\$; Gray \$([a-j]),([a-j]),([a-j])\$\)\}", line)
        if t14_head is not None:
            need(not t14_blocks or t14_blocks[-1]["closed"], "Table 14: a block header before the previous block is closed by \\midrule")
            t14_blocks.append({"head": t14_head, "rows": [], "closed": False})
        else:
            need(t14_blocks and not t14_blocks[-1]["closed"], f"Table 14: row outside a block: {line!r}")
            cols = [c.strip() for c in line.split("&")]
            need(len(cols) == 3, f"Table 14: row with {len(cols)} columns: {line!r}")
            t14_blocks[-1]["rows"].append(cols)
        if closes:
            need(t14_blocks[-1]["rows"], "Table 14: \\midrule right after a block header")
            t14_blocks[-1]["closed"] = True
    need([b["head"].group(1) for b in t14_blocks] == ["BX1", "BX5"] and not t14_blocks[-1]["closed"],
         f"Table 14: the blocks are not BX1 and BX5: {[b['head'].group(1) for b in t14_blocks]}")
    t14_replies = 0
    for blk in t14_blocks:
        h = blk["head"]
        bid = h.group(1)
        _, bx_state, bx_move, bx_reply, bx_reached = bx_by_id[bid]
        ctx = f"Table 14 {bid}"
        need(h.group(4) == "B" and "%s/%s;B" % h.group(2, 3) == bx_state and "%s->%s" % h.group(5, 6) == bx_move and bx_reply is not None,
             f"{ctx}: the printed state and first move differ from Table 8 ({bx_state}, {bx_move})")
        ibl, igr = play(h.group(2), h.group(3), h.group(5), h.group(6), ctx + " first move")
        need((ibl, igr, "G") == h.group(7, 8, 9), f"{ctx}: the intermediate state is {ibl}/{igr};G, printed {'%s/%s;%s' % h.group(7, 8, 9)}")
        need(tuple(ibl) == h.group(10, 11, 12) and tuple(igr) == h.group(13, 14, 15), f"{ctx}: the printed cells of Black and Gray differ from {ibl} and {igr}")
        need(not has_w0(igr, ibl) and VL.cost_b(igr, ibl) is None, f"{ctx}: Gray has a W0 or a W1 at the intermediate state")
        t14_arrivals, t14_bounds, t14_detours = [], [], 0
        for cols in blk["rows"]:
            need(re.fullmatch(P_MV + "(?:, " + P_MV + ")*", cols[0]) is not None, f"{ctx}: Gray's moves cell {cols[0]!r}")
            need(re.fullmatch(r"[1-9]\d*", cols[2]) is not None, f"{ctx}: bound cell {cols[2]!r}")
            bound = int(cols[2])
            t14_bounds.append(bound)
            a_w0 = re.fullmatch("W0 " + P_EJ, cols[1])
            a_w1 = re.fullmatch("W1 " + P_MV + r"( \(pushing \$([a-j])\$ to \$([a-j])\$\))?; third marble \$([a-j])\$"
                                r"(, ejected only by \$([a-j]{2})\$, \$([a-j]{2})\$)?", cols[1])
            a_q = re.fullmatch(P_MV + " to " + P_POS + r"( \((SQ\d)\))?, yielding \(\$q=(\d+)\$: each of Gray's ([a-z]+) moves allows " +
                               P_EJ + " or " + P_EJ + r"\)", cols[1])
            need(sum(a is not None for a in (a_w0, a_w1, a_q)) == 1, f"{ctx}: unparsed answer cell {cols[1]!r}")
            for gx, gy in re.findall(P_MV, cols[0]):
                rctx = f"{ctx}, Gray {gx}->{gy}"
                ngr, nbl = play(igr, ibl, gx, gy, rctx)
                t14_arrivals.append((ngr, nbl, False))
                t14_replies += 1
                if a_w0 is not None:
                    pair, tgt = a_w0.group(1, 2)
                    need((tgt, pair) in EJECT_PAIRS and tgt in ngr and pair[0] in nbl and pair[1] in nbl,
                         f"{rctx}: the printed W0 {pair}=>{tgt} is not available at {nbl}/{ngr};B")
                    need(bound == 1, f"{rctx}: bound {bound} of a W0, expected 1")
                elif a_w1 is not None:
                    nbl2, ngr2 = play(nbl, ngr, a_w1.group(1), a_w1.group(2), rctx + ", Black's W1")
                    need("e" in nbl2 and "f" in nbl2 and not has_w0(ngr2, nbl2), f"{rctx}: Black's answer reaches {nbl2}/{ngr2};G, not a W1")
                    pushes = ngr2 != ngr
                    need((a_w1.group(3) is not None) == pushes, f"{rctx}: the remark '(pushing ...)' is printed {'without' if not pushes else 'although there is'} a push")
                    if pushes:
                        need((set(ngr) - set(ngr2), set(ngr2) - set(ngr)) == ({a_w1.group(4)}, {a_w1.group(5)}),
                             f"{rctx}: the push moves Gray from {sorted(set(ngr) - set(ngr2))} to {sorted(set(ngr2) - set(ngr))}, printed {a_w1.group(4)} to {a_w1.group(5)}")
                    third = "".join(c for c in nbl2 if c not in "ef")
                    need(third == a_w1.group(6), f"{rctx}: third marble {third}, printed {a_w1.group(6)}")
                    if a_w1.group(7) is not None:
                        need([a_w1.group(8), a_w1.group(9)] == [pair for tgt, pair in EJECT_PAIRS if tgt == third],
                             f"{rctx}: the pairs that eject {third} are {[pair for tgt, pair in EJECT_PAIRS if tgt == third]}, printed {a_w1.group(8)}, {a_w1.group(9)}")
                    need(bound == 1 + VL.third_cost_owner(nbl2) + 1, f"{rctx}: bound {bound} of the W1, expected {1 + VL.third_cost_owner(nbl2) + 1}")
                else:
                    t14_detours += 1
                    need(VL.cost_b(nbl, ngr) is None, f"{rctx}: Black has a W0 or a W1 here")
                    nbl2, ngr2 = play(nbl, ngr, a_q.group(1), a_q.group(2), rctx + ", Black's answer")
                    need((nbl2, ngr2, "G") == a_q.group(3, 4, 5), f"{rctx}: Black's answer reaches {nbl2}/{ngr2};G, not the printed state")
                    need(bx_reply == (f"{gx}->{gy}", "%s->%s" % a_q.group(1, 2)) and bx_reached == f"{nbl2}/{ngr2};G",
                         f"L: {rctx}: BX_TABLE has the reply {bx_reply} and the state {bx_reached}")
                    if a_q.group(7) is not None:
                        need(dict(VL.SQ_TABLE).get(a_q.group(7)) == f"{nbl2}/{ngr2};G", f"{rctx}: {nbl2}/{ngr2};G is not {a_q.group(7)}")
                    q = VL.cost_q(ngr2, nbl2)
                    need(q is not None and int(a_q.group(8)) == q and bound == 1 + q,
                         f"{rctx}: printed q={a_q.group(8)} and bound {bound}; computed q={q}")
                    printed_ej = {(a_q.group(11), a_q.group(10)), (a_q.group(13), a_q.group(12))}
                    need(len(printed_ej) == 2 and printed_ej <= set(EJECT_PAIRS), f"{rctx}: the printed ejections are not two entries of the ejection table")
                    after = sorted(legal_successors(ngr2, nbl2))
                    need(COUNT_WORDS.get(len(after)) == a_q.group(9),
                         f"{rctx}: Gray has {len(after)} moves at {nbl2}/{ngr2};G, printed {a_q.group(9)!r}")
                    used = set()
                    for ng3, nb3, ej3 in after:
                        need(not ej3, f"{rctx}: a Gray move ejects")
                        here = {(tgt, pair) for tgt, pair in printed_ej if tgt in ng3 and pair[0] in nb3 and pair[1] in nb3}
                        need(here, f"{rctx}: after Gray reaches {nb3}/{ng3};B neither printed ejection is available")
                        used |= here
                    need(used == printed_ej, f"{rctx}: a printed ejection is available after no Gray move")
        need(len(t14_arrivals) == len(set(t14_arrivals)) and set(t14_arrivals) == legal_successors(igr, ibl),
             f"{ctx}: the printed Gray moves are not exactly the {len(legal_successors(igr, ibl))} legal moves at {ibl}/{igr};G")
        need(t14_bounds == [1, 7, 7, 3] and t14_detours == 1, f"{ctx}: bounds {t14_bounds} (expected 1, 7, 7, 3) with {t14_detours} yielding answers")
    need(t14_replies == 16, f"Table 14: {t14_replies} Gray moves, expected 8 + 8")
    emit(f"L ok: verify_ledgers.py transcriptions agree with Tables 5, 6, 7, 9, 24 ({l_pairs} pairs), 25 (50 rows), "
         "8 (6 K_E + 7 BX), 11 (7 moves), 14 (8 + 8 Gray moves), 15, the SD1-SD6 lines, the B9 rules "
         f"(9 candidates, {b9_moves} moves) and the 5 shuttles ({sh_bound} non-W0 replies reaching {len(sh_distinct)} distinct Black turns)")
    need(len(re.findall(r"\\begin\s*\{\s*tabularx?\s*\}", tex)) == len(re.findall(r"\\begin\{tabularx?\}", tex))
         and len(re.findall(r"\\end\s*\{\s*tabularx?\s*\}", tex)) == len(re.findall(r"\\end\{tabularx?\}", tex)),
         "whitespace-split \\begin/\\end{tabular} is forbidden")


def run_checks(tex_raw, emit, vl=None, gates_src=None, lower_src=None):
    """_run_checks; text that the parsers cannot read at all is reported as a failure, not as a traceback."""
    try:
        _run_checks(tex_raw, emit, vl, gates_src, lower_src)
    except SystemExit:
        raise
    except Exception as exc:
        raise SystemExit(f"FAIL: malformed table text ({type(exc).__name__}: {exc})")


# ---------------------------------------------------------------------------
# Negative controls: (label, exact original text, mutated text, fragment of the diagnostic), or
# (label, mutation function, None, fragment) where the function maps the TeX source to
# (mutated source, replacement for the ledger module or None).
# Each mutation is applied in memory to the TeX source read from disk; nothing is written.
# NC01-NC05 are the five TeX mutations that the v1.2-rc2 script accepted; NC23-NC34 are the
# mutations that the v1.2-rc3 script accepted.
# ---------------------------------------------------------------------------
def after_document_line(addition):
    """Mutation: a new line after the uncommented line that holds \begin{document}."""
    def mutate(tex_raw):
        lines = tex_raw.split("\n")
        at = [i for i, ln in enumerate(lines) if "\\begin{document}" in strip_tex_comments(ln)]
        need(len(at) == 1, "negative control: \\begin{document} must stand on exactly one uncommented line")
        return "\n".join(lines[:at[0] + 1] + [addition] + lines[at[0] + 1:]), None
    return mutate


def before_document_line(addition):
    """Mutation: a new line immediately before the uncommented line that holds \begin{document}."""
    def mutate(tex_raw):
        lines = tex_raw.split("\n")
        at = [i for i, ln in enumerate(lines) if "\\begin{document}" in strip_tex_comments(ln)]
        need(len(at) == 1, "negative control: \\begin{document} must stand on exactly one uncommented line")
        return "\n".join(lines[:at[0]] + [addition] + lines[at[0]:]), None
    return mutate


def swap_lines(first, second):
    """Mutation: two whole lines of the source change places."""
    def mutate(tex_raw):
        lines = tex_raw.split("\n")
        need(lines.count(first) == 1 and lines.count(second) == 1, "negative control: the two lines to swap must each occur once")
        i, j = lines.index(first), lines.index(second)
        lines[i], lines[j] = lines[j], lines[i]
        return "\n".join(lines), None
    return mutate


class _PatchedLedger:
    """The ledger module with some attributes replaced (in memory; the module itself is not touched)."""

    def __init__(self, module, changes):
        self._module, self._changes = module, changes

    def __getattr__(self, name):
        if name in self._changes:
            return self._changes[name]
        return getattr(self._module, name)


def patched_ledger(name, make):
    """Mutation: the TeX source as it is, the ledger module with attribute `name` replaced by make(original)."""
    def mutate(tex_raw):
        module = ledger_module()
        return tex_raw, _PatchedLedger(module, {name: make(getattr(module, name))})
    return mutate


NEGATIVE_CONTROLS = (
    ("NC01 Table 7: row bdg overwritten by a second row adg",
     r"$bdg$ & $\mv{b}{e}$ & $deg$ & brace $deg$\\",
     r"$adg$ & $\mv{a}{e}$ & $deg$ & brace $deg$\\",
     "are not the eleven EE shapes"),
    ("NC02 Table 6: condition followed by an unparsed qualification",
     r"& not \(bgj\), \(gij\) &",
     r"& not \(bgj\), \(gij\), and only if Gray holds $b$ &",
     "T6 not-cond with text outside the list of triples"),
    ("NC03 Table 24: unreached note moved to a triple of another line",
     r"(Gray on \(bcg\) gives \(\con{cde}{gij}\), which is not reached from an admissible gate)",
     r"(Gray on \(fgh\) gives \(\con{cde}{afg}\), which is not reached from an admissible gate)",
     "does not belong to this line"),
    ("NC04 Table 25: a printed line commented out",
     "\n" + r"1&\texttt{aci/bde;B}&\mv{i}{f}&V3 floor&26&\texttt{bdj/ghi;B}&\mv{j}{f}&V5 floor\\",
     "\n" + r"%1&\texttt{aci/bde;B}&\mv{i}{f}&V3 floor&26&\texttt{bdj/ghi;B}&\mv{j}{f}&V5 floor\\",
     "D.3: a layout line or a blank line stands among the rule rows"),
    ("NC05 preamble: \\mv prints every arrow reversed",
     r"\newcommand{\mv}[2]{\mbox{\(#1\!\to\!#2\)}}",
     r"\newcommand{\mv}[2]{\mbox{\(#2\!\to\!#1\)}}",
     "macro \\mv: the preamble must contain"),
    ("NC06 preamble: \\con prints the two triples swapped",
     r"\newcommand{\con}[2]{#1/#2}",
     r"\newcommand{\con}[2]{#2/#1}",
     "macro \\con: the preamble must contain"),
    ("NC07 body: \\mv redefined after the preamble",
     after_document_line("\\renewcommand{\\mv}[2]{\\mbox{\\(#2\\!\\to\\!#1\\)}}"), None,
     "macro \\mv is defined or redefined more than once"),
    ("NC08 Table 24: reversed pair in a printed move",
     r"& otherwise & \mv{ab}{bc} & left--right copy of A1",
     r"& otherwise & \mv{ab}{cb} & left--right copy of A1",
     "D.2 gate abf, move ab->cb: paired cells of ab->cb do not share one translation vector"),
    ("NC09 Table 5: another default move for adf",
     r"\(adf\) & \(\mv{a}{e}\) if \(e\) empty & \(\mv{a}{b}\) & none\\",
     r"\(adf\) & \(\mv{a}{e}\) if \(e\) empty & \(\mv{f}{g}\) & none\\",
     "T5 adf/"),
    ("NC10 Table 9: row cej overwritten by a second row bej",
     r"$cej$ & none (15) & if $b$ is Gray, $\mv{j}{i}$; else $\mv{c}{b}$ &",
     r"$bej$ & $h$ (10) & if Gray is $cfg$, $\mv{e}{a}$; else $\mv{be}{eh}$ &",
     "are not the nine SP shapes"),
    ("NC11 Table 8: BX2 with a drawing move",
     r"BX2 & $\pos{aeh}{cdg}{B}$ & $\mv{eh}{fi}$: $\pos{afi}{cdg}{G}$",
     r"BX2 & $\pos{aeh}{cdg}{B}$ & $\mv{a}{b}$: $\pos{beh}{cdg}{G}$",
     "BX_TABLE differs from Table 8"),
    ("NC12 Table 15: the other W1 at SD2",
     r"Gray's W1 $\mv{j}{f}$ gives Gray $c,e,f$ with third marble $c$",
     r"Gray's W1 $\mv{c}{f}$ gives Gray $e,f,j$ with third marble $j$",
     "Table 15 (SD2)"),
    ("NC13 Table 24: a rule line commented out",
     "\n" + r" & \(c,f,g\) Gray & \mv{e}{b} & half-turn copy of K0\\",
     "\n" + r"% & \(c,f,g\) Gray & \mv{e}{b} & half-turn copy of K0\\",
     "D.2: a layout line or a blank line stands among the rule rows"),
    ("NC14 Table 11: another answer of Gray at the start",
     r"$\mv{c}{b}$ & $\mv{a}{e}$ & $\pos{bgj}{deh}{B}$",
     r"$\mv{c}{b}$ & $\mv{h}{e}$ & $\pos{bgj}{ade}{B}$",
     "the arrival bgj/ade;B is no brace foundation or gate for Gray"),
    ("NC15 Table 5: the row adf printed twice",
     r"\(adf\) & \(\mv{a}{e}\) if \(e\) empty & \(\mv{a}{b}\) & none\\" + "\n",
     (r"\(adf\) & \(\mv{a}{e}\) if \(e\) empty & \(\mv{a}{b}\) & none\\" + "\n") * 2,
     "Table 5 shape adf is listed twice"),
    ("NC16 D.1: another count in a row label",
     r"with \(e\) (8)&\(beg\)",
     r"with \(e\) (9)&\(beg\)",
     "D.1 block is not the two printed rows"),
    ("NC17 Table 6: another lower gate in column 4",
     r"& not \(bgi\) & \(\langle abf\rangle\) or foundation\\",
     r"& not \(bgi\) & \(\langle ace\rangle\) or foundation\\",
     "Table 6 column 4 of gate aej"),
    ("NC18 Table 11: another constellation in Gray's closing",
     r"& brace $\con{ade}{cfi}$ &",
     r"& brace $\con{ade}{cfg}$ &",
     "closing cell"),
    ("NC19 Table 15: an ejection that is never available",
     r"($\ej{bc}{a}$ or $\ej{cf}{i}$)",
     r"($\ej{bc}{a}$ or $\ej{ab}{c}$)",
     "neither printed ejection is available"),
    ("NC20 Table 9: the pinned explanatory column changed",
     r"& forms Black $ace$\\",
     r"& forms Black $abe$\\",
     "Table 9 column 4 (purpose): the explanatory text differs from the pinned text"),
    ("NC21 Table 24: another row spacing",
     r"& shuttle state A1 (Gray on \(dfg\))\\[2pt]",
     r"& shuttle state A1 (Gray on \(dfg\))\\[3pt]",
     "D.2 row does not end with"),
    ("NC22 Table 8: a row printed again after the bottom rule",
     r" & & & BX7 & $\pos{beh}{dij}{B}$ & itself Q\\\bottomrule" + "\n",
     (r" & & & BX7 & $\pos{beh}{dij}{B}$ & itself Q\\\bottomrule" + "\n") * 2,
     "table cl:tab: its table environment does not hold exactly one tabular"),
    ("NC23 Table 5: a drawing move printed in the W1 column (cdf/abg: cf->fi reaches a brace foundation)",
     r"\(cdf\) & none &",
     r"\(cdf\) & \(\mv{cf}{fi}\) if Gray \(=abg\) &",
     "T5 cdf/abg: the W1 column applies, but the arrival dfi/abg;G is not a W1"),
    ("NC24 Table 5: a reversed pair behind a condition that can never hold",
     r"\(cdf\) & none &",
     r"\(cdf\) & \(\mv{ab}{cb}\) if Gray \(=cdf\) &",
     "Table 5 cdf W1 column, move ab->cb"),
    ("NC25 Table 5: a clause whose condition names Black's own cells (dead text)",
     r"\(cdf\) & none &",
     r"\(cdf\) & \(\mv{c}{b}\) if Gray \(=cdf\) &",
     "Table 5 cdf W1 column: the condition names the cell c"),
    ("NC26 Table 9: 'empty' said of a cell that Black occupies",
     r"if $g$ is empty, $\mv{c}{g}$",
     r"if $g$ is not Gray and $e$ is empty, $\mv{c}{g}$",
     "Table 9 ace: the condition names the cell e"),
    ("NC27 Table 9: 'both are Gray' without the two conditions it refers to",
     r"if $g$ is empty, $\mv{c}{g}$; else if $d$ is empty, $\mv{a}{d}$; if both are Gray, $\mv{c}{b}$",
     r"if $g$ is empty, $\mv{c}{g}$; if both are Gray, $\mv{c}{b}$",
     "'both are Gray' must follow exactly two conditions"),
    ("NC28 Theorem 3.7(ii): a second SD1 with another answer before the real one",
     r"(SD1) $\mv{h}{d}$, $\mv{fj}{bf}$",
     r"(SD1) $\mv{h}{d}$, $\mv{j}{i}$; (SD1) $\mv{h}{d}$, $\mv{fj}{bf}$",
     "prints 7 SD lines, expected exactly six"),
    ("NC29 body: \\mv redeclared by \\DeclareDocumentCommand",
     after_document_line("\\DeclareDocumentCommand{\\mv}{mm}{\\mbox{\\(#2\\!\\to\\!#1\\)}}"), None,
     "macro \\mv is defined or redefined more than once"),
    ("NC30 Table 25: the printed lines 2/27 and 3/28 change places",
     swap_lines(r"2&\texttt{aci/bdf;B}&\mv{i}{e}&V3 floor&27&\texttt{abj/fgi;B}&\mv{ab}{de}&V5 entry\\",
                r"3&\texttt{aci/bfh;B}&\mv{i}{e}&V3 floor&28&\texttt{abj/ghi;B}&\mv{j}{f}&V5 entry\\"), None,
     "D.3: printed line 2 holds the rows 3 and 28"),
    ("NC31 Table 14: reversed pair in Black's W1",
     r"W1 $\mv{de}{ef}$ (pushing $f$ to $g$); third marble $i$",
     r"W1 $\mv{de}{fe}$ (pushing $f$ to $g$); third marble $i$",
     "Table 14 BX1, Gray j->f, Black's W1: paired cells of de->fe do not share one translation vector"),
    ("NC32 BR4: another pre-blockade triple of ade",
     r"Gray \(bfg,bfi,bgj,cfj\) against \(ade\)",
     r"Gray \(bfg,bfi,bgj,cfg\) against \(ade\)",
     "BR4: printed pre-blockades of ade"),
    ("NC33 Table 5: a second tabular inside the same table environment",
     r"\(\mv{de}{hi}\) if Gray \(=fgj\)\\" + "\n\\bottomrule\n\\end{tabular}\n",
     r"\(\mv{de}{hi}\) if Gray \(=fgj\)\\" + "\n\\bottomrule\n\\end{tabular}\n"
     "\\begin{tabular}{@{}ll@{}}\n\\toprule\n\\(cdf\\) & \\(\\mv{c}{g}\\)\\\\\n\\bottomrule\n\\end{tabular}\n",
     "table br:rule: its table environment does not hold exactly one tabular"),
    ("NC34 B9: Black's rule of the ledger verifier changed at one candidate (aeg/bcj: ae->ei)",
     patched_ledger("b9_black", lambda orig: (lambda bl, gr: "ae->ei" if (bl, gr) == ("aeg", "bcj") else orig(bl, gr))), None,
     "L: b9_black gives ae->ei at aeg/bcj;B, the printed rule of Section 3.3 gives a->d"),
    ("NC35 B9: Gray's rule of the ledger verifier changed at one of the 15 moves",
     patched_ledger("b9_gray", lambda orig: (lambda mv, arr: "bc->fg" if (mv, arr) == ("a->d", "deg/bch;G") else orig(mv, arr))), None,
     "L: b9_gray gives bc->fg after a->d at deg/bch;G, the printed rule gives b->f"),
    ("NC36 Table 14: one of the eight Gray moves left out",
     r"$\mv{j}{g}$, $\mv{c}{g}$ & W1 $\mv{de}{ef}$; third marble $i$ & 7\\",
     r"$\mv{j}{g}$ & W1 $\mv{de}{ef}$; third marble $i$ & 7\\",
     "Table 14 BX1: the printed Gray moves are not exactly the 8 legal moves"),
    ("NC37 Table 14: another bound",
     r"$\mv{j}{g}$, $\mv{c}{g}$ & W1 $\mv{de}{ef}$; third marble $i$ & 7\\",
     r"$\mv{j}{g}$, $\mv{c}{g}$ & W1 $\mv{de}{ef}$; third marble $i$ & 5\\",
     "bound 5 of the W1, expected 7"),
    ("NC38 body: a macro declared after \\begin{document}",
     after_document_line("\\renewcommand{\\boundmove}[3]{\\mbox{\\(\\mv{#2}{#1}\\ (#3)\\)}}"), None,
     "a declaration command (\\renewcommand) stands after \\begin{document}"),
    ("NC39 text after \\end{document}",
     "\\end{document}\n",
     "\\end{document}\nA row added after the end of the document.\n",
     "\\end{document} must occur exactly once, with nothing but white space after it"),
    ("NC40 Table 7: a row without its row end",
     r"$bdh$ & $\mv{h}{e}$ & $bde$ & brace $bde$\\" + "\n",
     r"$bdh$ & $\mv{h}{e}$ & $bde$ & brace $bde$" + "\n",
     "Table 7: row does not end with"),
    ("NC41 B9: another height for the gate that Black's rule reaches",
     r"or the gate $\langle abf\rangle$ of height 1. For",
     r"or the gate $\langle abf\rangle$ of height 2. For",
     "the B9 passage of Section 3.3"),
    ("NC42 B9: Black's rule printed a second time with another move",
     "so it gives three shapes. They are\n",
     r"so it gives three shapes. At the nine candidates Black plays ``$\mv{a}{d}$ if $d$ is empty, else $\mv{ae}{dh}$''. They are" + "\n",
     "the B9 phrase 'At the nine candidates'"),
    ("NC43 BR4: the definition in the head of the item changed",
     r"\item[BR4 (pre-blockades).] A \emph{pre-blockade} is an admissible Gray triple from which Gray",
     r"\item[BR4 (pre-blockades).] A \emph{pre-blockade} is a Gray triple from which Gray",
     "BR4: the item listing the pre-blockade triples of ade and cde was not found exactly once"),
    ("NC44 SD5 printed a second time, with another answer, after the checked sentence",
     r"Black plays $\mv{i}{h}$ and reaches $\pos{aeh}{cfj}{G}$",
     r"Black plays $\mv{i}{h}$ (after (SD5) $\mv{h}{i}$, $\mv{g}{c}$) and reaches $\pos{aeh}{cfj}{G}$",
     "a label (SDn) is printed outside the sentence listing SD1-SD6"),
    ("NC45 shuttles: K2 replaced by K0 in Section 3.2",
     r"and K2 \(=\pos{aij}{beh}{G}\)",
     r"and K2 \(=\pos{aij}{deh}{G}\)",
     "SH: printed shuttle states"),
    ("NC46 shuttles: reversed pairing ij->gf in Section 3.2 and D.2",
     lambda t: (t.replace(r"where Black answers \(\mv{ij}{fg}\) and reaches K1", r"where Black answers \(\mv{ij}{gf}\) and reaches K1")
                 .replace(r"plays \(\mv{ij}{fg}\) (Section~\ref{sec:brace})", r"plays \(\mv{ij}{gf}\) (Section~\ref{sec:brace})"), None), None,
     "SH Section 3.2 Black answer: paired cells of ij->gf do not share one translation vector"),
    ("NC47 shuttles: VL.shuttle_answer changed at A0 reply d->h (ace/fhj;B -> a->d)",
     patched_ledger("shuttle_answer", lambda orig: (lambda nbl, ngr: "a->d" if (nbl, ngr) == ("ace", "fhj") else orig(nbl, ngr))), None,
     "L: shuttle_answer gives a->d at A0 -> ace/fhj;B, the printed paper rule gives c->g"),
    ("NC48 Table 5: extra row with \\tabularnewline before \\midrule",
     r"Black & W1 column (checked first) & default & exception (by Gray's cells)\\",
     r"Black & W1 column (checked first) & default & exception (by Gray's cells)\\" + "\n"
     + r"\(cdf\) & \(\mv{ab}{cb}\) & \(\mv{c}{b}\) & test row\tabularnewline",
     "the TeX source contains \\tabularnewline"),
    ("NC49 Table 5: whitespace-split \\begin {tabular} inserted before checked tabular",
     r"\label{br:rule}",
     r"\label{br:rule}" + "\n" + r"\begin {tabular}{ll}Additional rule: \(cdf\) & \(\mv{ab}{cb}\)\end {tabular}\par",
     "table br:rule: its table environment does not hold exactly one tabular"),
    ("NC50 preamble: \\let\\to@ binds protected arrow without space or '='",
     before_document_line(r"\let\to@"), None,
     "macro \\to is redefined"),
    ("NC51 body: \\include with space before brace",
     after_document_line(r"\include {referee-note}"), None,
     "the TeX source contains \\include"),
    ("NC52 Appendix D.3: wrong row ID in the mirror-image sentence",
     "rows 20 and 23 as the row moves",
     "rows 19 and 23 as the row moves",
     "D.3: mirror sentence cites rows 19, 23, 21 and 40"),
    ("NC53 preamble: \\renewcommand with space before '*' reverses \\mv",
     before_document_line(r"\renewcommand * {\mv}[2]{\mbox{\(#2\!\to\!#1\)}}"), None,
     "macro \\mv is defined or redefined more than once"),
    ("NC54 Lean RBaseGates.cycleRule: negated guard if !isWord",
     lambda t: (t, None, re.sub(r"if\s+isWord\s+bl\s+\[a,i,j\]", "if !isWord bl [a,i,j]", gates_lean, count=1)), None,
     "RBaseGates.cycleRule differs from transcription"),
    ("NC55 Table 5: single whitespace-split \\begin {tabular}",
     r"\setlength{\tabcolsep}{2.5pt}\begin{tabular}{@{}llll@{}}",
     r"\setlength{\tabcolsep}{2.5pt}\begin {tabular}{@{}llll@{}}",
     "whitespace-split \\begin/\\end{tabular} is forbidden"),
    ("NC56 preamble: unlisted extra command added before \\begin{document}",
     before_document_line(r"\usepackage{soul}"), None,
     "the TeX preamble differs from the pinned preamble"),
    ("NC57 Lean LowerHuman.rows: altered declaration type List -> _root_.List",
     lambda t: (t, None, None, lower_lean.replace("def rows : List (", "def rows : _root_.List (", 1)), None,
     "LowerHuman.rows differs from transcription"),
    ("NC58 TeX: bare carriage return in source",
     after_document_line("bare\rreturn"), None,
     "bare carriage return in TeX source"),
    ("NC59 body: \\renewenvironment{tabular} after \\begin{document}",
     after_document_line(r"\renewenvironment{tabular}[1]{}{}"), None,
     "the TeX source contains \\renewenvironment"),
    ("NC60 body: TeX ^^ character escape notation",
     after_document_line("^^5cdef^^5cmv{}"), None,
     "the TeX source contains ^^"),
)

def run_negative_controls(tex_raw, emit):
    # Positive controls: harmless comments (including space-separated inline preamble comments)
    # and harmless internal whitespace in cycleRule must pass.
    for pos_tex in (
        before_document_line("% The next line is \\begin{document}")(tex_raw)[0],
        after_document_line("% harmless comment line")(tex_raw)[0],
        tex_raw.replace("\\usepackage[margin=25mm]{geometry}", "\\usepackage[margin=25mm]{geometry} % harmless inline note", 1),
        tex_raw.replace(MACRO_DEFS["mv"], MACRO_DEFS["mv"] + " % harmless macro comment", 1),
    ):
        run_checks(pos_tex, lambda s: None)
        after_document_line("\\renewcommand{\\mv}[2]{\\mbox{\\(#2\\!\\to\\!#1\\)}}")(pos_tex)
    run_checks(tex_raw, lambda s: None, None,
               re.sub(r"if\s+isWord\s+bl\s+\[a,i,j\]", "if   isWord   bl   [a,i,j]", gates_lean, count=1))
    for label, old, new, fragment in NEGATIVE_CONTROLS:
        gates_src, lower_src = None, None
        if new is None:
            res = old(tex_raw)
            if len(res) == 4:
                mutated, vl, gates_src, lower_src = res
            elif len(res) == 3:
                mutated, vl, gates_src = res
            else:
                mutated, vl = res
        else:
            need(tex_raw.count(old) == 1, f"negative control {label}: the original text must occur exactly once")
            mutated, vl = tex_raw.replace(old, new), None
        need(mutated != tex_raw or vl is not None
             or (gates_src is not None and gates_src != gates_lean)
             or (lower_src is not None and lower_src != lower_lean),
             f"negative control {label}: the mutation changes nothing")
        message = None
        try:
            run_checks(mutated, lambda s: None, vl, gates_src, lower_src)
        except SystemExit as exc:
            message = str(exc.code)
        need(message is not None, f"negative control {label}: the mutated TeX source was ACCEPTED")
        need(message.startswith("FAIL: ") and fragment in message,
             f"negative control {label}: rejected for an unexpected reason: {message}")
    emit(f"negative controls OK ({len(NEGATIVE_CONTROLS)} in-memory mutations of the TeX source or of the ledger transcription, "
         "each rejected with its expected diagnostic)")


def main(argv):
    need(not argv, "usage: verify_appD.py (no arguments)")
    tex_raw = (ROOT / "paper" / "abalone223.tex").read_bytes().decode("ascii").replace("\r\n", "\n")
    _self_test_directional()
    run_checks(tex_raw, print)
    run_negative_controls(tex_raw, print)
    print("ALL OK")
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main(sys.argv[1:]))
