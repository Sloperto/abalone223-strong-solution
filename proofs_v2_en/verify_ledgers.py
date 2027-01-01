"""Standalone read-only verifier for the English tabular reply ledgers in proofs_v2_en/.

Parses every Markdown table in 01_BRACE_AND_GATES.md through 05_DISTANCE_UPPER.md and
verifies each data row directly from the rules of Section 2.1 (never reading results/ or
formal/). Every cell of every data row is parsed by a full-string grammar and compared with
a value recomputed here; no cell is skipped and no trailing text is tolerated:

  1. Every printed move is legal and obeys exact paired same-unit-direction translation.
  2. Every opponent-reply expansion is exhaustive (exact set of legal moves, or pass if immobile).
  3. Every source set is complete (all 11 BR2, 174 BR3, 26 BR4, 5 shuttles, 122 gate turns,
     13 Q, 6 K_E, 106 EE, BX1-BX7, 9 B9, 81 SP, 18 N0, 4 SQ, 3 H_L, 10 DS by reverse-edge
     enumeration, 6 floors, 6 upper tree nodes, 3 roots, and exact backward enumerations for
     Q*, X*/NX1-NX4, and T1-T2/EB1-EB3).
  4. Every prescribed move equals the move of the paper's rule table, transcribed below:
     Table 5 (brace_rule), Table 24 (gate_rule), Table 7 (ee_rule), Table 9 (sp_rule), the two
     B9 rules, Table 8 (KE_TABLE, BX_TABLE), Table 11 (START_TABLE), the SD lines of
     Theorem 3.7(ii) and Table 15 (SD_TABLE, SD2_WITNESS) and the 50 rows of Table 25 (TABLE25).
     verification/appendix_d/verify_appD.py compares these transcriptions with the printed
     tables of paper/abalone223.tex and with the Lean sources.
  5. Every closing classification is regenerated from the reached board and compared as a
     whole string (W1, shuttle, brace foundation, gate shape/height, symmetry frame).
  6. Every printed cost (b=...) and (q=...) equals the recomputed cost b (cheapest witness)
     or q (1 + the largest b after any move of the yielding side), every outcome / winner
     cell equals the recomputed outcome, and every row identifier (Q1-Q13, EL1-EL6, BX1-BX7,
     SQ0-SQ3, SD1-SD6, DS1-DS10, NX1-NX4, EB1-EB3, floors, tree nodes) is bound to its state,
     occurs in one contiguous block and belongs to the exact identifier set.
  7. In ledger 04 every `(#n, frame)` reference equals the Table 25 row and symmetry frame of
     the Black turn, and every `row -> Node [(frame)] [budget]` names the node whose stated
     symmetric copy is the reached board, with the budget one less than the Black turn's.
  8. BR4 converse: no non-pre-blockade admissible braced Gray turn has a move into a blockade.
  9. Markdown hygiene of the five ledgers and of README.md (restricted link-free CommonMark
     + pipe_tables subset): no bare carriage return (after CRLF is read as LF), column-0-only
     fenced code blocks, no tabs, leading spaces, or block quotes ('>') outside fenced blocks,
     per-cell inline code-span scanning on pipe-table rows (honouring backslash escapes and
     exact backtick delimiter-run lengths, rejecting unmatched runs), no inline links/images
     '](' or block/inline reference link definitions ']:' outside real code spans or fenced
     blocks, and no unescaped '<' followed by a letter, '/', '!' or '?' outside an inline
     code span or fenced block (a Markdown renderer reads `<abe>` as an HTML tag and drops
     it); gate names are printed as code, e.g. gate `<abe>_2` (top-bottom).

Text outside the table data rows of the five ledgers (headings, table headers, explanatory
prose and printed totals) and the entire text of proofs_v2_en/README.md are pinned by
SHA-256 (PROSE_SHA256; recomputed with --print-prose-digests on intentional edits), and
the totals quoted in the ledgers are recomputed below.

Negative controls: after the five ledgers pass, NEGATIVE_CONTROLS re-runs the checks in
memory on mutated copies of the ledger text (nothing is written) and requires each mutation
to be rejected with the stated diagnostic. All checks use explicit require() (no assert),
so -O and -OO execute every check identically.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import hashlib
import re
import sys

HERE = Path(__file__).resolve().parent
LEDGERS = (
    "01_BRACE_AND_GATES.md",
    "02_EB_DEFENSE.md",
    "03_S_STRONG_SOLUTION.md",
    "04_DISTANCE_LOWER.md",
    "05_DISTANCE_UPPER.md",
)

# SHA-256 of the text outside the table data rows of each ledger (see split_ledger())
# and of proofs_v2_en/README.md.
PROSE_SHA256 = {
    "01_BRACE_AND_GATES.md": "fcd53558f3547a5d88b636f03a9aded1272abd3758ca06acdff3c0868bf45089",
    "02_EB_DEFENSE.md": "ca9d5aec9108688f55967cf4d6e8b91721bba43b8e2c928e4343272f300a2381",
    "03_S_STRONG_SOLUTION.md": "6b54f29f2245e170a9cde40b6b4804600ecf4a917c4b63f645c0b6c144aa26b8",
    "04_DISTANCE_LOWER.md": "fdfbb3978b0b9d357d60428cf68b4ad35e3375cb65bdf59b33751153df48dbbe",
    "05_DISTANCE_UPPER.md": "67bb49b8b1217731d1436ca5b3e73dd83bcb5bb09bc9cd7b0bdba80fe98e0911",
    "README.md": "f74a22e7bcffd05c724ebc725c47e6239bce15104c825743ba5daee021f3c7ff",
}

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
SYM_NAME = {"I": "id", "L": "left-right", "H": "top-bottom", "R": "half-turn"}
FRAME_ORDER = ("I", "L", "H", "R")

EJECT_PAIRS = [
    ("a", "bc"), ("a", "ei"), ("b", "eh"), ("b", "fj"),
    ("c", "ab"), ("c", "fi"), ("d", "ef"), ("g", "ef"),
    ("h", "be"), ("h", "ij"), ("i", "ae"), ("i", "cf"),
    ("j", "bf"), ("j", "hi"),
]
EJECT_SET = {(pair, tgt) for tgt, pair in EJECT_PAIRS}

ST = r"[a-j]{3}/[a-j]{3};[BG]"
MV = r"[a-j]{1,3}->[a-j]{1,3}"


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)


def fm(pattern, cell, ctx):
    """Full-string match of one table cell; anything else in the cell is an error."""
    m = re.fullmatch(pattern, cell)
    require(m is not None, f"{ctx}: cell {cell!r} does not have the required form")
    return m


def c_state(cell, ctx):
    return fm(r"`(" + ST + r")`", cell, ctx).group(1)


def c_move(cell, ctx):
    return fm(r"`(" + MV + r")`", cell, ctx).group(1)


def c_w0(cell, ctx):
    return fm(r"`([a-j]{2}=>[a-j])`", cell, ctx).group(1)


def c_triple(cell, ctx):
    return fm(r"`([a-j]{3})`", cell, ctx).group(1)


def tf_word(fr, w):
    m = SYMS[fr]
    return "".join(sorted(m[c] for c in w))


def tf_move(fr, mv):
    src, dst = mv.split("->")
    m = SYMS[fr]
    pairs = sorted((m[s], m[d]) for s, d in zip(src, dst))
    return "".join(s for s, _ in pairs) + "->" + "".join(d for _, d in pairs)


def parse_state(tok):
    m = re.fullmatch(r"([a-j]{3})/([a-j]{3});([BG])", tok)
    require(m is not None, f"malformed state {tok!r}")
    bl, gr, tu = m.groups()
    require(len(set(bl)) == 3 and len(set(gr)) == 3 and not (set(bl) & set(gr)), f"invalid state {tok}")
    require(bl == "".join(sorted(bl)) and gr == "".join(sorted(gr)), f"unsorted state {tok}")
    return bl, gr, tu


def has_w0(own, other):
    oset, tset = set(own), set(other)
    for tgt, pair in EJECT_PAIRS:
        if tgt in tset and pair[0] in oset and pair[1] in oset:
            return f"{pair}=>{tgt}"
    return None


def check_w0_token(own, other, w0_tok, ctx=""):
    m = re.fullmatch(r"([a-j]{2})=>([a-j])", w0_tok)
    require(m is not None, f"{ctx}: malformed W0 {w0_tok!r}")
    pair, tgt = m.groups()
    require((pair, tgt) in EJECT_SET, f"{ctx}: not a valid ejection entry {w0_tok}")
    require(pair[0] in own and pair[1] in own and tgt in other, f"{ctx}: W0 {w0_tok} not present on {own}/{other}")


def legal_successors(own_w, other_w):
    """Return set of (new_own, new_other, eject) directly from Section 2.1 rules."""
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


def apply_directional_move(own_w, other_w, mv):
    """Apply 'src->dst' enforcing exact paired same-unit-direction translation and legality."""
    m = re.fullmatch(r"([a-j]+)->([a-j]+)", mv)
    require(m is not None, f"malformed move {mv!r}")
    src, dst = m.groups()
    require(len(src) == len(dst) and len(src) in (1, 2, 3), f"bad move arity {mv}")
    require(len(set(src)) == len(src) and len(set(dst)) == len(dst), f"duplicate cell in {mv}")
    sidx = [C2I[c] for c in src]
    didxs = [C2I[c] for c in dst]
    vecs = {(COORD[d][0] - COORD[s][0], COORD[d][1] - COORD[s][1]) for s, d in zip(sidx, didxs)}
    require(len(vecs) == 1, f"move {mv} does not translate all paired cells by one direction")
    dvec = next(iter(vecs))
    require(dvec in DIRS, f"move {mv} direction {dvec} is not a unit step")
    didx = DIRS.index(dvec)
    own = {C2I[c] for c in own_w}
    other = {C2I[c] for c in other_w}
    require(set(sidx) <= own, f"move {mv} uses non-own marble at {own_w}/{other_w}")
    if len(sidx) > 1:
        coords = sorted(COORD[i] for i in sidx)
        diffs = {(coords[k + 1][0] - coords[k][0], coords[k + 1][1] - coords[k][1]) for k in range(len(coords) - 1)}
        require(len(diffs) == 1 and next(iter(diffs)) in DIRS, f"move {mv} source not contiguous straight line")
    entering = [x for x in didxs if x not in sidx]
    require(not (set(entering) & (own - set(sidx))), f"move {mv} collides with own marble")
    new_own = "".join(CELLS[i] for i in sorted((own - set(sidx)) | set(didxs)))
    if not (set(entering) & other):
        res = (new_own, other_w, False)
    else:
        require(len(entering) == 1, f"broadside push attempted by {mv}")
        front = entering[0]
        pushed = [front]
        beyond = STEP[front][didx]
        while beyond is not None and beyond in other:
            pushed.append(beyond)
            beyond = STEP[beyond][didx]
        require(len(pushed) < len(sidx) and (beyond is None or beyond not in own), f"illegal push {mv}")
        new_other = (other - set(pushed)) | {STEP[c][didx] for c in pushed if STEP[c][didx] is not None}
        res = (new_own, "".join(CELLS[i] for i in sorted(new_other)), beyond is None)
    require(res in legal_successors(own_w, other_w), f"move {mv} at {own_w}/{other_w} not in legal_successors")
    return res


def third_cost_owner(own):
    c = [x for x in own if x not in ("e", "f")][0]
    return 3 if c in "achj" else (5 if c in "bi" else 7)


def cost_b(own, other):
    """Cost b of Definition 4.1 for the side `own` to move (None: no W0 and no W1)."""
    if has_w0(own, other):
        return 1
    if "e" in own and "f" in own:
        return third_cost_owner(own)
    best = None
    for nown, nother, ej in legal_successors(own, other):
        if not ej and "e" in nown and "f" in nown and not has_w0(nother, nown):
            c = 1 + third_cost_owner(nown) + 1
            best = c if best is None else min(best, c)
    return best


def cost_q(own, other):
    """Cost q of a yielding state with `own` to move: 1 + max b of the opponent (None: not yielding)."""
    if has_w0(own, other):
        return None
    succ = legal_successors(own, other) or {(own, other, False)}
    worst = 0
    for nown, nother, ej in succ:
        if ej:
            return None
        c = cost_b(nother, nown)
        if c is None:
            return None
        worst = max(worst, c)
    return 1 + worst


def is_w1_arrival_gray(bl, gr):
    return "e" in bl and "f" in bl and not has_w0(gr, bl)


def permitted_gray(bl, gr):
    if has_w0(gr, bl) or ("e" in gr and "f" in gr):
        return False
    for ngr, nbl, ej in legal_successors(gr, bl):
        if not ej and "e" in ngr and "f" in ngr and not has_w0(nbl, ngr):
            return False
    return True


SEVEN_SHAPES = ["deg", "bde", "bdf", "cdf", "ade", "adf", "cde"]
EE_SHAPES = ["acd", "ach", "aci", "adg", "bdg", "bdh", "bdi", "bdj", "cdj", "adh", "cdh"]
SP_SHAPES = ["abe", "ace", "aeh", "aei", "aej", "bce", "bei", "bej", "cej"]
PREBLOCKS = {
    "ade": {"bfg", "bfi", "bgj", "cfj"},
    "cde": {"afg", "bfj", "bgi", "bgj", "bij", "fgj"},
    "adf": {
        "beg", "beh", "bej", "ceg", "ceh", "cej", "egh", "ehj",
        "bgh", "bgi", "bhi", "bhj", "bij", "chi", "ghi", "hij",
    },
}
BLOCKADE_REPS = {
    ("ade", "bcf"), ("cde", "bfg"),
    *{("adf", "".join(sorted(("e", x, y))))
      for x in ("b", "h") for y in CELLS if y not in "adfe" and y != x},
}
SHUTTLES = {
    "K0": ("aij", "deh"),
    "K1": ("afg", "bde"),
    "K2": ("aij", "beh"),
    "A0": ("ace", "dfj"),
    "A1": ("abe", "dfg"),
}
GATES = [
    ("ace", 1, lambda gr: gr not in ("bgj", "gij")),
    ("afi", 1, lambda gr: "e" in gr and "d" not in gr and "h" not in gr),
    ("abf", 1, lambda gr: "c" in gr or "g" in gr),
    ("abe", 2, lambda gr: "d" in gr or gr == "cfg"),
    ("aej", 2, lambda gr: gr != "bgi"),
    ("aeh", 3, lambda gr: gr not in ("bfj", "cfi", "cgj")),
    ("bei", 3, lambda gr: gr != "cgj"),
]
GATE_MAP = {sh: (h, cond) for sh, h, cond in GATES}
IMMUNE = {"aci", "bhj", "bef", "efi", "def", "deg", "dfg", "efg"}
HL_REPS = ("aeh/cfj;B", "ace/fgj;B", "afh/deg;B")


# ---------------------------------------------------------------------------
# Transcriptions of the paper's rule tables (compared with paper/abalone223.tex and the Lean
# sources by verification/appendix_d/verify_appD.py).
# ---------------------------------------------------------------------------
def brace_rule(bl, gr):
    """Table 5 (rule BR3, d-frame)."""
    G = lambda c: c in gr
    if bl == "deg":
        if not G("f"): return "g->f"
        if not G("a") and not (G("b") and G("c")): return "d->a"
        if not G("h"): return "d->h"
        return "g->c"
    if bl == "bde":
        if not G("f"): return "de->ef"
        if not G("g"): return "de->ef"
        return "be->eh" if G("a") else "b->a"
    if bl == "bdf":
        if not G("e"): return "b->e"
        return "b->c" if (G("h") and G("i")) else "bf->fj"
    if bl == "cdf":
        if G("a") and G("e"): return "c->b" if G("g") else "c->g"
        return "cf->fi"
    if bl == "ade":
        if G("c") and G("f"): return "de->ef" if not G("g") else "a->b"
        return "ae->ei"
    if bl == "adf":
        return "a->e" if not G("e") else "a->b"
    if bl == "cde":
        if not G("f"): return "c->f"
        if not G("g") and not (G("a") and G("b")): return "de->ef"
        if G("b"): return "c->g"
        if gr == "fgj": return "de->hi"
        return "c->b"
    raise SystemExit("FAIL: no brace rule for " + bl)


def gate_rule(bl, gr):
    """Table 24 (Black's move at the seven gates)."""
    G = lambda c: c in gr
    if bl == "ace":
        if not G("f"): return "c->f"
        if not G("g"): return "c->g"
        if not G("d"): return "a->d"
        return "c->b"
    if bl == "afi":
        return "a->e" if not G("e") else "a->d"
    if bl == "abf":
        if not G("e"): return "a->e"
        if G("i"): return "a->d"
        if G("h"): return "b->c"
        return "ab->bc"
    if bl == "abe":
        return "b->f" if not G("f") else "b->c"
    if bl == "aej":
        if G("b") and G("c"): return "ae->ei" if G("d") else "a->d"
        if G("f") and G("g"): return "e->b" if G("c") else "ae->ei"
        return "j->f" if not G("f") else "j->g"
    if bl == "aeh":
        if gr == "cgj": return "h->d"
        return "ae->ei" if (G("f") and G("j")) else "eh->be"
    if bl == "bei":
        if not G("f"): return "i->f"
        return "be->eh" if G("j") else "ei->ae"
    raise SystemExit("FAIL: no gate rule for " + bl)


def ee_rule(bl, gr):
    """Table 7 (EE rule)."""
    G = lambda c: c in gr
    if bl == "acd": return "c->f" if gr in ("bgj", "gij") else "d->e"
    if bl == "ach": return "a->e" if gr == "bgj" else "h->e"
    if bl == "aci": return "i->f" if gr == "bgj" else "i->e"
    if bl == "adg": return "a->e"
    if bl == "bdg": return "b->e"
    if bl == "bdh": return "h->e"
    if bl == "bdi": return "i->e"
    if bl == "bdj": return "j->f"
    if bl == "cdj": return "c->f" if (G("a") and G("b")) else "j->f"
    if bl == "adh": return "a->e" if (gr == "bgj" or (G("b") and G("c"))) else "h->e"
    if bl == "cdh":
        if gr in ("bgi", "bij"): return "dh->ae"
        if gr == "bgj": return "c->f"
        return "h->e"
    raise SystemExit("FAIL: no EE rule for " + bl)


def sp_rule(bl, gr):
    """Table 9 (SP rule)."""
    G = lambda c: c in gr
    if bl == "abe": return "b->c"
    if bl == "ace":
        if not G("g"): return "c->g"
        if not G("d"): return "a->d"
        return "c->b"
    if bl == "aeh":
        if not G("d"): return "a->d"
        if G("j"): return "ae->ei"
        return "eh->be"
    if bl == "aei":
        if not G("c") and not G("d"): return "a->d"
        if not G("h"): return "i->h"
        return "i->j"
    if bl == "aej":
        if not G("g"): return "j->g"
        if G("c"): return "e->b"
        return "ae->ei"
    if bl == "bce": return "c->g" if G("i") else "b->a"
    if bl == "bei": return "be->eh" if G("j") else "ei->ae"
    if bl == "bej": return "e->a" if gr == "cfg" else "be->eh"
    if bl == "cej": return "j->i" if G("b") else "c->b"
    raise SystemExit("FAIL: no SP rule for " + bl)


def b9_black(bl, gr):
    """Section 3.3: at the nine candidates Black plays a->d if d is empty, else ae->ei."""
    return "a->d" if ("d" not in bl and "d" not in gr) else "ae->ei"


def b9_gray(black_move, arrival):
    """Section 3.3: after ae->dh, bc->ef; at dei/bch;G, bc->fg; else b->f."""
    if black_move == "ae->dh":
        return "bc->ef"
    if arrival == "dei/bch;G":
        return "bc->fg"
    return "b->f"


# Table 8, left half: state, Black's centre escape, Gray's answer, state reached, kind.
KE_TABLE = (
    ("EL1", "abh/gij;B", "h->e", "i->f", "abe/fgj;B", "Q"),
    ("EL2", "abj/dhi;B", "j->f", "d->e", "abf/ehi;B", "Q"),
    ("EL3", "ach/gij;B", "h->e", "i->f", "ace/fgj;B", "H_L"),
    ("EL4", "adj/bhi;B", "j->f", "b->e", "adf/ehi;B", "Q"),
    ("EL5", "adj/chi;B", "j->f", "i->e", "adf/ceh;B", "Q"),
    ("EL6", "adj/ghi;B", "j->f", "i->e", "adf/egh;B", "Q"),
)
KE_COUNTS = (10, 8, 7, 4, 6, 5)
# Table 8, right half: state, Black's move, (Gray's reply, Black's answer) or None, Gray turn reached.
BX_TABLE = (
    ("BX1", "ade/bcj;B", "ae->ei", ("bc->fg", "d->h"), "ehi/fgj;G"),
    ("BX2", "aeh/cdg;B", "eh->fi", None, "afi/cdg;G"),
    ("BX3", "aeh/cdj;B", "eh->fi", None, "afi/cdj;G"),
    ("BX4", "aeh/cgj;B", "e->f", None, "afh/cgj;G"),
    ("BX5", "beh/cij;B", "h->d", ("ij->fg", "d->a"), "abe/cfg;G"),
    ("BX6", "ceh/aij;B", "eh->be", None, "bce/aij;G"),
    ("BX7", "beh/dij;B", None, None, None),
)
# Row order of the BX table in ledger 02 (single-move exceptions first).
BX_LEDGER_ORDER = ("BX2", "BX3", "BX4", "BX6", "BX1", "BX5", "BX7")
# The 13 yielding states of classes E and B: label and state.
Q_TABLE = (
    ("Q1", "after EL1", "abe/fgj;B"), ("Q2", "after EL2", "abf/ehi;B"), ("Q3", "after EL4", "adf/ehi;B"),
    ("Q4", "after EL5", "adf/ceh;B"), ("Q5", "after EL6", "adf/egh;B"), ("Q6", "after SD4", "cde/bfg;B"),
    ("Q7", "after BX2", "afi/cdg;G"), ("Q8", "after BX3", "afi/cdj;G"), ("Q9", "after BX4", "afh/cgj;G"),
    ("Q10", "after BX6", "bce/aij;G"), ("Q11", "after BX1", "ehi/fgj;G"), ("Q12", "after BX5", "abe/cfg;G"),
    ("Q13", "BX7", "beh/dij;B"),
)
Q_BY_STATE = {st: (qid, origin) for qid, origin, st in Q_TABLE}
SQ_TABLE = (("SQ0", "afh/cgj;G"), ("SQ1", "abe/cfg;G"), ("SQ2", "dei/fgh;G"), ("SQ3", "dej/afi;G"))
# Theorem 3.7(ii): (H_L state, Black's move) -> SD id, Gray's answer, state reached, description.
SD_TABLE = {
    ("aeh/cfj;B", "h->d"): ("SD1", "fj->bf", "ade/bcf;B", "BR2 blockade `ade/bcf;B` (copy of SQ1)"),
    ("aeh/cfj;B", "e->d"): ("SD2", "f->e", "adh/cej;B", "N yielding `adh/cej;B` (q=6)"),
    ("aeh/cfj;B", "a->d"): ("SD3", "cf->fi", "deh/fij;B", "yielding `deh/fij;B` (copy of SQ1)"),
    ("ace/fgj;B", "a->d"): ("SD4", "fj->bf", "cde/bfg;B", "yielding `cde/bfg;B` (Q6, copy of SQ2)"),
    ("afh/deg;B", "h->i"): ("SD5", "g->j", "afi/dej;B", "yielding `afi/dej;B` (copy of SQ3)"),
    ("afh/deg;B", "a->b"): ("SD6", "g->c", "bfh/cde;B", "yielding `bfh/cde;B` (copy of SQ3)"),
}
# Table 15: after each of Black's two moves at SD2 (adh/cej;B) Gray's W1 is j->f, Gray on c,e,f.
SD2_WITNESS = "W1 j->f (->cef)"
DS_TABLE = (
    ("DS1", "aeh/bfj;G", "b->c", "aeh/cfj;B"), ("DS2", "aeh/fgj;G", "g->c", "aeh/cfj;B"),
    ("DS3", "aeh/cfi;G", "i->j", "aeh/cfj;B"), ("DS4", "aeh/cfg;G", "g->j", "aeh/cfj;B"),
    ("DS5", "aeh/fij;G", "fi->cf", "aeh/cfj;B"), ("DS6", "aeh/bcf;G", "bf->fj", "aeh/cfj;B"),
    ("DS7", "ace/fgi;G", "i->j", "ace/fgj;B"), ("DS8", "ace/bfg;G", "bf->fj", "ace/fgj;B"),
    ("DS9", "afh/cde;G", "c->g", "afh/deg;B"), ("DS10", "afh/dej;G", "j->g", "afh/deg;B"),
)
# Table 11 read for the start cgj/adh;B: Black's move -> Gray's answer.
START_TABLE = {
    "c->b": "a->e", "c->f": "h->e", "cg->bf": "h->e", "g->f": "d->e",
    "gj->fi": "h->e", "j->f": "h->e", "j->i": "h->e",
}
# Table 25 (the 50 rows of the lower bound): row number, Black, Gray, Black's move.
TABLE25 = (
    (1, "aci", "bde", "i->f"), (2, "aci", "bdf", "i->e"), (3, "aci", "bfh", "i->e"), (4, "aci", "efh", "i->j"),
    (5, "abj", "def", "j->i"), (6, "abi", "deg", "b->c"), (7, "abi", "dfg", "b->c"), (8, "abi", "efg", "b->c"),
    (9, "abi", "dfh", "b->c"), (10, "abi", "efh", "b->c"), (11, "abi", "dej", "b->c"), (12, "abj", "deg", "j->f"),
    (13, "abj", "dfg", "b->e"), (14, "abj", "fgh", "j->i"), (15, "abi", "egh", "b->c"), (16, "abi", "fhj", "b->c"),
    (17, "abi", "ghj", "b->c"), (18, "abj", "egi", "a->d"), (19, "bdj", "aeg", "d->h"), (20, "bdj", "efg", "d->a"),
    (21, "bdj", "egh", "b->f"), (22, "bdj", "cei", "d->h"), (23, "bdj", "efi", "d->h"), (24, "bdj", "agi", "d->h"),
    (25, "bdj", "fgi", "d->h"), (26, "bdj", "ghi", "j->f"), (27, "abj", "fgi", "ab->de"), (28, "abj", "ghi", "j->f"),
    (29, "abh", "deg", "b->f"), (30, "afh", "cde", "f->b"), (31, "abh", "def", "ab->bc"), (32, "afh", "bdg", "h->e"),
    (33, "ach", "deg", "c->f"), (34, "chj", "abd", "c->f"), (35, "fhj", "acd", "h->e"), (36, "fhj", "ade", "j->g"),
    (37, "fgh", "abd", "h->e"), (38, "fgh", "bde", "h->i"), (39, "fgh", "adi", "h->e"), (40, "fgh", "dei", "f->b"),
    (41, "bgh", "ade", "g->c"), (42, "bgh", "adi", "h->e"), (43, "bgh", "aei", "g->c"), (44, "bgh", "dfi", "h->e"),
    (45, "bgh", "dej", "b->f"), (46, "fgh", "abj", "h->d"), (47, "fgh", "adj", "h->e"), (48, "fgh", "bdj", "h->e"),
    (49, "fgh", "aej", "h->d"), (50, "fgh", "dij", "h->e"),
)
# Ledger 04: the six floors, the six expanded tree nodes, and the names of the Gray turns
# a `row -> ...` clause may point to (with the largest budget at which the node is expanded).
FLOORS = (
    ("Floor 1: V3", "aci/bef;G"), ("Floor 2: V5-F1", "abi/def;G"), ("Floor 3: V5-F2", "abi/fgh;G"),
    ("Floor 4: V5-F3", "bdj/egi;G"), ("Floor 5: M1-F", "abh/cde;G"), ("Floor 6: M2-F", "fgh/dej;G"),
)
TREE_NODES = (
    ("V5", "abj/efg;G", 6),
    ("M1-mid (`abh/cde;G` at [8])", "abh/cde;G", 8),
    ("M1 (`afh/deg;G` at [10])", "afh/deg;G", 10),
    ("M2-L6 (`bgh/dei;G` at [6])", "bgh/dei;G", 6),
    ("M2-L8 (`fgh/ade;G` at [8])", "fgh/ade;G", 8),
    ("M2 (`fhj/abd;G` at [10])", "fhj/abd;G", 10),
)
NODE_TARGETS = {
    ("aci", "bef"): ("V3", 4), ("abi", "def"): ("V5-F1", 4), ("abi", "fgh"): ("V5-F2", 4),
    ("bdj", "egi"): ("V5-F3", 4), ("abh", "cde"): ("M1-mid/F", 8), ("fgh", "dej"): ("M2-F", 4),
    ("abj", "efg"): ("V5", 6), ("afh", "deg"): ("M1", 10), ("bgh", "dei"): ("M2-L6", 6),
    ("fgh", "ade"): ("M2-L8", 8), ("fhj", "abd"): ("M2", 10),
}
ROOTS = (("abh/deg;B", "M1"), ("ach/deg;B", "M1"), ("chj/abd;B", "M2"))
# Ledger 05.
SMALL_Q = (
    ("afh/cgj;G", "SQ0"), ("abe/cfg;G", "SQ1 (=BX5 arrival)"), ("ehi/fgj;G", "BX1 arrival (TB of SQ1)"),
    ("afi/cdg;G", "BX2 arrival"), ("afi/cdj;G", "BX3 arrival"), ("afh/cgj;G", "BX4 arrival"),
    ("bce/aij;G", "BX6 arrival"), ("beh/dij;B", "BX7"),
)
SD3_STATES = (("SD1", "ade/bcf;B"), ("SD2", "adh/cej;B"), ("SD3", "deh/fij;B"))
QSTAR_PREDS = (
    ("bfg/cej;B", "b->a", "already has Black W0 `bf=>j` (b=1)"),
    ("dfg/cej;B", "d->a", "left-right copy of X* (`deg/afh;B`); bound `1 + 10 = 11`"),
)
NX_TABLE = (
    ("NX1", "deg/abh;G", "b->f"), ("NX2", "deg/ach;G", "c->f"),
    ("NX3", "deg/ahi;G", "i->f"), ("NX4", "deg/ahj;G", "j->f"),
)
EB_TABLE = (
    ("EB1/QE1", "abh/dgi;G", "d->e", "abh/egi;B"),
    ("EB2/QE2", "ach/bdg;G", "d->e", "ach/beg;B"),
    ("EB3/QE3", "ach/dgi;G", "d->e", "ach/egi;B"),
)
EB_COUNTS = (5, 4, 5)


def is_braced(bl):
    return (("e" in bl) ^ ("f" in bl)) and ("d" in bl or "g" in bl)


def is_preblock(bl, gr):
    return any(tf_word(fr, bl) in PREBLOCKS and tf_word(fr, gr) in PREBLOCKS[tf_word(fr, bl)] for fr in FRAME_ORDER)


def is_blockade(bl, gr):
    return any((tf_word(fr, bl), tf_word(fr, gr)) in BLOCKADE_REPS for fr in FRAME_ORDER)


def closing_label(bl, gr):
    """Classify the Gray turn bl/gr;G. Return (label, height) or (None, None).

    height: -1 (W1 arrival), 0 (shuttle state or brace foundation), 1..3 (gate).
    The label is the exact text a ledger must print for this board.
    """
    if is_w1_arrival_gray(bl, gr):
        return f"W1 (Black {bl}, b_wait={third_cost_owner(bl) + 1})", -1
    if not permitted_gray(bl, gr):
        return None, None
    for fr in FRAME_ORDER:
        fbl, fgr = tf_word(fr, bl), tf_word(fr, gr)
        for name, (sbl, sgr) in SHUTTLES.items():
            if (fbl, fgr) == (sbl, sgr):
                extra = "" if fr == "I" else f" ({SYM_NAME[fr]})"
                if is_braced(bl) and not is_preblock(bl, gr):
                    return f"shuttle {name} / brace foundation{extra}", 0
                return f"shuttle {name}{extra}", 0
    if is_braced(bl) and not is_preblock(bl, gr):
        for fr in FRAME_ORDER:
            fbl = tf_word(fr, bl)
            if fbl in SEVEN_SHAPES:
                extra = "" if fr == "I" else f" ({SYM_NAME[fr]})"
                return f"brace foundation {fbl}{extra}", 0
        raise SystemExit(f"FAIL: braced shape {bl} has no d-frame")
    for shape, h, cond in GATES:
        for fr in FRAME_ORDER:
            if tf_word(fr, bl) == shape and cond(tf_word(fr, gr)):
                extra = "" if fr == "I" else f" ({SYM_NAME[fr]})"
                return f"gate `<{shape}>_{h}`{extra}", h
    return None, None


def closing_height_gray(bl, gr):
    return closing_label(bl, gr)[1]


def verify_closing(bl, gr, text, allowed_heights, ctx):
    """The printed classification must be the whole regenerated label of the reached board."""
    label, h = closing_label(bl, gr)
    require(label is not None, f"{ctx}: {bl}/{gr};G is not a closing (printed {text!r})")
    require(text == label, f"{ctx}: closing label {text!r} differs from the label of {bl}/{gr};G, {label!r}")
    require(h in allowed_heights, f"{ctx}: closing {label!r} of height {h} is not allowed here")
    return h


def witness_cost(own, other, text, ctx, inline_b):
    """Check a printed W0/W1 witness of the side `own` (to move) and return its cost b.

    The cell must be exactly `W0 xy=>z` or `W1 move (->triple)`, followed by ` (b=N)` if and
    only if inline_b. The witness must be valid, N must be its cost, and it must be a
    cheapest witness (its cost equals cost_b).
    """
    m = re.fullmatch(r"W0 ([a-j]{2}=>[a-j])(?: \(b=(?P<b>\d+)\))?", text)
    if m:
        check_w0_token(own, other, m.group(1), ctx)
        c = 1
    else:
        m = re.fullmatch(r"W1 (" + MV + r") \(->([a-j]{3})\)(?: \(b=(?P<b>\d+)\))?", text)
        require(m is not None, f"{ctx}: witness cell {text!r} does not have the required form")
        nown, nother, ej = apply_directional_move(own, other, m.group(1))
        require(not ej and nown == m.group(2), f"{ctx}: W1 target of {text!r} is {nown}")
        require("e" in nown and "f" in nown and not has_w0(nother, nown), f"{ctx}: {text!r} is not a W1")
        c = 1 + third_cost_owner(nown) + 1
    printed = m.group("b")
    require((printed is not None) == inline_b, f"{ctx}: witness cell {text!r} must {'carry' if inline_b else 'not carry'} (b=...)")
    if printed is not None:
        require(int(printed) == c, f"{ctx}: printed cost b={printed} in {text!r} differs from the computed cost b={c}")
    best = cost_b(own, other)
    require(c == best, f"{ctx}: witness {text!r} costs b={c} but the cheapest witness costs b={best}")
    return c


_ASCII_PUNCT = set(r"""!"#$%&'()*+,-./:;<=>?@[\]^_`{|}~""")


def strip_markdown_code_spans(line, name, no):
    """Return text outside CommonMark inline code spans on one line, honouring backslash escapes.

    Outside code spans, a backslash before ASCII punctuation escapes that character (so \\` is
    a literal backtick, not a code-span opener, and \\< is a literal '<'). An unescaped run
    of k backticks must be closed on the same line by a run of exactly k backticks (inside a
    code span backslashes are literal, per CommonMark 6.1). Any unmatched run is rejected.
    """
    out = []
    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if ch == "\\" and i + 1 < n and line[i + 1] in _ASCII_PUNCT:
            i += 2
            continue
        if ch == "`":
            j = i
            while j < n and line[j] == "`":
                j += 1
            k = j - i
            p = j
            closed = False
            while p < n:
                if line[p] == "`":
                    q = p
                    while q < n and line[q] == "`":
                        q += 1
                    if q - p == k:
                        span_body = line[j:p]
                        m_ref = re.search(r"\]\s*:", span_body)
                        require(m_ref is None or "[" in span_body[:m_ref.start()],
                                f"{name} line {no}: reference-definition delimiter ']:' inside apparent "
                                f"code span without a matching '[' in the same span: {line!r}")
                        i = q
                        closed = True
                        break
                    p = q
                else:
                    p += 1
            require(closed, f"{name} line {no}: unmatched backtick delimiter run of length {k}: {line!r}")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_pipe_cells(line):
    """Split a pipe-table row into individual cells (respecting \\|)."""
    inner = line[1:-1] if (len(line) >= 2 and line.startswith("|") and line.endswith("|")) else line
    cells = []
    cur = []
    i = 0
    n = len(inner)
    while i < n:
        if inner[i] == "\\" and i + 1 < n and inner[i + 1] == "|":
            cur.append("\\|")
            i += 2
        elif inner[i] == "|":
            cells.append("".join(cur))
            cur = []
            i += 1
        else:
            cur.append(inner[i])
            i += 1
    cells.append("".join(cur))
    return cells


def check_markdown_text(text, name):
    """Line ends, restricted CommonMark+pipe_tables subset, inline code spans, and raw HTML."""
    require("\r" not in text, f"{name}: a bare carriage return (a Markdown renderer reads it as a line end)")
    fence_char, fence_len = None, 0
    for no, line in enumerate(text.split("\n"), 1):
        require(re.search(r"[\x00-\x08\x0b-\x1f\x7f]", line) is None,
                f"{name} line {no}: ASCII control characters other than LF are disallowed: {line!r}")
        if fence_char is not None:
            if re.match(r"^ {0,3}" + re.escape(fence_char) + "{" + str(fence_len) + r",}[ \t]*$", line):
                require(re.match(r"^" + re.escape(fence_char) + "{" + str(fence_len) + r",} *$", line) is not None,
                        f"{name} line {no}: closing code fence with leading spaces or trailing tabs is disallowed "
                        f"in the restricted subset: {line!r}")
                fence_char, fence_len = None, 0
            continue
        m_fence = re.match(r"^(`{3,}|~{3,})(.*)$", line)
        if m_fence and not (m_fence.group(1)[0] == "`" and "`" in m_fence.group(2)):
            fence_char, fence_len = m_fence.group(1)[0], len(m_fence.group(1))
            continue
        require("\t" not in line,
                f"{name} line {no}: tab characters are disallowed outside fenced blocks: {line!r}")
        require(not line.startswith(" "),
                f"{name} line {no}: leading spaces are disallowed outside fenced blocks "
                f"(indented code blocks and container-indented fences are outside the restricted subset): {line!r}")
        require(not line.startswith(">"),
                f"{name} line {no}: Markdown block quotes are disallowed in the restricted ledger subset: {line!r}")
        # Block-level reference link definitions precede inline code spans in CommonMark.
        stripped_list = line
        while True:
            nxt = re.sub(r"^(?:[-*+]|\d+[.)]|>) +", "", stripped_list)
            if nxt == stripped_list:
                break
            stripped_list = nxt
        require(re.match(r"^\\?\[[^\]]+\]:", stripped_list) is None,
                f"{name} line {no}: Markdown reference link definitions are disallowed "
                f"(even with backticks in the label): {line!r}")
        segments = _split_pipe_cells(line) if "|" in line else [line]
        for seg in segments:
            outside = strip_markdown_code_spans(seg, name, no)
            require(re.search(r"\]\s*\(|\]\s*:", outside) is None,
                    f"{name} line {no}: Markdown link syntax is disallowed outside inline code spans "
                    f"(link destinations, titles, and reference definitions are outside the restricted subset): {line!r}")
            require(re.search(r"<[A-Za-z/!?]", outside) is None,
                    f"{name} line {no}: '<' followed by a letter outside an inline code span "
                    f"(a Markdown renderer reads it as an HTML tag and drops it): {line!r}")
    require(fence_char is None, f"{name}: a fenced block is not closed")


def split_ledger(text, name):
    """Return ({heading: data rows}, sha256 of everything that is not a table data row)."""
    check_markdown_text(text, name)
    sections = {}
    prose = []
    cur = None
    stage = 0  # 0: outside a table, 1: after the header row, 2: after the separator row
    ncols = 0
    for line in text.split("\n"):
        if len(line) >= 2 and line.startswith("|") and line.endswith("|"):
            cells = [c.strip() for c in line[1:-1].split("|")]
            if stage == 0:
                require(cur is not None, f"{name}: table before the first heading")
                require(cur not in sections, f"{name}: second table under heading {cur!r}")
                sections[cur] = []
                ncols = len(cells)
                prose.append(line)
                stage = 1
            elif stage == 1:
                require(len(cells) == ncols and all(c == "---" for c in cells), f"{name}: bad separator row under {cur!r}")
                prose.append(line)
                stage = 2
            else:
                require(len(cells) == ncols, f"{name}: row with {len(cells)} cells under {cur!r}: {line!r}")
                sections[cur].append(cells)
        else:
            require(stage != 1, f"{name}: table header without separator under {cur!r}")
            stage = 0
            prose.append(line)
            if line.startswith("## ") or line.startswith("### "):
                cur = line.lstrip("#").strip()
    digest = hashlib.sha256("\n".join(prose).encode("ascii")).hexdigest()
    return sections, digest


def take(secs, name, title, ncols):
    require(title in secs, f"{name}: no table under heading {title!r}")
    rows = secs.pop(title)
    require(all(len(r) == ncols for r in rows), f"{name}: table {title!r} must have {ncols} columns")
    return rows


def grouped(rows, key, ctx):
    """Group consecutive rows by key; a key that comes back later is a duplicate or misplaced row."""
    out = []
    seen = set()
    for r in rows:
        k = key(r)
        if out and out[-1][0] == k:
            out[-1][1].append(r)
        else:
            require(k not in seen, f"{ctx}: identifier {k!r} occurs in two separate blocks (duplicate or misplaced row)")
            seen.add(k)
            out.append((k, [r]))
    return out


def check_exhaustiveness(state_str, recorded_results, ctx=""):
    bl, gr, tu = parse_state(state_str)
    own, other = (bl, gr) if tu == "B" else (gr, bl)
    expected = legal_successors(own, other)
    if not expected:
        expected = {(own, other, False)}
    require(
        set(recorded_results) == expected and len(recorded_results) == len(expected),
        f"{ctx}reply set mismatch at {state_str}: got {len(recorded_results)}, expected {len(expected)}",
    )


def black_reply(nbl, ngr, bans_c, arr_c, res_c, prescribed, allowed, ctx, w0_label="W0"):
    """One Black turn nbl/ngr;B of a closing ledger: W0 if Black has one, else the prescribed move."""
    if has_w0(nbl, ngr):
        check_w0_token(nbl, ngr, c_w0(bans_c, ctx), ctx)
        require(arr_c == "terminal", f"{ctx}: arrival cell of a W0 row must be 'terminal', got {arr_c!r}")
        require(res_c == w0_label, f"{ctx}: result cell must be {w0_label!r}, got {res_c!r}")
        return None
    require(prescribed is not None, f"{ctx}: no rule move at {nbl}/{ngr};B and Black has no W0")
    mv = c_move(bans_c, ctx)
    require(mv == prescribed, f"{ctx}: printed move {mv} differs from the prescribed move {prescribed} at {nbl}/{ngr};B")
    nbl2, ngr2, ej2 = apply_directional_move(nbl, ngr, mv)
    require(not ej2 and c_state(arr_c, ctx) == f"{nbl2}/{ngr2};G", f"{ctx}: arrival {arr_c} differs from {nbl2}/{ngr2};G")
    verify_closing(nbl2, ngr2, res_c, allowed, ctx)
    return nbl2, ngr2


def shuttle_answer(nbl, ngr):
    """Black's move at a Black turn of a shuttle (Section 3.2, Appendix D.2)."""
    if nbl == "aij":
        return "ij->fg"
    if nbl in ("ace", "abe"):
        return gate_rule(nbl, ngr)
    for fr in FRAME_ORDER:
        fbl = tf_word(fr, nbl)
        if fbl in SEVEN_SHAPES:
            return tf_move(fr, brace_rule(fbl, tf_word(fr, ngr)))
    return None


def is_copy_of(mover, other, sq_state):
    """Is the state (mover to move, other) a symmetric copy of sq_state up to the colours?"""
    sbl, sgr, stu = parse_state(sq_state)
    smover, sother = (sbl, sgr) if stu == "B" else (sgr, sbl)
    return any(tf_word(fr, mover) == smover and tf_word(fr, other) == sother for fr in FRAME_ORDER)


# ===========================================================================
# 01_BRACE_AND_GATES.md
# ===========================================================================
def verify_01(text, emit):
    name = LEDGERS[0]
    secs, digest = split_ledger(text, name)

    # 0. Worked example aeh/cfj;G (a gate of height 3; answers are Table 24)
    ex = take(secs, name, "0. Worked Example: Reading a Nontrivial Gate (`<aeh>_3` at `aeh/cfj;G`)", 5)
    require(closing_label("aeh", "cfj") == ("gate `<aeh>_3`", 3), "worked example is not gate <aeh>_3")
    got = []
    for gmv_c, bturn_c, bans_c, arr_c, res_c in ex:
        ctx = f"01 worked example {gmv_c}"
        ngr, nbl, ej = apply_directional_move("cfj", "aeh", c_move(gmv_c, ctx))
        require(not ej and f"{nbl}/{ngr};B" == c_state(bturn_c, ctx), f"{ctx}: Black turn {bturn_c}")
        got.append((ngr, nbl, ej))
        prescribed = gate_rule("aeh", ngr) if nbl == "aeh" else None
        black_reply(nbl, ngr, bans_c, arr_c, res_c, prescribed, {-1, 0, 1, 2}, ctx)
    check_exhaustiveness("aeh/cfj;G", got, "01 worked example: ")

    # 1. BR2 blockades (exact 11 representatives)
    br2 = take(secs, name, "1. BR2 Blockades (11 Representatives, 44 States)", 4)
    seen_br2 = set()
    for st_c, rows in grouped(br2, lambda r: r[0], "01 BR2"):
        st = c_state(st_c, "01 BR2")
        bl, gr, tu = parse_state(st)
        require(tu == "B" and not has_w0(bl, gr), f"01 BR2 {st}: not a Black turn without W0")
        seen_br2.add(st)
        res = []
        for _, mv_c, arr_c, wit_c in rows:
            ctx = f"01 BR2 {st} {mv_c}"
            nbl, ngr, ej = apply_directional_move(bl, gr, c_move(mv_c, ctx))
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            witness_cost(ngr, nbl, wit_c, ctx, inline_b=False)
            res.append((nbl, ngr, ej))
        check_exhaustiveness(st, res, "01 BR2: ")
    expected_br2 = {f"{bl}/{gr};B" for bl, gr in BLOCKADE_REPS}
    require(seen_br2 == expected_br2, f"01 BR2 representative set mismatch: {len(seen_br2)} vs {len(expected_br2)}")

    # 2. BR3 brace rule (exact 174 turns, move of Table 5, regenerated closing label)
    br3 = take(secs, name, "2. BR3 Brace Rule Check (All Non-Blockade, Non-W0 Braced Black Turns in d-Frame)", 5)
    seen_br3 = set()
    for sh_c, st_c, mv_c, arr_c, cls_c in br3:
        ctx = f"01 BR3 {st_c}"
        bl, gr, tu = parse_state(c_state(st_c, ctx))
        require(tu == "B" and bl == c_triple(sh_c, ctx) and bl in SEVEN_SHAPES, f"{ctx}: shape cell {sh_c}")
        require((bl, gr) not in seen_br3, f"{ctx}: duplicate BR3 row")
        seen_br3.add((bl, gr))
        require(not has_w0(bl, gr) and not is_blockade(bl, gr), f"{ctx}: W0 or blockade turn listed")
        mv = c_move(mv_c, ctx)
        prescribed = brace_rule(bl, gr)
        require(mv == prescribed, f"{ctx}: printed move {mv} differs from the Table 5 move {prescribed}")
        nbl, ngr, ej = apply_directional_move(bl, gr, mv)
        require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
        verify_closing(nbl, ngr, cls_c, {-1, 0}, ctx)
    expected_br3 = {
        (sh, "".join(g))
        for sh in SEVEN_SHAPES
        for g in combinations([c for c in CELLS if c not in sh], 3)
        if not has_w0(sh, "".join(g)) and not is_blockade(sh, "".join(g))
    }
    require(seen_br3 == expected_br3 and len(seen_br3) == 174, f"01 BR3 coverage mismatch: {len(seen_br3)} vs {len(expected_br3)}")

    # 3. BR4 pre-blockades (exact 26 representatives) + full converse
    br4 = take(secs, name, "3. BR4 Pre-Blockades (26 Representatives, 104 States)", 4)
    seen_br4 = set()
    for sh_c, st_c, mv_c, arr_c in br4:
        ctx = f"01 BR4 {st_c}"
        bl, gr, tu = parse_state(c_state(st_c, ctx))
        require(tu == "G" and bl == c_triple(sh_c, ctx) and permitted_gray(bl, gr), f"{ctx}: not an admissible Gray turn of the shape")
        require((bl, gr) not in seen_br4, f"{ctx}: duplicate BR4 row")
        seen_br4.add((bl, gr))
        ngr, nbl, ej = apply_directional_move(gr, bl, c_move(mv_c, ctx))
        require(not ej and f"{nbl}/{ngr};B" == c_state(arr_c, ctx) and is_blockade(nbl, ngr), f"{ctx}: arrival {arr_c} is not the blockade reached")
    expected_br4 = {(sh, gr) for sh, gs in PREBLOCKS.items() for gr in gs}
    require(seen_br4 == expected_br4, f"01 BR4 set mismatch: {len(seen_br4)} vs {len(expected_br4)}")
    for sh in SEVEN_SHAPES:
        for g in combinations([c for c in CELLS if c not in sh], 3):
            gr = "".join(g)
            if permitted_gray(sh, gr) and not is_preblock(sh, gr):
                for ngr, nbl, ej in legal_successors(gr, sh):
                    require(not ej and not is_blockade(nbl, ngr), f"01 BR4 converse violated at {sh}/{gr};G")

    # 4. Shuttles (exact 5 states, prescribed answers, regenerated closing labels)
    sh_rows = take(secs, name, "4. Two Shuttles (K0, K1, K2, A0, A1)", 7)
    groups = grouped(sh_rows, lambda r: r[0], "01 shuttles")
    require([k for k, _ in groups] == list(SHUTTLES), f"01 shuttle identifiers {[k for k, _ in groups]}")
    for nm, rows in groups:
        bl, gr = SHUTTLES[nm]
        require(closing_label(bl, gr)[1] == 0, f"01 shuttle {nm} is not an admissible height-0 Gray turn")
        res = []
        for _, st_c, gmv_c, bturn_c, bans_c, arr_c, cls_c in rows:
            ctx = f"01 shuttle {nm} {gmv_c}"
            require(c_state(st_c, ctx) == f"{bl}/{gr};G", f"{ctx}: state {st_c} is not shuttle {nm}")
            ngr, nbl, ej = apply_directional_move(gr, bl, c_move(gmv_c, ctx))
            require(not ej and f"{nbl}/{ngr};B" == c_state(bturn_c, ctx), f"{ctx}: Black turn {bturn_c}")
            res.append((ngr, nbl, ej))
            prescribed = None if has_w0(nbl, ngr) else shuttle_answer(nbl, ngr)
            black_reply(nbl, ngr, bans_c, arr_c, cls_c, prescribed, {-1, 0}, ctx)
        check_exhaustiveness(f"{bl}/{gr};G", res, "01 shuttles: ")

    # 5. Seven layered gates (exact 122 admissible non-foundation turns, Table 24 answers)
    g_rows = take(secs, name, "5. Seven Layered Gates (All Admissible Non-Foundation Turns and Gray Replies)", 7)
    expected_gates = set()
    for shape, h, cond in GATES:
        for gr_t in combinations([c for c in CELLS if c not in shape], 3):
            gr = "".join(gr_t)
            if cond(gr) and permitted_gray(shape, gr) and closing_height_gray(shape, gr) == h:
                expected_gates.add((f"`<{shape}>_{h}`", f"`{shape}/{gr};G`"))
    seen_gates = set()
    n_w0 = n_rule = n_pass = 0
    for (g_c, st_c), rows in grouped(g_rows, lambda r: (r[0], r[1]), "01 gates"):
        require((g_c, st_c) in expected_gates, f"01 gates: {g_c} {st_c} is not an admissible non-foundation turn of that gate")
        seen_gates.add((g_c, st_c))
        gm = fm(r"`<([a-j]{3})>_([1-3])`", g_c, "01 gates")
        gshape, gh = gm.group(1), int(gm.group(2))
        st = c_state(st_c, "01 gates")
        bl, gr, _ = parse_state(st)
        res = []
        for _, _, gmv_c, bturn_c, bans_c, arr_c, cls_c in rows:
            ctx = f"01 gate {g_c} {st} {gmv_c}"
            if gmv_c == "`pass`":
                require(not legal_successors(gr, bl), f"{ctx}: pass printed but Gray has a legal move")
                ngr, nbl, ej = gr, bl, False
                w0_label = "W0 (immobile pass)"
                n_pass += 1
            else:
                ngr, nbl, ej = apply_directional_move(gr, bl, c_move(gmv_c, ctx))
                require(not ej, f"{ctx}: ejection at an admissible gate")
                w0_label = "W0 (after centre push)" if nbl != bl else "W0"
            require(f"{nbl}/{ngr};B" == c_state(bturn_c, ctx), f"{ctx}: Black turn {bturn_c}")
            res.append((ngr, nbl, ej))
            prescribed = gate_rule(gshape, ngr) if nbl == gshape else None
            if black_reply(nbl, ngr, bans_c, arr_c, cls_c, prescribed, set(range(-1, gh)), ctx, w0_label) is None:
                n_w0 += 1
            else:
                n_rule += 1
        check_exhaustiveness(st, res, "01 gates: ")
    require(seen_gates == expected_gates and len(seen_gates) == 122, f"01 gate turn set mismatch: {len(seen_gates)} vs {len(expected_gates)}")
    require((len(g_rows), n_w0, n_rule, n_pass) == (648, 401, 247, 1), f"01 gate totals {len(g_rows)}/{n_w0}/{n_rule}/{n_pass}")

    require(not secs, f"{name}: unexpected tables {sorted(secs)}")
    require(digest == PROSE_SHA256[name], f"{name}: text outside the table data rows differs from the pinned text (sha256 {digest})")
    if emit:
        emit(f"{name} OK (worked <aeh>_3, 11 BR2, {len(seen_br3)} BR3, 26 BR4+converse, 5 shuttles, 122 gate turns / 648 replies)")


# ===========================================================================
# 02_EB_DEFENSE.md
# ===========================================================================
def verify_02(text, emit):
    name = LEDGERS[1]
    secs, digest = split_ledger(text, name)

    # 1. The 13 yielding states (74 moves), identifiers Q1-Q13 bound to their states
    q_rows = take(secs, name, "1. The 13 Yielding States of Classes E and B (Lemma Q, 74 Moves)", 5)
    require(len(q_rows) == 74, f"02 Q move count {len(q_rows)}")
    groups = grouped(q_rows, lambda r: (r[0], r[1]), "02 Q")
    require([k for k, _ in groups] == [(f"{qid} ({origin})", f"`{st}`") for qid, origin, st in Q_TABLE],
            f"02 Q: identifiers and states {[k for k, _ in groups]} differ from Q1-Q13")
    for (lbl, st_c), rows in groups:
        st = c_state(st_c, "02 Q")
        bl, gr, tu = parse_state(st)
        own, other = (bl, gr) if tu == "B" else (gr, bl)
        ntu = "G" if tu == "B" else "B"
        require(cost_q(own, other) is not None, f"02 {lbl} {st} is not yielding")
        res = []
        for _, _, mv_c, arr_c, wit_c in rows:
            ctx = f"02 {lbl} {st} {mv_c}"
            nown, nother, ej = apply_directional_move(own, other, c_move(mv_c, ctx))
            nbl, ngr = (nown, nother) if tu == "B" else (nother, nown)
            require(not ej and f"{nbl}/{ngr};{ntu}" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            witness_cost(nother, nown, wit_c, ctx, inline_b=True)
            res.append((nown, nother, ej))
        check_exhaustiveness(st, res, "02 Q: ")

    # 2. K_E (EL1-EL6, 40 moves): Table 8 escape and answer, recomputed outcomes
    ke_rows = take(secs, name, "2. Exceptional Set K_E (EL1-EL6, 40 Black Moves)", 6)
    groups = grouped(ke_rows, lambda r: (r[0], r[1]), "02 K_E")
    require([k for k, _ in groups] == [(kid, f"`{st}`") for kid, st, _, _, _, _ in KE_TABLE],
            f"02 K_E: identifiers and states {[k for k, _ in groups]} differ from EL1-EL6")
    require(tuple(len(rows) for _, rows in groups) == KE_COUNTS and len(ke_rows) == 40, "02 K_E move counts")
    for ((kid, st_c), rows), (_, st, escape, answer, reached, kind) in zip(groups, KE_TABLE):
        bl, gr, tu = parse_state(st)
        require(tu == "B" and not has_w0(bl, gr), f"02 {kid}: Black has W0")
        res = []
        escapes = 0
        for _, _, mv_c, arr_c, gresp_c, out_c in rows:
            ctx = f"02 {kid} {mv_c}"
            mv = c_move(mv_c, ctx)
            nbl, ngr, ej = apply_directional_move(bl, gr, mv)
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            res.append((nbl, ngr, ej))
            c = cost_b(ngr, nbl)
            if c is not None:
                witness_cost(ngr, nbl, gresp_c, ctx, inline_b=False)
                require(out_c == f"Gray wins (b={c})", f"{ctx}: outcome cell {out_c!r} differs from 'Gray wins (b={c})'")
                continue
            escapes += 1
            require(mv == escape, f"{ctx}: the centre escape of Table 8 is {escape}")
            m = fm(r"`(" + MV + r")` -> `(" + ST + r")`", gresp_c, ctx)
            require(m.group(1) == answer, f"{ctx}: Gray's answer {m.group(1)} differs from Table 8 ({answer})")
            ngr2, nbl2, ej2 = apply_directional_move(ngr, nbl, m.group(1))
            require(not ej2 and f"{nbl2}/{ngr2};B" == m.group(2) == reached, f"{ctx}: state reached {m.group(2)} (Table 8: {reached})")
            if kind == "Q":
                qid, origin = Q_BY_STATE[reached]
                require(origin == f"after {kid}" and cost_q(nbl2, ngr2) is not None, f"{ctx}: {reached} is not the yielding state after {kid}")
                require(out_c == f"{qid} `{reached}`", f"{ctx}: outcome cell {out_c!r} differs from '{qid} `{reached}`'")
            else:
                require(reached in HL_REPS and out_c == f"H_L `{reached}`", f"{ctx}: outcome cell {out_c!r} differs from 'H_L `{reached}`'")
        require(escapes == 1, f"02 {kid}: {escapes} moves without a Gray W0/W1 (expected the one escape)")
        check_exhaustiveness(st, res, "02 K_E: ")

    # 3. EE rule (exact 106 constellations, move of Table 7, regenerated closing label)
    ke_sym = set()
    for _, st, _, _, _, _ in KE_TABLE:
        kb, kg, _ = parse_state(st)
        for fr in FRAME_ORDER:
            ke_sym.add((tf_word(fr, kb), tf_word(fr, kg)))
    expected_ee = {
        (sh, "".join(g))
        for sh in EE_SHAPES
        for g in combinations([c for c in "abcdghij" if c not in sh], 3)
        if not has_w0(sh, "".join(g)) and (sh, "".join(g)) not in ke_sym
    }
    require(len(expected_ee) == 106, f"02 expected EE count {len(expected_ee)}")
    ee_rows = take(secs, name, "3. Class E EE Rule Arrival Check (Table 7, All 11 EE Shapes)", 5)
    seen_ee = set()
    for sh_c, st_c, mv_c, arr_c, cls_c in ee_rows:
        ctx = f"02 EE {st_c}"
        bl, gr, tu = parse_state(c_state(st_c, ctx))
        require(tu == "B" and bl == c_triple(sh_c, ctx), f"{ctx}: shape cell {sh_c}")
        require((bl, gr) in expected_ee and (bl, gr) not in seen_ee, f"{ctx}: not an EE constellation, or a duplicate row")
        seen_ee.add((bl, gr))
        mv = c_move(mv_c, ctx)
        prescribed = ee_rule(bl, gr)
        require(mv == prescribed, f"{ctx}: printed move {mv} differs from the Table 7 move {prescribed}")
        nbl, ngr, ej = apply_directional_move(bl, gr, mv)
        require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
        verify_closing(nbl, ngr, cls_c, {0, 1, 2}, ctx)
    require(seen_ee == expected_ee, f"02 EE completeness mismatch: got {len(seen_ee)}, expected {len(expected_ee)}")

    # 4. BX1-BX7 (Table 8): source, prescribed move, target Q id and state, exact q, winner
    bx_rows = take(secs, name, "4. Class B Exceptions BX1-BX7 (Table 8)", 6)
    groups = grouped(bx_rows, lambda r: r[0], "02 BX")
    require(tuple(k for k, _ in groups) == BX_LEDGER_ORDER, f"02 BX identifiers {[k for k, _ in groups]}")
    bx = {bid: rest for bid, *rest in BX_TABLE}
    for bid, rows in groups:
        st, bmove, reply, reached = bx[bid]
        bl, gr, tu = parse_state(st)
        require(tu == "B" and not has_w0(bl, gr), f"02 {bid}: Black has W0")
        for r in rows:
            require(c_state(r[1], f"02 {bid}") == st, f"02 {bid}: state cell {r[1]} is not {st}")
        if bid == "BX7":
            require(len(rows) == 1, "02 BX7 must be one row")
            q = cost_q(bl, gr)
            qid, origin = Q_BY_STATE[st]
            require(q is not None and origin == "BX7", "02 BX7 is not the yielding state Q13")
            expect = [f"(all {len(legal_successors(bl, gr))} moves)", "-", f"itself yielding {qid} (q={q})", "Gray wins"]
            for cell, want, what in zip(rows[0][2:], expect, ("Black move", "Gray reply", "witness", "outcome")):
                require(cell == want, f"02 BX7: {what} cell {cell!r} differs from {want!r}")
            continue
        nbl, ngr, ej = apply_directional_move(bl, gr, bmove)
        require(not ej, f"02 {bid}: ejection")
        if reply is None:
            require(len(rows) == 1, f"02 {bid} must be one row")
            _, _, bmv_c, gmv_c, wit_c, out_c = rows[0]
            ctx = f"02 {bid}"
            require(c_move(bmv_c, ctx) == bmove, f"{ctx}: printed move {bmv_c} differs from the Table 8 move {bmove}")
            require(f"{nbl}/{ngr};G" == reached, f"{ctx}: Table 8 move does not reach {reached}")
            q = cost_q(ngr, nbl)
            qid, origin = Q_BY_STATE[reached]
            require(q is not None and origin == f"after {bid}", f"{ctx}: {reached} is not the yielding state after {bid}")
            require(gmv_c == "(all moves)", f"{ctx}: Gray reply cell {gmv_c!r} differs from '(all moves)'")
            require(wit_c == f"arrives at `{reached}`", f"{ctx}: witness cell {wit_c!r} differs from 'arrives at `{reached}`'")
            require(out_c == f"{qid} `{reached}` (q={q})", f"{ctx}: outcome cell {out_c!r} differs from '{qid} `{reached}` (q={q})'")
            continue
        res = []
        detours = 0
        for _, _, bmv_c, gmv_c, wit_c, out_c in rows:
            ctx = f"02 {bid} {gmv_c}"
            require(c_move(bmv_c, ctx) == bmove, f"{ctx}: printed move {bmv_c} differs from the Table 8 move {bmove}")
            gmv = c_move(gmv_c, ctx)
            ngr2, nbl2, ej2 = apply_directional_move(ngr, nbl, gmv)
            require(not ej2, f"{ctx}: ejection")
            res.append((ngr2, nbl2, ej2))
            c = cost_b(nbl2, ngr2)
            if c is not None:
                witness_cost(nbl2, ngr2, wit_c, ctx, inline_b=False)
                require(out_c == f"Black wins (b={c})", f"{ctx}: outcome cell {out_c!r} differs from 'Black wins (b={c})'")
                continue
            detours += 1
            require(gmv == reply[0], f"{ctx}: the Gray reply without Black W0/W1 is {reply[0]} in Table 8")
            m = fm(r"`(" + MV + r")` -> `(" + ST + r")`", wit_c, ctx)
            require(m.group(1) == reply[1], f"{ctx}: Black's answer {m.group(1)} differs from Table 8 ({reply[1]})")
            nbl3, ngr3, ej3 = apply_directional_move(nbl2, ngr2, m.group(1))
            require(not ej3 and f"{nbl3}/{ngr3};G" == m.group(2) == reached, f"{ctx}: state reached {m.group(2)} (Table 8: {reached})")
            q = cost_q(ngr3, nbl3)
            qid, origin = Q_BY_STATE[reached]
            require(q is not None and origin == f"after {bid}", f"{ctx}: {reached} is not the yielding state after {bid}")
            require(out_c == f"{qid} `{reached}` (q={q})", f"{ctx}: outcome cell {out_c!r} differs from '{qid} `{reached}` (q={q})'")
        require(detours == 1, f"02 {bid}: {detours} Gray replies without a Black W0/W1")
        check_exhaustiveness(f"{nbl}/{ngr};G", res, f"02 {bid}: ")

    # 5. B9: nine candidates, Black's rule, the 15 safe moves and Gray's rule
    expected_nine = {
        f"{''.join(sorted(('a', 'e', x)))}/{''.join(sorted(('b', 'c', y)))};B"
        for x, y in (("d", "g"), ("d", "h"), ("g", "d"), ("g", "h"), ("g", "j"),
                     ("i", "g"), ("i", "h"), ("j", "d"), ("j", "g"))
    }
    b9b = take(secs, name, "5.1 Black's B9 Closing Move (`a->d` if `d` empty, else `ae->ei`)", 4)
    seen_nine = set()
    for st_c, mv_c, arr_c, cls_c in b9b:
        ctx = f"02 B9 Black {st_c}"
        st = c_state(st_c, ctx)
        require(st in expected_nine and st not in seen_nine, f"{ctx}: not one of the nine candidates, or a duplicate row")
        seen_nine.add(st)
        bl, gr, _ = parse_state(st)
        mv = c_move(mv_c, ctx)
        prescribed = b9_black(bl, gr)
        require(mv == prescribed, f"{ctx}: printed move {mv} differs from Black's B9 rule ({prescribed})")
        nbl, ngr, ej = apply_directional_move(bl, gr, mv)
        require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
        verify_closing(nbl, ngr, cls_c, {0, 1}, ctx)
    require(seen_nine == expected_nine, f"02 B9 candidate set mismatch: {len(seen_nine)}")

    b9g = take(secs, name, "5.2 All Safe Black Moves at the Nine Candidates (15 Moves, 13 Arrivals) and Gray's B9 Answers", 6)
    require(len(b9g) == 15, f"02 B9 safe move count {len(b9g)}")
    safe_by_cand = defaultdict(list)
    arrivals = set()
    for st_c, bmv_c, arr_c, gmv_c, arr2_c, cls_c in b9g:
        ctx = f"02 B9 Gray {st_c} {bmv_c}"
        st = c_state(st_c, ctx)
        require(st in expected_nine, f"{ctx}: not one of the nine candidates")
        bl, gr, _ = parse_state(st)
        bmv = c_move(bmv_c, ctx)
        nbl, ngr, ej = apply_directional_move(bl, gr, bmv)
        arr = f"{nbl}/{ngr};G"
        require(not ej and arr == c_state(arr_c, ctx) and not has_w0(ngr, nbl), f"{ctx}: arrival {arr_c} (or Gray has W0 there)")
        require((nbl, ngr, ej) not in safe_by_cand[st], f"{ctx}: duplicate row")
        safe_by_cand[st].append((nbl, ngr, ej))
        arrivals.add(arr)
        gmv = c_move(gmv_c, ctx)
        prescribed = b9_gray(bmv, arr)
        require(gmv == prescribed, f"{ctx}: printed answer {gmv} differs from Gray's B9 rule ({prescribed})")
        ngr2, nbl2, ej2 = apply_directional_move(ngr, nbl, gmv)
        require(not ej2 and f"{nbl2}/{ngr2};B" == c_state(arr2_c, ctx), f"{ctx}: arrival {arr2_c}")
        verify_closing(ngr2, nbl2, cls_c, {-1, 0, 1, 2, 3}, ctx)
    require(len(arrivals) == 13, f"02 B9 distinct Gray turns {len(arrivals)}")
    for st in expected_nine:
        bl, gr, _ = parse_state(st)
        for nbl, ngr, ej in legal_successors(bl, gr):
            if (nbl, ngr, ej) not in safe_by_cand[st]:
                require(not ej and has_w0(ngr, nbl), f"02 B9: unlisted safe move at {st} (to {nbl}/{ngr};G)")

    require(not secs, f"{name}: unexpected tables {sorted(secs)}")
    require(digest == PROSE_SHA256[name], f"{name}: text outside the table data rows differs from the pinned text (sha256 {digest})")
    if emit:
        emit(f"{name} OK (13 Q / 74 moves, 6 K_E / 40 moves, {len(seen_ee)} EE, BX1-BX7, 9 B9 / 15 safe moves)")


# ===========================================================================
# 03_S_STRONG_SOLUTION.md
# ===========================================================================
def verify_sd_note(note, reached, ctx):
    """Check the description of the yielding state reached by one of SD1-SD6."""
    bl, gr, tu = parse_state(reached)
    require(tu == "B", f"{ctx}: SD state {reached} must be Black to move")
    m = re.fullmatch(r"(BR2 blockade|N yielding|yielding) `(" + ST + r")`(?: \((.+)\))?", note)
    require(m is not None and m.group(2) == reached, f"{ctx}: SD description {note!r}")
    kind, _, par = m.groups()
    if kind == "BR2 blockade":
        require(is_blockade(bl, gr), f"{ctx}: {reached} is not a BR2 blockade")
    if kind == "N yielding":
        require(not (set(bl) & set("ef")) and len(set(gr) & set("ef")) == 1, f"{ctx}: {reached} is not in class N")
        require(par == f"q={cost_q(bl, gr)}", f"{ctx}: {note!r} prints a wrong q")
        return
    mp = re.fullmatch(r"(?:(Q\d+), )?copy of (SQ[0-3])", par or "")
    require(mp is not None, f"{ctx}: SD description {note!r}")
    if mp.group(1) is not None:
        require(Q_BY_STATE.get(reached, (None,))[0] == mp.group(1), f"{ctx}: {reached} is not {mp.group(1)}")
    require(is_copy_of(bl, gr, dict(SQ_TABLE)[mp.group(2)]), f"{ctx}: {reached} is not a copy of {mp.group(2)}")


def verify_03(text, emit):
    name = LEDGERS[2]
    secs, digest = split_ledger(text, name)
    hl_pairs = {tuple(st[:-2].split("/")) for st in HL_REPS}

    # 1. SP rule on all 81 non-W0 constellations: 60 closings + 18 N0 + 3 H_L
    expected_sp = {
        (sh, "".join(sorted(("f",) + g2)))
        for sh in SP_SHAPES
        for g2 in combinations([c for c in CELLS if c not in sh and c != "f"], 2)
        if not has_w0(sh, "".join(sorted(("f",) + g2)))
    }
    require(len(expected_sp) == 81, f"03 expected SP count {len(expected_sp)}")
    sp_rows = take(secs, name, "1. SP Rule Check Across All 81 Non-W0 Unbraced S Constellations (Table 9)", 5)
    seen_sp = set()
    n0_states = []
    closing_cnt = 0
    hl_found = set()
    for sh_c, st_c, cat, mv_c, arr_c in sp_rows:
        ctx = f"03 SP {st_c}"
        st = c_state(st_c, ctx)
        bl, gr, tu = parse_state(st)
        require(tu == "B" and bl == c_triple(sh_c, ctx), f"{ctx}: shape cell {sh_c}")
        require((bl, gr) in expected_sp and (bl, gr) not in seen_sp, f"{ctx}: not an SP constellation, or a duplicate row")
        seen_sp.add((bl, gr))
        q = cost_q(bl, gr)
        # H_L is recognised in the e-frame used by the table (cej/dfg is a copy of afh/deg).
        in_hl = any((tf_word(fr, bl), tf_word(fr, gr)) in hl_pairs for fr in FRAME_ORDER)
        if in_hl:
            require(cat == "H_L", f"{ctx}: category cell {cat!r} differs from 'H_L'")
            require(mv_c == "(exception)", f"{ctx}: status cell {mv_c!r} differs from '(exception)'")
            require(arr_c == "Gray wins (Section 4 below)", f"{ctx}: closing cell {arr_c!r} differs from 'Gray wins (Section 4 below)'")
            hl_found.add((bl, gr))
        elif q is not None:
            require(cat == "N0 (Q)", f"{ctx}: category cell {cat!r} differs from 'N0 (Q)'")
            require(mv_c == "(exception)", f"{ctx}: status cell {mv_c!r} differs from '(exception)'")
            want = f"yielding state (q={q}; Section 2 below)"
            require(arr_c == want, f"{ctx}: closing cell {arr_c!r} differs from {want!r}")
            n0_states.append(st)
        else:
            require(cat == "closing", f"{ctx}: category cell {cat!r} differs from 'closing'")
            mv = c_move(mv_c, ctx)
            prescribed = sp_rule(bl, gr)
            require(mv == prescribed, f"{ctx}: printed move {mv} differs from the Table 9 move {prescribed}")
            nbl, ngr, ej = apply_directional_move(bl, gr, mv)
            m_arr = fm(r"`(" + ST + r")`: (.+)", arr_c, ctx)
            require(not ej and f"{nbl}/{ngr};G" == m_arr.group(1), f"{ctx}: arrival {m_arr.group(1)}")
            verify_closing(nbl, ngr, m_arr.group(2), {-1, 0, 1, 2, 3}, ctx)
            closing_cnt += 1
    require(seen_sp == expected_sp, f"03 SP completeness mismatch: {len(seen_sp)}")
    require((closing_cnt, len(n0_states), hl_found) == (60, 18, {("ace", "fgj"), ("aeh", "cfj"), ("cej", "dfg")}),
            f"03 SP split mismatch {closing_cnt}/{len(n0_states)}/{hl_found}")

    # 2. All moves of the 18 N0 constellations
    n0_rows = take(secs, name, "2. All 18 N0 Yielding Constellations in SP (Every Black Move)", 4)
    groups = grouped(n0_rows, lambda r: r[0], "03 N0")
    require([k for k, _ in groups] == [f"`{st}`" for st in n0_states], "03 N0: states differ from the N0 rows of the SP table (or their order)")
    for st_c, rows in groups:
        st = c_state(st_c, "03 N0")
        bl, gr, _ = parse_state(st)
        res = []
        for _, mv_c, arr_c, wit_c in rows:
            ctx = f"03 N0 {st} {mv_c}"
            nbl, ngr, ej = apply_directional_move(bl, gr, c_move(mv_c, ctx))
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            witness_cost(ngr, nbl, wit_c, ctx, inline_b=True)
            res.append((nbl, ngr, ej))
        check_exhaustiveness(st, res, "03 N0: ")
    require(len(n0_rows) == 124, f"03 N0 move count {len(n0_rows)}")

    # 3. SQ0-SQ3 (20 moves), identifiers bound to their states
    sq_rows = take(secs, name, "3. The Four Small Yielding States SQ0-SQ3 (20 Moves)", 5)
    require(len(sq_rows) == 20, f"03 SQ move count {len(sq_rows)}")
    groups = grouped(sq_rows, lambda r: (r[0], r[1]), "03 SQ")
    require([k for k, _ in groups] == [(sid, f"`{st}`") for sid, st in SQ_TABLE], f"03 SQ: identifiers and states {[k for k, _ in groups]}")
    for (sid, st_c), rows in groups:
        st = c_state(st_c, "03 SQ")
        bl, gr, tu = parse_state(st)
        require(tu == "G" and cost_q(gr, bl) is not None, f"03 {sid} {st} is not a yielding Gray turn")
        res = []
        for _, _, mv_c, arr_c, wit_c in rows:
            ctx = f"03 {sid} {mv_c}"
            ngr, nbl, ej = apply_directional_move(gr, bl, c_move(mv_c, ctx))
            require(not ej and f"{nbl}/{ngr};B" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            witness_cost(nbl, ngr, wit_c, ctx, inline_b=True)
            res.append((ngr, nbl, ej))
        check_exhaustiveness(st, res, "03 SQ: ")

    # 4. H_L (3 representatives, 24 moves) and the six lines SD1-SD6
    hl_rows = take(secs, name, "4. H_L (All 24 Black Moves, SD1-SD6) and H_W", 5)
    require(len(hl_rows) == 24, f"03 H_L move count {len(hl_rows)}")
    groups = grouped(hl_rows, lambda r: r[0], "03 H_L")
    require([k for k, _ in groups] == [f"`{st}`" for st in HL_REPS], f"03 H_L states {[k for k, _ in groups]}")
    seen_sd = []
    for st_c, rows in groups:
        st = c_state(st_c, "03 H_L")
        bl, gr, _ = parse_state(st)
        require(not has_w0(bl, gr), f"03 H_L {st}: Black has W0")
        res = []
        for _, mv_c, arr_c, gresp_c, out_c in rows:
            ctx = f"03 H_L {st} {mv_c}"
            m_mv = fm(r"`(" + MV + r")`(?: \((SD[1-6])\))?", mv_c, ctx)
            mv, sd_printed = m_mv.groups()
            nbl, ngr, ej = apply_directional_move(bl, gr, mv)
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            res.append((nbl, ngr, ej))
            c = cost_b(ngr, nbl)
            if c is not None:
                require(sd_printed is None and (st, mv) not in SD_TABLE, f"{ctx}: SD label on a move that gives Gray W0/W1")
                witness_cost(ngr, nbl, gresp_c, ctx, inline_b=False)
                require(out_c == f"Gray wins (b={c})", f"{ctx}: outcome cell {out_c!r} differs from 'Gray wins (b={c})'")
                continue
            require((st, mv) in SD_TABLE, f"{ctx}: move without Gray W0/W1 is not one of SD1-SD6")
            sid, answer, reached, note = SD_TABLE[(st, mv)]
            require(sd_printed == sid, f"{ctx}: SD label {sd_printed} differs from {sid}")
            seen_sd.append(sid)
            m = fm(r"`(" + MV + r")` -> `(" + ST + r")`", gresp_c, ctx)
            require(m.group(1) == answer, f"{ctx}: Gray's answer {m.group(1)} differs from Theorem 3.7(ii) ({answer})")
            ngr2, nbl2, ej2 = apply_directional_move(ngr, nbl, m.group(1))
            require(not ej2 and f"{nbl2}/{ngr2};B" == m.group(2) == reached, f"{ctx}: state reached {m.group(2)} ({sid}: {reached})")
            q = cost_q(nbl2, ngr2)
            require(q is not None, f"{ctx}: {reached} is not yielding")
            verify_sd_note(note, reached, ctx)
            require(out_c == f"{note}, q={q}", f"{ctx}: outcome cell {out_c!r} differs from '{note}, q={q}'")
        check_exhaustiveness(st, res, "03 H_L: ")
    require(sorted(seen_sd) == ["SD1", "SD2", "SD3", "SD4", "SD5", "SD6"], f"03 H_L SD lines {seen_sd}")
    # H_W: aei/cfj;B, i->h reaches the colour swap and left-right reflection of aeh/cfj;B.
    hbl, hgr, hej = apply_directional_move("aei", "cfj", "i->h")
    require(not hej and (tf_word("L", hgr), tf_word("L", hbl)) == ("aeh", "cfj"), "03 H_W reduction")

    # 5. DN-S (DS1-DS10): exact reverse-edge enumeration over all class-S Gray turns
    hl_targets = {tuple(st[:-2].split("/")) for st in HL_REPS}
    expected_ds = set()
    for b_t in combinations(CELLS, 3):
        bl = "".join(b_t)
        if not (("e" in bl) ^ ("f" in bl)):
            continue
        for g_t in combinations([c for c in CELLS if c not in bl], 3):
            gr = "".join(g_t)
            if not (("e" in gr) ^ ("f" in gr)):
                continue
            for ngr, nbl, ej in legal_successors(gr, bl):
                if not ej and (nbl, ngr) in hl_targets:
                    expected_ds.add((f"{bl}/{gr};G", f"{nbl}/{ngr};B"))
    require(expected_ds == {(st, tgt) for _, st, _, tgt in DS_TABLE} and len(expected_ds) == 10,
            f"03 DS: reverse-edge enumeration ({len(expected_ds)}) differs from DS1-DS10")
    ds_rows = take(secs, name, "5. DN-S Predecessors (DS1-DS10, All 10 Class-S Gray Predecessors of H_L)", 5)
    require([r[0] for r in ds_rows] == [d[0] for d in DS_TABLE], f"03 DS identifiers {[r[0] for r in ds_rows]}")
    for (did, st_c, gmv_c, tgt_c, wit_c), (_, st, gmove, tgt) in zip(ds_rows, DS_TABLE):
        ctx = f"03 {did}"
        require(c_state(st_c, ctx) == st, f"{ctx}: predecessor cell {st_c} is not {st}")
        bl, gr, _ = parse_state(st)
        gmv = c_move(gmv_c, ctx)
        ngr, nbl, ej = apply_directional_move(gr, bl, gmv)
        require(gmv == gmove and not ej and f"{nbl}/{ngr};B" == c_state(tgt_c, ctx) == tgt, f"{ctx}: move {gmv} / target {tgt_c}")
        c = cost_b(gr, bl)
        if has_w0(gr, bl):
            check_w0_token(gr, bl, fm(r"W0 `([a-j]{2}=>[a-j])`", wit_c, ctx).group(1), ctx)
        elif c is not None:
            m = fm(r"W1 `(" + MV + r")` \(b=(\d+)\)", wit_c, ctx)
            ngr2, nbl2, ej2 = apply_directional_move(gr, bl, m.group(1))
            require(not ej2 and "e" in ngr2 and "f" in ngr2 and not has_w0(nbl2, ngr2), f"{ctx}: {wit_c!r} is not a W1")
            wc = 1 + third_cost_owner(ngr2) + 1
            require(int(m.group(2)) == wc, f"{ctx}: printed cost b={m.group(2)} in {wit_c!r} differs from the computed cost b={wc}")
            require(wc == c, f"{ctx}: witness {wit_c!r} costs b={wc} but the cheapest witness costs b={c}")
        else:
            m = fm(r"H_W \(swap\+(L|R) of `aei/cfj;B`\)", wit_c, ctx)
            fr = m.group(1)
            require(tf_word(fr, gr) == "aei" and tf_word(fr, bl) == "cfj", f"{ctx}: {st} is not the colour swap and {fr}-copy of aei/cfj;B")

    # 6. Standard start (Table 11)
    st_rows = take(secs, name, "6. Standard Start Reduction (`cgj/adh;B`, Mirror of Table 11)", 5)
    got_start = []
    for bmv_c, mid_c, gmv_c, arr_c, cls_c in st_rows:
        ctx = f"03 start {bmv_c}"
        bmv = c_move(bmv_c, ctx)
        nbl, ngr, ej = apply_directional_move("cgj", "adh", bmv)
        require(not ej and f"{nbl}/{ngr};G" == c_state(mid_c, ctx), f"{ctx}: Gray turn {mid_c}")
        got_start.append((nbl, ngr, ej))
        gmv = c_move(gmv_c, ctx)
        require(START_TABLE.get(bmv) == gmv, f"{ctx}: Gray's answer {gmv} differs from Table 11 ({START_TABLE.get(bmv)})")
        ngr2, nbl2, ej2 = apply_directional_move(ngr, nbl, gmv)
        require(not ej2 and f"{nbl2}/{ngr2};B" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
        verify_closing(ngr2, nbl2, cls_c, {0, 3}, ctx)
    check_exhaustiveness("cgj/adh;B", got_start, "03 start: ")
    sbl, sgr, sej = apply_directional_move("cgj", "adh", "j->f")
    require(not sej and closing_label(sbl, sgr)[0] == "brace foundation ade (left-right)", "03 start: Black's first move j->f")

    require(not secs, f"{name}: unexpected tables {sorted(secs)}")
    require(digest == PROSE_SHA256[name], f"{name}: text outside the table data rows differs from the pinned text (sha256 {digest})")
    if emit:
        emit(f"{name} OK (81 SP = 60+18+3, {len(n0_rows)} N0 moves, 20 SQ, 24 H_L / SD1-SD6, 10 DS, 7 start moves)")


# ===========================================================================
# 04_DISTANCE_LOWER.md
# ===========================================================================
def table25_lookup():
    """(Black, Gray) of a Black turn -> (row number, frame, move), smallest row and first frame."""
    out = {}
    for n, bl, gr, mv in TABLE25:
        for fr in FRAME_ORDER:
            key = (tf_word(fr, bl), tf_word(fr, gr))
            if key not in out:
                out[key] = (n, fr, tf_move(fr, mv))
    return out


def verify_04(text, emit):
    name = LEDGERS[3]
    secs, digest = split_ledger(text, name)
    t25 = table25_lookup()
    require(len(TABLE25) == 50 and [r[0] for r in TABLE25] == list(range(1, 51)), "04 Table 25 transcription")
    bmove_table = {}

    def table25_answer(nbl, ngr, bans_c, arr_c, ctx):
        """Black's answer cell `move` (#n, frame) must be the Table 25 row of this Black turn."""
        require((nbl, ngr) in t25, f"{ctx}: Black turn {nbl}/{ngr};B is not covered by Table 25")
        n, fr, mv = t25[(nbl, ngr)]
        want = f"`{mv}` (#{n}, {SYM_NAME[fr]})"
        require(bans_c == want, f"{ctx}: Black answer cell {bans_c!r} differs from the Table 25 reference {want!r}")
        nbl2, ngr2, ej2 = apply_directional_move(nbl, ngr, mv)
        require(not ej2 and ngr2 == ngr and c_state(arr_c, ctx) == f"{nbl2}/{ngr2};G", f"{ctx}: arrival {arr_c}")
        bmove_table[(nbl, ngr)] = (nbl2, ngr2)
        return nbl2, ngr2

    # 1. The six floors (42 Gray moves)
    f_rows = take(secs, name, "1. The Six Floor States (All 42 Gray Moves, Closing at [4])", 7)
    require(len(f_rows) == 42, f"04 floor move count {len(f_rows)}")
    groups = grouped(f_rows, lambda r: (r[0], r[1]), "04 floors")
    require([k for k, _ in groups] == [(fn, f"`{st}`") for fn, st in FLOORS], f"04 floors: identifiers and states {[k for k, _ in groups]}")
    immune_cnt = w0_cnt = 0
    for (fn, st_c), rows in groups:
        st = c_state(st_c, "04 floors")
        bl, gr, _ = parse_state(st)
        require(not has_w0(gr, bl), f"04 {fn}: Gray has W0")
        res = []
        for _, _, gmv_c, bturn_c, bans_c, arr_c, cl_c in rows:
            ctx = f"04 {fn} {gmv_c}"
            ngr, nbl, ej = apply_directional_move(gr, bl, c_move(gmv_c, ctx))
            require(not ej and f"{nbl}/{ngr};B" == c_state(bturn_c, ctx), f"{ctx}: Black turn {bturn_c}")
            res.append((ngr, nbl, ej))
            if has_w0(nbl, ngr):
                check_w0_token(nbl, ngr, c_w0(bans_c, ctx), ctx)
                require(arr_c == "terminal" and cl_c == "W0", f"{ctx}: W0 row must end 'terminal | W0'")
                w0_cnt += 1
                continue
            nbl2, ngr2 = table25_answer(nbl, ngr, bans_c, arr_c, ctx)
            require(not has_w0(ngr2, nbl2), f"{ctx}: Gray has W0 after the floor dodge")
            if nbl2 in IMMUNE:
                want = f"floor dodge (immune `{nbl2}`)"
                immune_cnt += 1
            else:
                want = "floor dodge (no Gray W0)"
            require(cl_c == want, f"{ctx}: clause cell {cl_c!r} differs from {want!r}")
        check_exhaustiveness(st, res, "04 floors: ")
    require((w0_cnt, immune_cnt) == (6, 22), f"04 floor summary {w0_cnt}/{immune_cnt}")

    # 2. The upper proof tree
    u_rows = take(secs, name, "2. Upper Proof Tree: V5 `[6]`, M1 `[8]`/`[10]`, M2 `[6]`/`[8]`/`[10]`, and Three Roots `[11]`", 7)
    groups = grouped(u_rows, lambda r: (r[0], r[1]), "04 tree")
    require([k for k, _ in groups] == [(nm, f"`{st}` `[{b}]`") for nm, st, b in TREE_NODES],
            f"04 tree: node names, states and budgets {[k for k, _ in groups]}")
    for ((nm, _), rows), (_, st, budget) in zip(groups, TREE_NODES):
        bl, gr, _ = parse_state(st)
        require(not has_w0(gr, bl), f"04 node {nm}: Gray has W0")
        res = []
        for _, _, gmv_c, bturn_c, bans_c, arr_c, cl_c in rows:
            ctx = f"04 node {nm} {gmv_c}"
            ngr, nbl, ej = apply_directional_move(gr, bl, c_move(gmv_c, ctx))
            require(not ej, f"{ctx}: ejection")
            want_turn = f"`{nbl}/{ngr};B` `[{budget - 1}]`"
            require(bturn_c == want_turn, f"{ctx}: Black turn cell {bturn_c!r} differs from {want_turn!r}")
            res.append((ngr, nbl, ej))
            if has_w0(nbl, ngr):
                check_w0_token(nbl, ngr, c_w0(bans_c, ctx), ctx)
                require(arr_c == "terminal" and cl_c == "W0", f"{ctx}: W0 row must end 'terminal | W0'")
                continue
            nbl2, ngr2 = table25_answer(nbl, ngr, bans_c, arr_c, ctx)
            label, h = closing_label(nbl2, ngr2)
            if h is not None:
                want = f"entry: {label}"
            else:
                target = None
                for fr in FRAME_ORDER:
                    key = (tf_word(fr, nbl2), tf_word(fr, ngr2))
                    if key in NODE_TARGETS:
                        target = (NODE_TARGETS[key], fr)
                        break
                require(target is not None, f"{ctx}: {nbl2}/{ngr2};G is neither a closing nor a named node")
                (tname, tbudget), fr = target
                require(budget - 2 <= tbudget, f"{ctx}: node {tname} is expanded at [{tbudget}] only, needed at [{budget - 2}]")
                extra = "" if fr == "I" else f" ({SYM_NAME[fr]})"
                want = f"row -> {tname}{extra} `[{budget - 2}]`"
            require(cl_c == want, f"{ctx}: closing clause {cl_c!r} differs from {want!r} for the reached board {nbl2}/{ngr2};G")
        check_exhaustiveness(st, res, "04 tree: ")

    # The three roots
    r_rows = take(secs, name, "Three Roots at `[11]` (Theorem 4.9)", 4)
    require(len(r_rows) == len(ROOTS), f"04 roots count {len(r_rows)}")
    for (st_c, mv_c, arr_c, via_c), (st, node) in zip(r_rows, ROOTS):
        ctx = f"04 root {st}"
        require(c_state(st_c, ctx) == st, f"{ctx}: root cell {st_c}")
        bl, gr, _ = parse_state(st)
        nbl, ngr = table25_answer(bl, gr, mv_c, arr_c, ctx)
        require(NODE_TARGETS.get((nbl, ngr)) == (node, 10), f"{ctx}: arrival {nbl}/{ngr};G is not node {node}")
        require(via_c == f"{node} `[10]`", f"{ctx}: cell {via_c!r} differs from '{node} `[10]`'")

    # Budget recursion from the ledger's own Black answers: the roots close at [11] and not at [12].
    sym_table = {}
    for (bl, gr), (nbl, ngr) in bmove_table.items():
        for fr in FRAME_ORDER:
            sym_table[(tf_word(fr, bl), tf_word(fr, gr))] = (tf_word(fr, nbl), tf_word(fr, ngr))

    def closes_gray(bl, gr, n):
        if n == 0:
            return True
        if has_w0(gr, bl):
            return False
        return all(not ej and closes_black(nbl, ngr, n - 1) for ngr, nbl, ej in legal_successors(gr, bl))

    def closes_black(bl, gr, n):
        if n == 0 or has_w0(bl, gr):
            return True
        if (bl, gr) not in sym_table:
            return False
        nbl, ngr = sym_table[(bl, gr)]
        if closing_height_gray(nbl, ngr) is not None:
            return True
        if n <= 3 and not has_w0(ngr, nbl):
            return True
        return n >= 2 and closes_gray(nbl, ngr, n - 1)

    for st, _ in ROOTS:
        rbl, rgr, _ = parse_state(st)
        require(closes_black(rbl, rgr, 11), f"04 root {st} failed to close at [11] using ledger moves")
        require(not closes_black(rbl, rgr, 12), f"04 root {st} unexpectedly closed at [12]")

    require(not secs, f"{name}: unexpected tables {sorted(secs)}")
    require(digest == PROSE_SHA256[name], f"{name}: text outside the table data rows differs from the pinned text (sha256 {digest})")
    if emit:
        emit(f"{name} OK (6 floors / 42 moves = 6 W0 + 36 dodges / 22 immune; 6 tree nodes with Table 25 row and frame references; all 3 roots close at [11] and not [12])")


# ===========================================================================
# 05_DISTANCE_UPPER.md
# ===========================================================================
def verify_05(text, emit):
    name = LEDGERS[4]
    secs, digest = split_ledger(text, name)

    # 1. Lemma 4.3 (Q8 / Q*)
    q8 = take(secs, name, "1. Lemma 4.3 (Q8): Slow-Word S-Yielding States (`cej/afg;B` and `bej/afg;B`)", 5)
    groups = grouped(q8, lambda r: r[0], "05 Q8")
    require([k for k, _ in groups] == ["`cej/afg;B`", "`bej/afg;B`"], f"05 Q8 states {[k for k, _ in groups]}")
    max_b = {}
    for st_c, rows in groups:
        st = c_state(st_c, "05 Q8")
        bl, gr, _ = parse_state(st)
        res = []
        costs = []
        for _, mv_c, arr_c, wit_c, b_c in rows:
            ctx = f"05 Q8 {st} {mv_c}"
            nbl, ngr, ej = apply_directional_move(bl, gr, c_move(mv_c, ctx))
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            c = witness_cost(ngr, nbl, wit_c, ctx, inline_b=False)
            require(b_c == str(c), f"{ctx}: cost cell {b_c!r} differs from the computed cost b={c}")
            res.append((nbl, ngr, ej))
            costs.append(c)
        check_exhaustiveness(st, res, "05 Q8: ")
        max_b[st] = max(costs)
        require(1 + max_b[st] == cost_q(bl, gr), f"05 Q8 {st}: q")
    require(max_b == {"cej/afg;B": 9, "bej/afg;B": 5}, f"05 Q8 max b {max_b}")

    # 2. Costs q of the small yielding states
    sq = take(secs, name, "2. Exact Cost q of the Small Yielding States Used in Class B and H_L", 5)
    require([(r[0], r[1]) for r in sq] == [(f"`{st}`", lbl) for st, lbl in SMALL_Q], f"05 small Q: states and labels {[(r[0], r[1]) for r in sq]}")
    bx_reached = {bid: reached for bid, _, _, _, reached in BX_TABLE}
    sqs = dict(SQ_TABLE)
    for (st_c, lbl, nmoves_c, mb_c, q_c), (st, _) in zip(sq, SMALL_Q):
        ctx = f"05 small Q {st}"
        bl, gr, tu = parse_state(st)
        own, other = (bl, gr) if tu == "B" else (gr, bl)
        for m in re.finditer(r"(BX\d) arrival", lbl):
            require(bx_reached[m.group(1)] == st, f"{ctx}: not the arrival of {m.group(1)}")
        if lbl.startswith("SQ"):
            require(sqs[lbl[:3]] == st, f"{ctx}: not {lbl[:3]}")
        if lbl == "BX1 arrival (TB of SQ1)":
            sb, sg, _ = parse_state(sqs["SQ1"])
            require((tf_word("H", sb), tf_word("H", sg)) == (bl, gr), f"{ctx}: not the top-bottom copy of SQ1")
        if lbl == "BX7":
            require(st == dict((b[0], b[1]) for b in BX_TABLE)["BX7"], f"{ctx}: not BX7")
        succs = legal_successors(own, other)
        q = cost_q(own, other)
        require(q is not None, f"{ctx}: not yielding")
        want = [str(len(succs)), str(q - 1), str(q)]
        require([nmoves_c, mb_c, q_c] == want, f"{ctx}: cells {[nmoves_c, mb_c, q_c]} differ from the computed {want}")

    bx6 = take(secs, name, "BX6 (`ceh/aij;B` -> `eh->be` -> `bce/aij;G`): All Gray Moves and Cost Bounds", 4)
    got_bx6 = []
    for mv_c, arr_c, wit_c, note in bx6:
        ctx = f"05 BX6 {mv_c}"
        ngr, nbl, ej = apply_directional_move("aij", "bce", c_move(mv_c, ctx))
        require(not ej and f"{nbl}/{ngr};B" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
        c = witness_cost(nbl, ngr, wit_c, ctx, inline_b=True)
        got_bx6.append((ngr, nbl, ej))
        want = ""
        if (nbl, ngr) == ("bce", "dij"):
            # The archive and the Lean table play c->f here, a W1 that is not the cheapest.
            abl, agr, aej = apply_directional_move(nbl, ngr, "c->f")
            require(not aej and "e" in abl and "f" in abl and not has_w0(agr, abl), f"{ctx}: c->f is not a W1")
            alt = 1 + third_cost_owner(abl) + 1
            cheap = fm(r"W1 (" + MV + r") \(->[a-j]{3}\) \(b=\d+\)", wit_c, ctx).group(1)
            want = f"archive/Lean plays `c->f` (b={alt}, total {alt + 2}); cheapest `{cheap}` gives b={c} (total {c + 2})"
        require(note == want, f"{ctx}: note cell {note!r} differs from {want!r}")
    check_exhaustiveness("bce/aij;G", got_bx6, "05 BX6: ")

    # 3. SD1-SD3 (Table 15)
    sd = take(secs, name, "3. SD1-SD3 Yielding States Reached from `aeh/cfj;B` (Table 15)", 6)
    groups = grouped(sd, lambda r: (r[0], r[1]), "05 SD")
    require([k for k, _ in groups] == [(sid, f"`{st}`") for sid, st in SD3_STATES], f"05 SD: identifiers and states {[k for k, _ in groups]}")
    sd_reached = {v[0]: v[2] for v in SD_TABLE.values()}
    for (sid, st_c), rows in groups:
        st = c_state(st_c, "05 SD")
        require(sd_reached[sid] == st, f"05 {sid}: {st} is not the state reached by {sid} in ledger 03")
        bl, gr, _ = parse_state(st)
        res = []
        for _, _, mv_c, arr_c, wit_c, b_c in rows:
            ctx = f"05 {sid} {mv_c}"
            nbl, ngr, ej = apply_directional_move(bl, gr, c_move(mv_c, ctx))
            require(not ej and f"{nbl}/{ngr};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            c = witness_cost(ngr, nbl, wit_c, ctx, inline_b=False)
            require(b_c == str(c), f"{ctx}: cost cell {b_c!r} differs from the computed cost b={c}")
            if sid == "SD2":
                require(wit_c == SD2_WITNESS, f"{ctx}: witness {wit_c!r} differs from Table 15 ({SD2_WITNESS})")
            res.append((nbl, ngr, ej))
        check_exhaustiveness(st, res, "05 SD: ")

    # 4.1 Class-S Black-to-move predecessors of Q* = afg/cej;G (exact reverse-edge enumeration)
    exp_qstar = set()
    for b_t in combinations(CELLS, 3):
        bl = "".join(b_t)
        if not (("e" in bl) ^ ("f" in bl)):
            continue
        for g_t in combinations([c for c in CELLS if c not in bl], 3):
            gr = "".join(g_t)
            if not (("e" in gr) ^ ("f" in gr)):
                continue
            for nbl, ngr, ej in legal_successors(bl, gr):
                if not ej and (nbl, ngr) == ("afg", "cej"):
                    exp_qstar.add(f"{bl}/{gr};B")
    require(exp_qstar == {r[0] for r in QSTAR_PREDS}, f"05 Q* predecessors {sorted(exp_qstar)}")
    tbl_qstar = take(secs, name, "4.1 Class-S Predecessors of Q* (`afg/cej;G`, Black to move)", 3)
    require(len(tbl_qstar) == len(QSTAR_PREDS), "05 Q* predecessor count")
    for (st_c, mv_c, status_c), (st, mv, status) in zip(tbl_qstar, QSTAR_PREDS):
        ctx = f"05 Q* predecessor {st}"
        require(c_state(st_c, ctx) == st and c_move(mv_c, ctx) == mv, f"{ctx}: cells {st_c} {mv_c}")
        bl, gr, _ = parse_state(st)
        nbl, ngr, ej = apply_directional_move(bl, gr, mv)
        require(not ej and (nbl, ngr) == ("afg", "cej"), f"{ctx}: {mv} does not reach Q*")
        require(status_c == status, f"{ctx}: status cell {status_c!r} differs from {status!r}")
        if has_w0(bl, gr):
            check_w0_token(bl, gr, fm(r"already has Black W0 `([a-j]{2}=>[a-j])` \(b=1\)", status_c, ctx).group(1), ctx)
        else:
            require(tf_word("L", bl) == "deg" and tf_word("L", gr) == "afh", f"{ctx}: not the left-right copy of X*")

    # 4.2 Class-N Gray-to-move predecessors NX1-NX4 of X* = deg/afh;B
    exp_nx = set()
    for b_t in combinations(CELLS, 3):
        bl = "".join(b_t)
        if not (("e" in bl) ^ ("f" in bl)):
            continue
        for g_t in combinations([c for c in CELLS if c not in bl], 3):
            gr = "".join(g_t)
            if "e" in gr or "f" in gr:
                continue
            for ngr, nbl, ej in legal_successors(gr, bl):
                if not ej and (nbl, ngr) == ("deg", "afh"):
                    exp_nx.add(f"{bl}/{gr};G")
    require(exp_nx == {r[1] for r in NX_TABLE} and len(exp_nx) == 4, f"05 NX predecessors {sorted(exp_nx)}")
    tbl_nx = take(secs, name, "4.2 Class-N Predecessors NX1-NX4 of X* (`deg/afh;B`, Gray to move)", 4)
    require([r[0] for r in tbl_nx] == [n[0] for n in NX_TABLE],
            f"05 NX: identifiers {[r[0] for r in tbl_nx]} differ from NX1-NX4 (each exactly once, in order)")
    for (nxid, st_c, mv_c, swap_c), (_, st, mv) in zip(tbl_nx, NX_TABLE):
        ctx = f"05 {nxid}"
        require(c_state(st_c, ctx) == st and c_move(mv_c, ctx) == mv, f"{ctx}: cells {st_c} {mv_c} differ from {st} {mv}")
        bl, gr, _ = parse_state(st)
        ngr, nbl, ej = apply_directional_move(gr, bl, mv)
        require(not ej and (nbl, ngr) == ("deg", "afh"), f"{ctx}: {mv} does not reach X*")
        want = None
        for tname, (tb, tg) in (("T1", ("abh", "deg")), ("T2", ("ach", "deg"))):
            if (gr, bl) == (tb, tg):
                want = f"{tname} `{tb}/{tg};B`"
            elif (tf_word("H", gr), tf_word("H", bl)) == (tb, tg):
                want = f"top-bottom copy of {tname}"
        require(swap_c == want, f"{ctx}: colour-swap cell {swap_c!r} differs from {want!r}")

    # 4.3 Class-E Gray-to-move predecessors EB1-EB3 of T1/T2 and the alternatives QE1-QE3
    exp_eb = set()
    for b_t in combinations("abcdghij", 3):
        bl = "".join(b_t)
        for g_t in combinations([c for c in "abcdghij" if c not in bl], 3):
            gr = "".join(g_t)
            for ngr, nbl, ej in legal_successors(gr, bl):
                if not ej and (nbl, ngr) in (("abh", "deg"), ("ach", "deg")):
                    exp_eb.add(f"{bl}/{gr};G")
    require(exp_eb == {r[1] for r in EB_TABLE} and len(exp_eb) == 3, f"05 EB predecessors {sorted(exp_eb)}")
    qe = take(secs, name, "4.3 Class-E Predecessors EB1-EB3 of T1/T2 and Yielding Alternatives QE1-QE3 (14 Black Moves)", 7)
    require(len(qe) == 14, f"05 QE count {len(qe)}")
    groups = grouped(qe, lambda r: r[0], "05 EB/QE")
    require([k for k, _ in groups] == [e[0] for e in EB_TABLE], f"05 EB/QE identifiers {[k for k, _ in groups]}")
    require(tuple(len(rows) for _, rows in groups) == EB_COUNTS, "05 QE move counts")
    for (eid, rows), (_, est, alt, qst) in zip(groups, EB_TABLE):
        ebl, egr, _ = parse_state(est)
        ngr, nbl, ej = apply_directional_move(egr, ebl, alt)
        require(not ej and f"{nbl}/{ngr};B" == qst, f"05 {eid}: {alt} does not reach {qst}")
        q = cost_q(nbl, ngr)
        require(q is not None and q <= 10, f"05 {eid}: {qst} is not yielding with q <= 10")
        res = []
        for _, est_c, alt_c, qst_c, bmv_c, arr_c, wit_c in rows:
            ctx = f"05 {eid} {bmv_c}"
            require(c_state(est_c, ctx) == est and c_move(alt_c, ctx) == alt, f"{ctx}: cells {est_c} {alt_c} differ from {est} {alt}")
            require(qst_c == f"`{qst}` (q={q})", f"{ctx}: QE cell {qst_c!r} differs from '`{qst}` (q={q})'")
            nbl2, ngr2, ej2 = apply_directional_move(nbl, ngr, c_move(bmv_c, ctx))
            require(not ej2 and f"{nbl2}/{ngr2};G" == c_state(arr_c, ctx), f"{ctx}: arrival {arr_c}")
            witness_cost(ngr2, nbl2, wit_c, ctx, inline_b=True)
            res.append((nbl2, ngr2, ej2))
        check_exhaustiveness(qst, res, "05 QE: ")

    require(not secs, f"{name}: unexpected tables {sorted(secs)}")
    require(digest == PROSE_SHA256[name], f"{name}: text outside the table data rows differs from the pinned text (sha256 {digest})")
    if emit:
        emit(f"{name} OK (Q8/Q*, small Q, BX6, SD1-SD3 with the Table 15 witness, exact reverse-edge Q*/NX/EB, 14 QE moves)")


VERIFIERS = dict(zip(LEDGERS, (verify_01, verify_02, verify_03, verify_04, verify_05)))


def consistency():
    """Internal consistency of the transcribed tables (no ledger text involved)."""
    for name, (bl, gr) in SHUTTLES.items():
        require(permitted_gray(bl, gr), f"shuttle {name} is not an admissible Gray turn")
    require({s for _, s in SD3_STATES} == {v[2] for v in SD_TABLE.values() if v[0] in ("SD1", "SD2", "SD3")}, "SD1-SD3 states")
    require(len({q[2] for q in Q_TABLE}) == 13 and len({q[0] for q in Q_TABLE}) == 13, "Q table")
    rejected = False
    try:
        apply_directional_move("abh", "def", "ab->cb")
    except SystemExit:
        rejected = True
    require(rejected, "negative control failed: reversed pair ab->cb was accepted")


# ---------------------------------------------------------------------------
# Negative controls: (label, ledger, exact original row, mutated row, fragment of the diagnostic).
# Each mutation is applied in memory to the text read from disk; nothing is written.
# NC01-NC09 are the nine ledger mutations that the v1.2-rc2 verifier accepted.
# ---------------------------------------------------------------------------
NEGATIVE_CONTROLS = (
    ("NC01 BX2: drawing move a->b certified as reaching a yielding state", "02_EB_DEFENSE.md",
     "| BX2 | `aeh/cdg;B` | `eh->fi` | (all moves) | arrives at `afi/cdg;G` | Q7 `afi/cdg;G` (q=6) |",
     "| BX2 | `aeh/cdg;B` | `a->b` | (all moves) | arrives at `beh/cdg;G` | Q7 `beh/cdg;G` (q=6) |",
     "differs from the Table 8 move eh->fi"),
    ("NC02 EE: another closing move than the one of Table 7", "02_EB_DEFENSE.md",
     "| `acd` | `acd/bgh;B` | `d->e` | `ace/bgh;G` | gate `<ace>_1` |",
     "| `acd` | `acd/bgh;B` | `a->e` | `cde/bgh;G` | brace foundation cde |",
     "differs from the Table 7 move d->e"),
    ("NC03 SP: shuttle label with a false '/ brace foundation' tail", "03_S_STRONG_SOLUTION.md",
     "| `abe` | `abe/dfj;B` | closing | `b->c` | `ace/dfj;G`: shuttle A0 |",
     "| `abe` | `abe/dfj;B` | closing | `b->c` | `ace/dfj;G`: shuttle A0 / brace foundation |",
     "closing label 'shuttle A0 / brace foundation' differs"),
    ("NC04 lower bound: wrong Table 25 row number and frame", "04_DISTANCE_LOWER.md",
     "| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `de->ef` | `bgh/efi;B` `[5]` | `g->j` (#23, left-right) | `bhj/efi;G` | row -> V3 (top-bottom) `[4]` |",
     "| M2-L6 (`bgh/dei;G` at [6]) | `bgh/dei;G` `[6]` | `de->ef` | `bgh/efi;B` `[5]` | `g->j` (#1, half-turn) | `bhj/efi;G` | row -> V3 (top-bottom) `[4]` |",
     "differs from the Table 25 reference '`g->j` (#23, left-right)'"),
    ("NC05 lower bound: wrong successor node name", "04_DISTANCE_LOWER.md",
     "| V5 | `abj/efg;G` `[6]` | `efg->def` | `abj/def;B` `[5]` | `j->i` (#5, id) | `abi/def;G` | row -> V5-F1 `[4]` |",
     "| V5 | `abj/efg;G` `[6]` | `efg->def` | `abj/def;B` `[5]` | `j->i` (#5, id) | `abi/def;G` | row -> M2-L8 `[4]` |",
     "differs from 'row -> V5-F1 `[4]`'"),
    ("NC06 NX: identifier NX1 replaced by a second NX2", "05_DISTANCE_UPPER.md",
     "| NX1 | `deg/abh;G` | `b->f` | T1 `abh/deg;B` |",
     "| NX2 | `deg/abh;G` | `b->f` | T1 `abh/deg;B` |",
     "differ from NX1-NX4"),
    ("NC07 DS2: wrong witness cost (b=1)", "03_S_STRONG_SOLUTION.md",
     "| DS2 | `aeh/fgj;G` | `g->c` | `aeh/cfj;B` | W1 `fg->ef` (b=5) |",
     "| DS2 | `aeh/fgj;G` | `g->c` | `aeh/cfj;B` | W1 `fg->ef` (b=1) |",
     "printed cost b=1"),
    ("NC08 BX7: wrong winner", "02_EB_DEFENSE.md",
     "| BX7 | `beh/dij;B` | (all 6 moves) | - | itself yielding Q13 (q=2) | Gray wins |",
     "| BX7 | `beh/dij;B` | (all 6 moves) | - | itself yielding Q13 (q=2) | Black wins |",
     "outcome cell 'Black wins' differs from 'Gray wins'"),
    ("NC09 SP: N0 exception row given a move and a wrong q", "03_S_STRONG_SOLUTION.md",
     "| `abe` | `abe/fgj;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |",
     "| `abe` | `abe/fgj;B` | N0 (Q) | `ab->cb` | yielding state (q=2; Section 2 below) |",
     "status cell '`ab->cb`' differs from '(exception)'"),
    ("NC10 SP: N0 exception row with a wrong q only", "03_S_STRONG_SOLUTION.md",
     "| `abe` | `abe/fgj;B` | N0 (Q) | (exception) | yielding state (q=6; Section 2 below) |",
     "| `abe` | `abe/fgj;B` | N0 (Q) | (exception) | yielding state (q=2; Section 2 below) |",
     "differs from 'yielding state (q=6; Section 2 below)'"),
    ("NC11 SD2: the other W1 of equal cost instead of the one of Table 15", "05_DISTANCE_UPPER.md",
     "| SD2 | `adh/cej;B` | `a->b` | `bdh/cej;G` | W1 j->f (->cef) | 5 |",
     "| SD2 | `adh/cej;B` | `a->b` | `bdh/cej;G` | W1 c->f (->efj) | 5 |",
     "differs from Table 15"),
    ("NC12 SD6: reached state named a copy of the wrong small yielding state", "03_S_STRONG_SOLUTION.md",
     "| `afh/deg;B` | `a->b` (SD6) | `bfh/deg;G` | `g->c` -> `bfh/cde;B` | yielding `bfh/cde;B` (copy of SQ3), q=6 |",
     "| `afh/deg;B` | `a->b` (SD6) | `bfh/deg;G` | `g->c` -> `bfh/cde;B` | yielding `bfh/cde;B` (copy of SQ2), q=6 |",
     "outcome cell"),
    ("NC13 BR3: another legal move than the one of Table 5", "01_BRACE_AND_GATES.md",
     None, None, "differs from the Table 5 move"),
    ("NC14 gates: Black's answer changed to another legal move", "01_BRACE_AND_GATES.md",
     None, None, "differs from the prescribed move"),
    ("NC15 K_E: outcome with a wrong cost", "02_EB_DEFENSE.md",
     "| EL1 | `abh/gij;B` | `a->d` | `bdh/gij;G` | W0 ij=>h | Gray wins (b=1) |",
     "| EL1 | `abh/gij;B` | `a->d` | `bdh/gij;G` | W0 ij=>h | Gray wins (b=3) |",
     "differs from 'Gray wins (b=1)'"),
    ("NC16 Q table: a row moved under another identifier", "02_EB_DEFENSE.md",
     "| Q1 (after EL1) | `abe/fgj;B` | `a->d` | `bde/fgj;G` | W0 fj=>b (b=1) |",
     "| Q2 (after EL2) | `abe/fgj;B` | `a->d` | `bde/fgj;G` | W0 fj=>b (b=1) |",
     "differ from Q1-Q13"),
    ("NC17 prose: a printed total changed outside the table rows", "02_EB_DEFENSE.md",
     "Total K_E Black moves checked: **40** (counts by orbit: 10, 8, 7, 4, 6, 5).",
     "Total K_E Black moves checked: **41** (counts by orbit: 10, 8, 7, 4, 6, 5).",
     "differs from the pinned text"),
    ("NC18 gate name outside an inline code span (a renderer drops <abe> as an HTML tag)", "01_BRACE_AND_GATES.md",
     "| `c->g` | `aeh/fgj;B` | `ae->ei` | `ehi/fgj;G` | gate `<abe>_2` (top-bottom) |",
     "| `c->g` | `aeh/fgj;B` | `ae->ei` | `ehi/fgj;G` | gate <abe>_2 (top-bottom) |",
     "followed by a letter outside an inline code span"),
    ("NC19 DS4: two bare carriage returns inside a row (a renderer splits the table there)", "03_S_STRONG_SOLUTION.md",
     "| DS4 | `aeh/cfg;G` | `g->j` | `aeh/cfj;B` | W1 `fg->ef` (b=5) |",
     "| DS4 |\r\r `aeh/cfg;G` | `g->j` | `aeh/cfj;B` | W1 `fg->ef` (b=5) |",
     "a bare carriage return"),
    ("NC20 README: escaped backticks around a gate name (renderer drops <aeh> as HTML)", "README.md",
     None, "\nEscaped gate \\`<aeh>_3\\`.\n",
     "followed by a letter outside an inline code span"),
    ("NC21 README: unmatched length-two backtick delimiter run", "README.md",
     None, "\nUnmatched ``unclosed\n",
     "unmatched backtick delimiter run of length 2"),
    ("NC22 README: backticks in link titles concealing a bare gate", "README.md",
     None, '\n[one](one "`") <aeh>_3 [two](two "`")\n',
     "Markdown link syntax is disallowed outside inline code spans"),
    ("NC23 README: reference link definition inside a block quote", "README.md",
     None, "\n> [rule]: rules.md\n>\n> See [rule].\n",
     "Markdown block quotes are disallowed"),
    ("NC24 README: reference link definition inside a list item", "README.md",
     None, "\n- [rule]: rules.md\n\n- See [rule].\n",
     "Markdown reference link definitions are disallowed"),
    ("NC25 README: indented code block outside fenced blocks", "README.md",
     None, "\n    [rule]: rules.md\n",
     "leading spaces are disallowed outside fenced blocks"),
    ("NC26 README: list-indented fence ending at list boundary", "README.md",
     None, "\n- List\n\n  ~~~\n  x\n\n- [rule]: rules.md\n\nSee [rule] and <aeh>_3.\n~~~\n",
     "leading spaces are disallowed outside fenced blocks"),
    ("NC27 README: backtick in reference label and title", "README.md",
     None, '\n- [ru`le]: rules.md "`"\n\nSee [visit][ru`le] <aeh>_3 `.\n',
     "Markdown reference link definitions are disallowed"),
    ("NC28 README: pipe-table backticks paired across cell boundaries", "README.md",
     None, "\n| A | B | C |\n|---|---|---|\n| ` | <aeh>_3 | ` |\n",
     "unmatched backtick delimiter run of length 1"),
    ("NC29 README: mixed space and tab indented code block", "README.md",
     None, "\n \tordinary indented code\n",
     "tab characters are disallowed outside fenced blocks"),
    ("NC30 README: unpinned prose addition to README.md", "README.md:pinned",
     None, "\nExtra unpinned prose line.\n",
     "differs from the pinned text"),
    ("NC31 README: 1-space-indented closing fence hiding bare gate", "README.md",
     None, "\n~~~\nexample\n ~~~\nGate <aeh>_3.\n ~~~\nexample\n~~~\n",
     "closing code fence with leading spaces or trailing tabs is disallowed"),
    ("NC32 README: trailing-tab closing fence hiding bare gate", "README.md",
     None, "\n~~~\nexample\n~~~\t\nGate <aeh>_3.\n~~~\t\nexample\n~~~\n",
     "closing code fence with leading spaces or trailing tabs is disallowed"),
    ("NC33 README: ASCII form-feed control character in line", "README.md",
     None, "\n| A |\x0c B |\n",
     "ASCII control characters other than LF are disallowed"),
    ("NC34 README: nested list markers before backtick reference label", "README.md",
     None, '\n- - [ru`le]: rules.md "`"\n',
     "Markdown reference link definitions are disallowed"),
)


def derived_control(label, text):
    """Build the two controls whose mutated row is computed from the ledger text itself."""
    lines = text.split("\n")
    if label.startswith("NC13"):
        for line in lines:
            m = re.fullmatch(r"\| `([a-j]{3})` \| `(" + ST + r")` \| `(" + MV + r")` \| `" + ST + r"` \| W1 .*\|", line)
            if m and m.group(1) in SEVEN_SHAPES:
                bl, gr, _ = parse_state(m.group(2))
                # Any other legal single-marble move of Black, written as a different move cell.
                for src in bl:
                    for d in range(6):
                        t = STEP[C2I[src]][d]
                        if t is None or CELLS[t] in bl or CELLS[t] in gr:
                            continue
                        mv = f"{src}->{CELLS[t]}"
                        if mv != m.group(3):
                            return line, line.replace(f"`{m.group(3)}`", f"`{mv}`", 1)
    if label.startswith("NC14"):
        for line in lines:
            m = re.fullmatch(r"\| `<[a-j]{3}>_[1-3]` \| `" + ST + r"` \| `" + MV + r"` \| `(" + ST + r")` \| `(" + MV + r")` \| `" + ST + r"` \| .*\|", line)
            if m:
                bl, gr, _ = parse_state(m.group(1))
                for src in bl:
                    for d in range(6):
                        t = STEP[C2I[src]][d]
                        if t is None or CELLS[t] in bl or CELLS[t] in gr:
                            continue
                        mv = f"{src}->{CELLS[t]}"
                        if mv != m.group(2):
                            return line, line.replace(f"| `{m.group(2)}` |", f"| `{mv}` |", 1)
    raise SystemExit(f"FAIL: negative control {label}: no row to mutate")


def run_verifier(name, text, emit):
    """VERIFIERS[name]; text that the parsers cannot read at all is reported as a failure, not as a traceback."""
    try:
        VERIFIERS[name](text, emit)
    except SystemExit:
        raise
    except Exception as exc:
        raise SystemExit(f"FAIL: {name}: malformed ledger text ({type(exc).__name__}: {exc})")


def run_negative_controls(texts, readme_text, emit):
    # Positive controls: valid CommonMark multi-backtick inline code spans, link-like text
    # inside real inline code, and column-0 backtick/tilde fenced blocks must be accepted.
    check_markdown_text(
        readme_text
        + "\nValid ``<aeh>_3`` and `` `<abe>_2` `` and ```<abf>_1``` and `[rule]: rules.md` and `[a](b)`.\n"
        + "\n```\n> [rule]: rules.md\n- [rule]: rules.md\n[a](b)\n```\n"
        + "\n~~~~\n  indented inside tilde fence\n    ~~~~\n> [rule]: rules.md\n~~~~\n",
        "README.md",
    )
    for label, name, old, new, fragment in NEGATIVE_CONTROLS:
        if name in ("README.md", "README.md:pinned"):
            text = readme_text
            if old is None:
                mutated = text + new
            else:
                require(old != new and text.count(old) == 1,
                        f"negative control {label}: the original text must occur exactly once in README.md")
                mutated = text.replace(old, new)
        else:
            text = texts[name]
            if old is None:
                old, new = derived_control(label, text)
            require(old != new and text.count("\n" + old + "\n") == 1,
                    f"negative control {label}: the original row must occur exactly once in {name}")
            mutated = text.replace("\n" + old + "\n", "\n" + new + "\n")
        message = None
        try:
            if name == "README.md":
                check_markdown_text(mutated, "README.md")
            elif name == "README.md:pinned":
                check_readme_text(mutated)
            else:
                run_verifier(name, mutated, None)
        except SystemExit as exc:
            message = str(exc.code)
        require(message is not None, f"negative control {label}: the mutated file was ACCEPTED")
        require(message.startswith("FAIL: ") and fragment in message,
                f"negative control {label}: rejected for an unexpected reason: {message}")
    if emit:
        emit(f"negative controls OK ({len(NEGATIVE_CONTROLS)} in-memory mutations of the ledgers/README, each rejected with its expected diagnostic)")


def load_ledgers():
    md_files = sorted(p.name for p in HERE.glob("*.md"))
    expected_md = sorted(list(LEDGERS) + ["README.md"])
    require(md_files == expected_md,
            f"proofs_v2_en/ contains unexpected or missing Markdown files: {md_files} (expected {expected_md})")
    texts = {}
    for name in LEDGERS:
        raw = (HERE / name).read_bytes()
        try:
            texts[name] = raw.decode("ascii").replace("\r\n", "\n")
        except UnicodeDecodeError:
            raise SystemExit(f"FAIL: {name} is not pure ASCII")
        require("\r" not in texts[name], f"{name}: a bare carriage return (a Markdown renderer reads it as a line end)")
    return texts


def load_readme():
    path = HERE / "README.md"
    require(path.is_file(), "proofs_v2_en/README.md is missing")
    try:
        return path.read_bytes().decode("ascii").replace("\r\n", "\n")
    except UnicodeDecodeError:
        raise SystemExit("FAIL: README.md is not pure ASCII")


def check_readme_text(text):
    check_markdown_text(text, "README.md")
    digest = hashlib.sha256(text.encode("ascii")).hexdigest()
    require(digest == PROSE_SHA256["README.md"],
            f"README.md: text differs from the pinned text (SHA-256 {digest}; "
            f"run with --print-prose-digests after intentional edits)")
    return text


def check_readme():
    return check_readme_text(load_readme())


def main(argv):
    texts = load_ledgers()
    if argv == ["--print-prose-digests"]:
        for name in LEDGERS:
            print(name, split_ledger(texts[name], name)[1])
        rm = load_readme()
        check_markdown_text(rm, "README.md")
        print("README.md", hashlib.sha256(rm.encode("ascii")).hexdigest())
        return 0
    require(not argv, "usage: verify_ledgers.py [--print-prose-digests]")
    consistency()
    readme_text = check_readme()
    for name in LEDGERS:
        run_verifier(name, texts[name], print)
    run_negative_controls(texts, readme_text, print)
    print("ALL ENGLISH REPLY LEDGERS OK")
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.exit(main(sys.argv[1:]))
