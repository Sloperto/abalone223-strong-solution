"""String-state adapter for the independent fixed-ray engine.

This module deliberately has no solve implementation. It can be supplied to
the local proof checker using its --engine option.
"""
from __future__ import annotations
import independent_engine as rules


def parse(value):
    state = rules.parse(value)
    rules.require(state[0].bit_count() == state[1].bit_count() == 3,
                  "local proof requires an active 3+3 state")
    return rules.letters(state[0]), rules.letters(state[1]), state[2]


def text(state):
    return state[0] + "/" + state[1] + ";" + "BG"[state[2]]


def legal(state):
    return rules.legal_moves(state)


def all_states():
    return [(rules.letters(s[0]), rules.letters(s[1]), s[2])
            for s in rules.all_states()]


def normalized(state, code="I"):
    swap = "C" in code
    geom = code.replace("C", "") or "I"
    rules.require(geom in ("I", "L", "H", "R"), "invalid symmetry")
    encoded = rules.mask(state[0]), rules.mask(state[1]), state[2]
    transformed = rules.transform(encoded, "ILHR".index(geom), swap)
    return rules.letters(transformed[0]), rules.letters(transformed[1]), transformed[2]


def orbit(state, swap=True):
    return {normalized(state, g + ("C" if c else ""))
            for g in "ILHR" for c in ((0, 1) if swap else (0,))}


def solve(*args, **kwargs):
    raise RuntimeError("Global solving is not part of local certificate checking")
