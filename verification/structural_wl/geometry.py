"""Finite-depth W/L definition; no F70 list, draw list, retrograde or stored values."""
from functools import lru_cache
from verification.lemma_r_invariant import check as r

g=r.g
HL_WORDS=('aeh/cfj;B','ace/fgj;B','afh/deg;B')
HW_WORD='aei/cfj;B'
BX=(('ade/bcj;B','W'),('aeh/cdg;B','W'),('aeh/cdj;B','W'),
    ('aeh/cgj;B','W'),('beh/cij;B','W'),('ceh/aij;B','W'),('beh/dij;B','L'))


def expanded(words):
    return {t for word in words for t in g.orbit(g.parse(word))}


@lru_cache(None)
def c0(s):
    return g.immediate(s) or {4,5}<=set(s[s[2]])


@lru_cache(None)
def q(s):
    return (not c0(s) and all(not g.terminal(t) and (c0(t) or r.safe_center(t))
                             for t in r.successors(s)))


@lru_cache(None)
def preq(s):
    return any(not g.terminal(t) and q(t) for t in r.successors(s))


def build():
    states=[(s[0],s[1],turn) for s in r.all_black_states() for turn in (0,1)]
    kind={s:g.kind(s) for s in states}
    W=expanded([word for word,value in BX if value=='W'])
    L=expanded([word for word,value in BX if value=='L'])
    HL=expanded(HL_WORDS);HW=expanded([HW_WORD])
    for s in states:
        k=kind[s]
        if k=='A':(W if c0(s) else L).add(s)
        elif k=='B':
            if c0(s) or r.safe_center(s):W.add(s)
        elif k=='S':
            if c0(s) or r.safe_center(s) or preq(s) or s in HW:W.add(s)
            if q(s) or s in HL:L.add(s)
    for s in states:
        if kind[s]!='N':continue
        ts=r.successors(s)
        if g.immediate(s) or any(t in L for t in ts):W.add(s)
        elif all(t in W for t in ts):L.add(s)
    for s in states:
        if kind[s]=='E' and (g.immediate(s) or any(t in L for t in r.successors(s)
                                                  if not g.terminal(t) and kind[t]!='E')):W.add(s)
    for s in states:
        if kind[s]=='E' and s not in W and all(t in W for t in r.successors(s)):L.add(s)
    g.require(not W&L,'Structural W/L overlap')
    return states,kind,W,L
