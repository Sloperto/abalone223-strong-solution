"""Finite strategic time budgets from structural W/L; no boundary retrograde."""
from functools import lru_cache
from verification.structural_wl import geometry as wl
from verification.distance_bound.check import kappa

g,r=wl.g,wl.r
QSTAR='afg/cej;G'
XSTAR='deg/afh;B'
DEEP_B=('ade/bcj;B','beh/cij;B')
LONG_N=('abh/deg;B','ach/deg;B')


@lru_cache(None)
def base_cost(s):
    if wl.c0(s):return kappa(s)
    if r.safe_center(s):
        return 1+min(kappa(t) for t in r.successors(s)
                     if not g.terminal(t) and {4,5}<=set(t[s[2]]) and not g.immediate(t))
    return None


@lru_cache(None)
def q_cost(s):
    g.require(wl.q(s),'Not a concession state')
    costs=[base_cost(t) for t in r.successors(s)]
    g.require(all(x is not None for x in costs),'Unjustified concession')
    return 1+max(costs)


@lru_cache(None)
def q_entry_cost(s):
    costs=[q_cost(t) for t in r.successors(s) if not g.terminal(t) and wl.q(t)]
    return 1+min(costs) if costs else None


def build():
    states,kind,W,L=wl.build();bound={}
    HB=wl.expanded(DEEP_B);HL=wl.expanded(wl.HL_WORDS);HW=wl.expanded([wl.HW_WORD])
    for s in W|L:
        if kind[s]=='A':bound[s]=kappa(s)
        elif base_cost(s) is not None:bound[s]=base_cost(s)
        elif wl.q(s):bound[s]=q_cost(s)
    for s in W:
        if kind[s] in 'BS' and s not in bound:
            cost=q_entry_cost(s)
            if cost is not None:bound[s]=cost
            elif s in HB:bound[s]=12  # prior B boundary <=4, central conversion <=8
            else:g.require(s in HW,'Unclassified B/S win')
    for s in HL:
        costs=[]
        for t in r.successors(s):
            cost=base_cost(t)
            if cost is None:cost=q_entry_cost(t)
            g.require(cost is not None,'Deep loss has an unproved reply')
            costs.append(cost)
        bound[s]=1+max(costs)
    for s in HW:
        bound[s]=1+min(bound[t] for t in r.successors(s) if t in HL)
    for k in 'NE':
        for s in W:
            if kind[s]!=k or s in bound:continue
            candidates=[bound[t] for t in r.successors(s) if t in L and kind[t]!='E']
            g.require(candidates,'Missing winning entry')
            bound[s]=1+min(candidates)
        for s in L:
            if kind[s]!=k or s in bound:continue
            g.require(all(t in W and t in bound for t in r.successors(s)),'Missing universal upper bound')
            bound[s]=1+max(bound[t] for t in r.successors(s))
    g.require(set(bound)==W|L,'Finite budget coverage differs')
    return states,kind,W,L,bound
