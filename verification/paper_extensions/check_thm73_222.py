"""Brute-force validation of Theorem 7.3 (history reduction to static games G_F).

Part 0 (Synchronous-retrograde regression test):
  Verifies that solve_static_generic() computes exact minimum winning distances on a 6-state
  alternating game where an in-place fixed-point scan in index order would mis-assign W5
  instead of the true W3.

Part 1 (2x2x2 Abalone, 420 active states):
  Independently builds the 7-cell 2x2x2 first-ejection Abalone game (144 W / 252 D / 24 L;
  max distance 3; 0 immobile states), enumerates legal nonterminated histories eta with
  visit counts c_eta(x) < k (for k = 2, 3, 4, including unsaturated revisits 0 < c(x) < k-1
  and saturated sets F_eta that change game values), and compares the static game G_{F_eta}
  against direct history-tracking evaluation (exact bounded-depth history-tree minimax up to
  depth 5 for draws and exact distance d / d-1 for wins and losses, plus a local non-losing
  move check into F or static D_F).

Part 2 (Complete history-DAG retrograde brute force with cycles, stretching, and immobility):
  Builds an explicit 11-state loopy alternating game containing an immobile state, cycles,
  and a shortcut whose saturation stretches a forced win from 3 to 7 plies. Under all three
  immobility conventions (P, L, D) and thresholds k = 2, 3, constructs the ENTIRE reachable
  history-expanded game graph (six history DAGs totaling 2,244 reachable nodes:
  P: 155 + 851, L: 112 + 507, D: 112 + 507) and runs exact retrograde analysis directly on
  each history DAG without using Theorem 7.3. Verifies exact agreement of (value, decisive
  distance) with G_{F_eta} at every reachable node, plus an explicit static-game check showing
  that dropping original-terminal priority in G_{{8}} under L changes state 7 from W1 to D.

All checks use explicit require() (no assert), so -O and -OO run identically.
"""
from collections import Counter, deque
from itertools import combinations
import sys


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)


# ============================================================================
# Part 1: 420-state 2x2x2 Abalone
# ============================================================================

BOARD222 = ((0, 0), (1, 0), (-1, 1), (0, 1), (1, 1), (-1, 2), (0, 2))
DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
AT222 = {c: i for i, c in enumerate(BOARD222)}
STEP222 = [[AT222.get((q + dq, r + dr)) for dq, dr in DIRS] for q, r in BOARD222]


def legal_moves_222(own, other):
    out = {}
    for d in range(6):
        for tail in own:
            n, front = 1, tail
            while True:
                head = STEP222[front][d]
                if head is None:
                    break
                if head in own:
                    n, front = n + 1, head
                    if n > 2:
                        break
                    continue
                if head not in other:
                    out[(frozenset((own - {tail}) | {head}), frozenset(other))] = False
                    break
                line, beyond = 1, STEP222[head][d]
                while beyond is not None and beyond in other:
                    line, beyond = line + 1, STEP222[beyond][d]
                if line < n and (beyond is None or beyond not in own):
                    nother = (other - {head}) | (set() if beyond is None else {beyond})
                    out[(frozenset((own - {tail}) | {head}), frozenset(nother))] = beyond is None
                break
    for axis in range(3):
        for first in own:
            nxt = STEP222[first][axis]
            if nxt is None or nxt not in own:
                continue
            grp = (first, nxt)
            for d in range(6):
                if d % 3 == axis:
                    continue
                dst = [STEP222[c][d] for c in grp]
                if all(x is not None and x not in own and x not in other for x in dst):
                    out[(frozenset((own - set(grp)) | set(dst)), frozenset(other))] = False
    return out


def build_222():
    states = []
    for b in combinations(range(7), 2):
        rest = [c for c in range(7) if c not in b]
        for g in combinations(rest, 2):
            for t in (0, 1):
                states.append((frozenset(b), frozenset(g), t))
    idx = {s: i for i, s in enumerate(states)}
    succ = []
    ejection_wins = set()
    for i, (b, g, t) in enumerate(states):
        own, other = (b, g) if t == 0 else (g, b)
        ms = legal_moves_222(own, other)
        require(len(ms) > 0, f"unexpected immobile state in 2x2x2: {i}")
        row = []
        for (no, nw), ej in ms.items():
            if ej:
                ejection_wins.add(i)
            else:
                child = (no, nw, 1 - t) if t == 0 else (nw, no, 1 - t)
                row.append(idx[child])
        succ.append(tuple(sorted(set(row))))
    return states, succ, ejection_wins


def solve_static_generic(n, succ, ejection_wins, immobile, policy, F, orig_terminal_priority=True):
    """Exact synchronous distance-layer retrograde solution of G_F under policy in ('P', 'L', 'D')."""
    val = ["D"] * n
    dist = [None] * n
    # Layer d = 0: original immobile terminals under L (or D, which remain D/None)
    for i in immobile:
        if policy == "L":
            val[i], dist[i] = "L", 0
        elif policy == "D":
            val[i], dist[i] = "D", None

    def is_orig_terminal(u):
        return (u in immobile) and (policy in ("L", "D"))

    def edges(i):
        if is_orig_terminal(i):
            return ()
        return succ[i]

    def edge_is_blocked(u):
        if orig_terminal_priority and is_orig_terminal(u):
            return False
        return u in F

    # Synchronous distance layers d = 1, 2, ... (never mutating val/dist mid-layer)
    d = 1
    while True:
        to_W = []
        to_L = []
        for i in range(n):
            if val[i] != "D" or is_orig_terminal(i):
                continue
            if d == 1 and i in ejection_wins:
                to_W.append(i)
                continue
            es = edges(i)
            if not es:
                continue
            if any(not edge_is_blocked(u) and val[u] == "L" and dist[u] == d - 1 for u in es):
                to_W.append(i)
            elif all(not edge_is_blocked(u) and val[u] == "W" for u in es):
                to_L.append(i)
        if not to_W and not to_L:
            break
        for i in to_W:
            val[i], dist[i] = "W", d
        for i in to_L:
            val[i], dist[i] = "L", d
        d += 1
    return val, dist


def regression_6state_counterexample():
    """Verify exact distance-layer ordering on the 6-state alternating game:
      0->5, 1->0, 2->1, 3->{2,4}, 4->5, ejection_wins={5}.
    An in-place scan in index order 0..5 assigns 3 -> W5 via 2 before discovering 4 -> L2;
    exact retrograde must assign 3 -> W3 via 4 -> 5.
    """
    succ = [(5,), (0,), (1,), (2, 4), (5,), ()]
    val, dist = solve_static_generic(6, succ, {5}, set(), "P", set())
    require(val == ["L", "W", "L", "W", "L", "W"], f"6-state regression val={val}")
    require(dist == [2, 3, 4, 3, 2, 1], f"6-state regression dist={dist} (expected dist[3]==3)")
    print("Part 0 (Synchronous-retrograde 6-state regression) OK: exact distances [2, 3, 4, 3, 2, 1]")


def check_rep_win_within(succ, ejection_wins, u, counts, k, budget):
    """True iff mover at u has a winning strategy within `budget` plies in the EXACT
    history-tracking repetition game with threshold k and current visit counts `counts`."""
    if budget <= 0:
        return False
    if u in ejection_wins:
        return True
    if budget == 1:
        return False
    # Mover picks a move v not triggering a repetition draw (counts[v] + 1 < k)
    for v in succ[u]:
        cv = counts.get(v, 0) + 1
        if cv >= k:
            continue
        counts[v] = cv
        # Opponent must lose within budget - 1 plies against every reply
        if check_rep_lose_within(succ, ejection_wins, v, counts, k, budget - 1):
            counts[v] = cv - 1
            if counts[v] == 0:
                del counts[v]
            return True
        counts[v] = cv - 1
        if counts[v] == 0:
            del counts[v]
    return False


def check_rep_lose_within(succ, ejection_wins, u, counts, k, budget):
    """True iff mover at u loses within `budget` plies in the EXACT history-tracking repetition game."""
    if budget <= 0 or u in ejection_wins:
        return False
    # Every legal move of mover must avoid repetition draw AND lead to opponent win within budget - 1
    for v in succ[u]:
        cv = counts.get(v, 0) + 1
        if cv >= k:
            return False  # mover forces a repetition draw!
        counts[v] = cv
        ok = check_rep_win_within(succ, ejection_wins, v, counts, k, budget - 1)
        counts[v] = cv - 1
        if counts[v] == 0:
            del counts[v]
        if not ok:
            return False
    return True


def verify_222_history(succ, ejection_wins, start, counts_init, k, static_val, static_dist):
    """Directly verify Theorem 7.3 at (start, counts_init, k) in 2x2x2 without using G_F in the search."""
    v = static_val[start]
    d = static_dist[start]
    # Note: in 2x2x2, every original loss has only W1 successors, so no forced win can exceed 3 plies
    # (and we check up to budget 5 for draws as an extra direct history-tree sanity check, plus
    # explicit nonloss invariant check for draws!).
    if v == "W":
        require(
            check_rep_win_within(succ, ejection_wins, start, dict(counts_init), k, d),
            f"2x2x2 W failed at start={start}, k={k}, d={d}",
        )
        require(
            not check_rep_win_within(succ, ejection_wins, start, dict(counts_init), k, d - 1),
            f"2x2x2 W shorter win existed at start={start}, k={k}, d={d}",
        )
    elif v == "L":
        require(
            check_rep_lose_within(succ, ejection_wins, start, dict(counts_init), k, d),
            f"2x2x2 L failed at start={start}, k={k}, d={d}",
        )
        require(
            not check_rep_lose_within(succ, ejection_wins, start, dict(counts_init), k, d - 1),
            f"2x2x2 L shorter loss existed at start={start}, k={k}, d={d}",
        )
    else:
        # Directly check neither player wins within 5 plies in the exact history tree (exceeding
        # 2x2x2's 3-ply maximum decisive distance) and verify a local non-losing move into F or static D_F
        require(
            not check_rep_win_within(succ, ejection_wins, start, dict(counts_init), k, 5),
            f"2x2x2 D had mover win at start={start}, k={k}",
        )
        require(
            not check_rep_lose_within(succ, ejection_wins, start, dict(counts_init), k, 5),
            f"2x2x2 D had opponent win at start={start}, k={k}",
        )
        # Verify no immediate ejection and a local safe move into F (draw) or static D_F
        F = {x for x, c in counts_init.items() if c == k - 1}
        require(start not in ejection_wins, f"2x2x2 D has ejection at {start}")
        safe_moves = [u for u in succ[start] if u in F or static_val[u] == "D"]
        require(len(safe_moves) > 0, f"2x2x2 D has no non-losing move at {start}")


def run_part1_222():
    states, succ, ejection_wins = build_222()
    require(len(states) == 420, f"2x2x2 state count {len(states)}")
    v0, d0 = solve_static_generic(420, succ, ejection_wins, set(), "P", set())
    cnt = Counter(v0)
    require((cnt["W"], cnt["D"], cnt["L"]) == (144, 252, 24), f"2x2x2 WDL {cnt}")
    require(Counter(d for d in d0 if d is not None) == {1: 48, 2: 24, 3: 96}, "2x2x2 dist hist")

    checked = 0
    # 1. All 420 fresh histories for k = 2, 3, 4
    for k in (2, 3, 4):
        for s in range(420):
            counts = {s: 1}
            F = {s} if k == 2 else set()
            vF, dF = (v0, d0) if not F else solve_static_generic(420, succ, ejection_wins, set(), "P", F)
            verify_222_history(succ, ejection_wins, s, counts, k, vF, dF)
            checked += 1

    # 2. All 48 value-changing single-saturated sets F = {A}: construct actual legal histories
    #    for k = 2 (simple paths starting at A) and k = 3 (legal cycle visiting A twice plus
    #    unsaturated intermediate states with count 1 < k-1), and verify at every reachable endpoint.
    changing_A = []
    for A in range(420):
        vA, dA = solve_static_generic(420, succ, ejection_wins, set(), "P", {A})
        if vA != v0 or dA != d0:
            changing_A.append((A, vA, dA))
    require(len(changing_A) == 48, f"2x2x2 changing singletons {len(changing_A)}")

    # Find a legal cycle back to A (not through ejection) for each changing A
    def find_cycle(A):
        q = deque([(u, [A, u]) for u in succ[A]])
        seen = {u for u in succ[A]}
        while q:
            cur, path = q.popleft()
            if cur == A:
                return path  # [A, ..., A]
            if len(path) >= 7:
                continue
            for nxt in succ[cur]:
                if nxt == A:
                    return path + [A]
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, path + [nxt]))
        return None

    changed_verified = 0
    for A, vA, dA in changing_A:
        cyc = find_cycle(A)
        require(cyc is not None, f"no cycle through {A} in 2x2x2")
        # Build k=3 legal histories: traverse cyc once (A visited twice -> saturated; interior
        # states visited once -> unsaturated!) then take 1 or 2 further non-repeating legal steps.
        base_counts = Counter(cyc)
        require(base_counts[A] == 2 and all(c == 1 for x, c in base_counts.items() if x != A), "cycle counts")
        # Step 1 & 2 from A into states whose value actually changed under {A} (and unaffected neighbors)
        for u in succ[A]:
            if base_counts[u] >= 2:
                continue
            c1 = dict(base_counts)
            c1[u] = c1.get(u, 0) + 1
            F1 = {x for x, c in c1.items() if c == 2}
            v1, d1 = solve_static_generic(420, succ, ejection_wins, set(), "P", F1)
            verify_222_history(succ, ejection_wins, u, c1, 3, v1, d1)
            checked += 1
            if v1[u] != v0[u] or d1[u] != d0[u]:
                changed_verified += 1
            for w in succ[u]:
                if c1.get(w, 0) >= 2:
                    continue
                c2 = dict(c1)
                c2[w] = c2.get(w, 0) + 1
                F2 = {x for x, c in c2.items() if c == 2}
                v2, d2 = solve_static_generic(420, succ, ejection_wins, set(), "P", F2)
                verify_222_history(succ, ejection_wins, w, c2, 3, v2, d2)
                checked += 1
                if v2[w] != v0[w] or d2[w] != d0[w]:
                    changed_verified += 1
    require(changed_verified > 0, "no value-changing history verified in 2x2x2")

    # 3. Exhaustive all 2-ply legal histories from 48 representative states (incl. all 24 L)
    #    under k = 2 (multi-state saturated sets |F| = 3) and k = 3 (all unsaturated, F = empty)
    reps = [i for i in range(420) if v0[i] == "L"] + [i for i in range(420) if v0[i] == "W"][:12] + [
        i for i in range(420) if v0[i] == "D"
    ][:12]
    for s0 in reps:
        for s1 in succ[s0]:
            for s2 in succ[s1]:
                if s2 == s0:
                    continue
                # k = 2: saturated set {s0, s1, s2}
                c_k2 = {s0: 1, s1: 1, s2: 1}
                vF, dF = solve_static_generic(420, succ, ejection_wins, set(), "P", {s0, s1, s2})
                verify_222_history(succ, ejection_wins, s2, c_k2, 2, vF, dF)
                # k = 3: all visited once (F = empty), testing unsaturated revisits don't change outcome
                verify_222_history(succ, ejection_wins, s2, c_k2, 3, v0, d0)
                checked += 2

    print(
        f"Part 1 (2x2x2 Abalone, 420 states) OK: {checked} legal histories verified "
        f"(k=2,3,4; {changed_verified} with history-altered values), 0 mismatches"
    )


# ============================================================================
# Part 2: Complete History-DAG Retrograde Brute Force (P, L, D + stretching)
# ============================================================================

def build_synthetic_game():
    """11-state alternating bipartite game (even=Black, odd=Gray) with:
      - Short winning line from 0: 0(B) -> 5(G) -> 6(B, ejection W1)  [fresh distance 3]
      - Long winning line from 0:  0(B) -> 1(G) -> 2(B) -> 3(G) -> 4(B) -> 9(G) -> 10(B, W1)  [distance 7]
      - Cycle 5 -> 6 -> 7 -> 0 lets legal histories saturate 5 (e.g. 5->6->7->0 at k=2),
        closing the shortcut 0 -> 5 while keeping 1,2,3,4,9,10 unsaturated -> stretches 0 from W3 to W7!
      - State 8 (B) is IMMOBILE: passes to 9 under P (W3), terminal loss L0 under L, terminal draw under D.
    """
    n = 11
    geom_succ = {
        0: (1, 5, 7),      # B: long path 1, shortcut 5, or cycle 7
        1: (2,),           # G: forced
        2: (3, 7),         # B: continue to 3 or cycle 7
        3: (4,),           # G: forced
        4: (9,),           # B: enter 9 (L2)
        5: (6,),           # G: forced into W1 (6) -> 5 is L2
        6: (7,),           # B: immediate ejection (W1) + non-ejecting move 7
        7: (0, 8),         # G: cycle to 0, or enter immobile 8!
        8: (),             # B: IMMOBILE! Passes to 9 under P, L0 under L, D under D
        9: (10,),          # G: forced into W1 (10) -> 9 is L2
        10: (7,),          # B: immediate ejection (W1) + non-ejecting move 7
    }
    ejection_wins = {6, 10}
    immobile = {8}
    pass_target = {8: (9,)}
    return n, geom_succ, ejection_wins, immobile, pass_target


def solve_full_history_dag(n, geom_succ, ejection_wins, immobile, pass_target, policy, k, orig_terminal_priority=True):
    """Build EVERY reachable legal nonterminated history node (state, counts_tuple) for the
    11-state game and run EXACT retrograde analysis on the full history DAG."""
    # Enumerate all reachable (s, counts_tuple) from any initial state with count 1
    # Note: a state with count_s in 1..k-1 and other counts in 0..k-1 is reachable from some
    # legal history; we BFS from all n single-state fresh starts to get the EXACT set of
    # legally reachable nonterminated histories!
    def edges(u):
        if u in immobile:
            return pass_target[u] if policy == "P" else ()
        return geom_succ[u]

    def is_orig_terminal(u):
        return (u in immobile) and (policy in ("L", "D"))

    reachable = set()
    q = deque()
    for s in range(n):
        if is_orig_terminal(s):
            # Can start at an immobile state? History must be nonterminated; still include if needed
            continue
        c = [0] * n
        c[s] = 1
        node = (s, tuple(c))
        reachable.add(node)
        q.append(node)

    # Expand all legal nonterminated transitions (note: ejection ends play, so no child needed;
    # move into immobile under L/D is terminal, so not expanded further)
    while q:
        u, c = q.popleft()
        for v in edges(u):
            if is_orig_terminal(v):
                continue
            if c[v] + 1 >= k:
                continue  # repetition draw terminal
            nc = list(c)
            nc[v] += 1
            nxt = (v, tuple(nc))
            if nxt not in reachable:
                reachable.add(nxt)
                q.append(nxt)

    # Exact retrograde on the finite DAG of reachable history nodes!
    # Every edge strictly increases sum(c), so the history graph is a FINITE DAG (topological order = descending sum(c))!
    by_sum = sorted(reachable, key=lambda x: sum(x[1]), reverse=True)
    hval = {}
    hdist = {}
    for node in by_sum:
        u, c = node
        # Ejection win has distance 1 (original terminal priority)
        if u in ejection_wins:
            hval[node] = "W"
            hdist[node] = 1
            continue
        es = edges(u)
        if not es:
            # Should not happen since orig terminals excluded above, kept for completeness
            hval[node] = "L" if policy == "L" else "D"
            hdist[node] = 0 if policy == "L" else None
            continue
        child_outcomes = []
        for v in es:
            rep_draw = (c[v] + 1 >= k)
            if is_orig_terminal(v):
                if orig_terminal_priority or not rep_draw:
                    if policy == "L":
                        child_outcomes.append(("L", 0))  # opponent at immobile L0 -> mover wins in 1!
                    else:
                        child_outcomes.append(("D", None))
                else:
                    child_outcomes.append(("D", None))
            elif rep_draw:
                child_outcomes.append(("D", None))
            else:
                nc = list(c)
                nc[v] += 1
                nxt = (v, tuple(nc))
                child_outcomes.append((hval[nxt], hdist[nxt]))
        l_children = [d for v_, d in child_outcomes if v_ == "L"]
        if l_children:
            hval[node] = "W"
            hdist[node] = 1 + min(l_children)
        elif all(v_ == "W" for v_, _ in child_outcomes):
            hval[node] = "L"
            hdist[node] = 1 + max(d for _, d in child_outcomes)
        else:
            hval[node] = "D"
            hdist[node] = None
    return reachable, hval, hdist


def run_part2_exhaustive_dag():
    n, geom_succ, ejection_wins, immobile, pass_target = build_synthetic_game()
    # Include pass edges in succ table for solve_static_generic
    succ_P = [pass_target[i] if i in immobile else geom_succ[i] for i in range(n)]
    succ_LD = [geom_succ[i] for i in range(n)]

    total_nodes = 0
    dag_counts = {}
    stretched_seen = False
    for policy in ("P", "L", "D"):
        succ = succ_P if policy == "P" else succ_LD
        static_cache = {}
        for k in (2, 3):
            nodes, hval, hdist = solve_full_history_dag(
                n, geom_succ, ejection_wins, immobile, pass_target, policy, k, orig_terminal_priority=True
            )
            require(len(nodes) > 0, f"empty history DAG for {policy} k={k}")
            dag_counts[(policy, k)] = len(nodes)
            for node in nodes:
                u, c = node
                F = frozenset(i for i in range(n) if c[i] == k - 1)
                if F not in static_cache:
                    static_cache[F] = solve_static_generic(n, succ, ejection_wins, immobile, policy, F)
                vF, dF = static_cache[F]
                require(
                    hval[node] == vF[u] and hdist[node] == dF[u],
                    f"Theorem 7.3 mismatch ({policy}, k={k}) at u={u}, c={c}: "
                    f"exact=({hval[node]},{hdist[node]}) vs G_F=({vF[u]},{dF[u]})",
                )
                if u == 0 and hval[node] == "W" and hdist[node] == 7:
                    stretched_seen = True
            total_nodes += len(nodes)
    require(stretched_seen, "expected distance stretching 3 -> 7 at state 0 was not exercised")
    require(
        dag_counts == {("P", 2): 155, ("P", 3): 851, ("L", 2): 112, ("L", 3): 507, ("D", 2): 112, ("D", 3): 507}
        and total_nodes == 2244,
        f"unexpected DAG counts {dag_counts} (total={total_nodes})",
    )

    # Static-game priority check: in G_{F} with F = {8} under L, state 7 has move 7 -> 8 (immobile
    # terminal loss L0 -> W1 for state 7). Comparing orig_terminal_priority=True vs False confirms
    # that dropping original-terminal priority turns 7 -> 8 into a draw, changing state 7 from W1 to D.
    v_with, d_with = solve_static_generic(n, succ_LD, ejection_wins, immobile, "L", {8}, orig_terminal_priority=True)
    v_without, d_without = solve_static_generic(n, succ_LD, ejection_wins, immobile, "L", {8}, orig_terminal_priority=False)
    require(v_with[7] == "W" and d_with[7] == 1, "expected W1 at state 7 under L with priority")
    require(v_without[7] == "D" and d_without[7] is None, "expected D at state 7 under L without priority")
    print(
        f"Part 2 (11-state game, 6 history DAGs, P/L/D, k=2,3) OK: {total_nodes} reachable history nodes "
        f"(P: 155+851, L: 112+507, D: 112+507) matched G_F with 0 discrepancies "
        f"(incl. 3->7 stretching and G_{{8}} priority check W1 vs D)"
    )


def main():
    regression_6state_counterexample()
    run_part1_222()
    run_part2_exhaustive_dag()
    print("THEOREM 7.3 BRUTE-FORCE VALIDATION OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
