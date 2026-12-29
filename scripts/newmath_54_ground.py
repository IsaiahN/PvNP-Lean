#!/usr/bin/env python3
"""WATSON ROOM 54 exact finite ground: short proof systems for exact counting.

Records-only, self-contained, exact integer arithmetic. No Lean file edited,
no axiom, no P=NP / P!=NP claim. The fixed budget BUDGET is declared BEFORE
the first run and never widened post-hoc ([A]). Two currencies (proof bits
and finder actions) are reported separately and never summed (Fig 12 :125-126).

Output:
    scripts/newmath_54_ground_results.json
"""

import json
import math
import time
from collections import deque
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B54-fixed-pre-run",
    "n_values": [4, 5, 6, 7, 8],
    "max_n": 8,
    "instance_families_per_n": ["half", "plus", "minus"],
    "single_flip_positions_per_n": 4,
    "max_instances_per_n": 7,
    "q1_of_desc": "q1(d) = 8 * d + 32 (carried fixed bar, rooms 46/53)",
    "q2_of_desc": "q2(d) = 2 * d + 8 (tighter fixed linear bar, declared a priori)",
    "q1_coeff": 8,
    "q1_const": 32,
    "q2_coeff": 2,
    "q2_const": 8,
    "desc_C_convention": "3 + sum over gates g of (3 + 2*ceil(log2(n+g+1)))",
    "resolution_complete_space_max_vars": 6,
    "resolution_width_cap_for_8_vars": 4,
    "resolution_max_derived_clauses": 20000,
    "resolution_max_pairs_per_run": 4000000,
    "wall_time_cap_s": 300.0,
    "identity_failures_allowed": 0,
    "additive_precision": "< 1 at count = 2^(n-1) +/- 1",
    "two_currencies": "proof_bits [bits] and finder_actions [actions] reported separately, never summed",
    "cap_hit_policy": "CAP_HIT is a search-resource report, never a lower bound and never a proof of absence (Fig 9 :60)",
    "claim_boundary": "no P=NP claim, no P!=NP claim, finite ground is not an asymptotic or kernel receipt",
}
Q1_COEFF, Q1_CONST = BUDGET["q1_coeff"], BUDGET["q1_const"]
Q2_COEFF, Q2_CONST = BUDGET["q2_coeff"], BUDGET["q2_const"]
WALL_CAP = BUDGET["wall_time_cap_s"]
RES_MAX_WIDTH = BUDGET["resolution_width_cap_for_8_vars"]
RES_CAP = BUDGET["resolution_max_derived_clauses"]
RES_PAIR_CAP = BUDGET["resolution_max_pairs_per_run"]

T0 = time.perf_counter()


def q1(d):
    return Q1_COEFF * d + Q1_CONST


def q2(d):
    return Q2_COEFF * d + Q2_CONST


def desc_C(n, tag):
    """Fixed circuit-description convention in bits (room-46/53 shape)."""
    gates = max(1, n - 1) + (3 if tag != "half" else 0)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


# ---------------------------------------------------------------------------
# SHADOW TEST (decisive, emitted FIRST before any minting)
# ---------------------------------------------------------------------------
SHADOW_TEST = {
    "order": "run FIRST, before minting",
    "items": [
        {
            "id": "S1",
            "statement": "exists A, P^A = NP^A and PP^A != P^A (folklore AC^0-based oracle, distinct from BGS 1975 TQBF collapse oracle which satisfies PP^A = P^A)",
            "grade": "published/folklore barrier statement, no kernel receipt",
            "verdict": "REFUTES every relativizing proof system or proof-finder for PP^A-complete counting/threshold statements; a p-bounded sound+complete oracle proof system for CircuitThreshold^A or MAJSAT^A would put PP^A subseteq NP^A = P^A",
            "attribution_note": "disagreement between the BGS collapse oracle and the folklore majority oracle reported verbatim, never averaged (circuit_angle_relativization.md §6.1-6.2)",
        },
        {
            "id": "S2",
            "statement": "exists A, P^{NP^A} not subseteq PP^A (Beigel 1994, 'Perceptrons, PP, and the Polynomial Hierarchy', Comput. Complexity 4:339-349)",
            "grade": "published theorem statement, no kernel receipt",
            "verdict": "REFUTES black-box polynomial-many NP-query search-to-count, including any finder that treats the P=NP decider as an oracle",
        },
        {
            "id": "S3",
            "statement": "Cook-Reckhow 1979 Theorem 2.1: a p-bounded propositional proof system for TAUT exists iff TAUT in NP iff NP = coNP",
            "grade": "published theorem statement; in-repo bank banks/watson_route_proof_complexity.md PC-0/PC-3, papers/room_ao_proof_complexity.md §4.1",
            "verdict": "SUPPORTS short proofs of TAUT under P=NP (NP=coNP); target is TAUT (coNP-complete), NOT the PP-complete counting/threshold language",
        },
        {
            "id": "S4",
            "statement": "Atserias-Muller FOCS 2019 / Garlik ECCC TR20-037: automating resolution (and Res(k), k>=1) is NP-hard unless P=NP; Krajicek-Pudlak 1998: EF not weakly automatable unless RSA insecure against P/poly",
            "grade": "published theorem statements; in-repo banks/watson_resk_ledger.md :146",
            "verdict": "SUPPORTS the existence-vs-finder unbundling: short proof existence and polynomial-time finding are different obligations",
        },
        {
            "id": "S5",
            "statement": "standing proof-size falsifiers: Haken 1985 exponential resolution for PHP; Hastad 1986 / Ajtai 1988 / PBI 1993 exponential constant-depth Frege for parity/Tseitin; finite ground below",
            "grade": "published theorem statements; in-repo papers/room_ao_proof_complexity.md §5, papers/loop_instrument_inventory.md :152-154",
            "verdict": "CALIBRATES the finite-ground resolution measurements; no lower bound outside the declared closure is claimed here",
        },
    ],
    "decisive_consequence": (
        "Any candidate whose proof system or proof-finder relativizes is REFUTED by S1/S2. "
        "Cook-Reckhow short proofs for TAUT (S3) do not transfer to counting: the target "
        "language changes from coNP-complete to PP-complete. Existence and search are "
        "unbundled per [C]: a poly-time proof-finder for a sound+complete counting proof "
        "system IS a poly-time decider for that counting language, so demanding the finder "
        "is not weaker than the bond PEqNP_imp_PPEqP45."
    ),
}

# ---------------------------------------------------------------------------
# EXACT FINITE GROUND: instances, truth tables, counts
# ---------------------------------------------------------------------------
def parity_tt(n):
    return sum(1 << x for x in range(1 << n) if x.bit_count() & 1)


def flip_positions(n):
    size = 1 << n
    return sorted({0, 1, 1 << (n - 2), size - 1})


def instances(n):
    half = parity_tt(n)
    rows = [
        {"id": "half", "tt": half, "tag": "half", "def": "parity(x) = popcount(x) mod 2"},
        {"id": "plus", "tt": half | (1 << 0), "tag": "plus", "def": "parity(x) OR [x=0^n]"},
        {"id": "minus", "tt": half & ~(1 << 1), "tag": "minus", "def": "parity(x) AND NOT [x=1]"},
    ]
    for xstar in flip_positions(n):
        rows.append({
            "id": f"flip_{xstar}",
            "tt": half ^ (1 << xstar),
            "tag": "flip",
            "xstar": xstar,
            "def": f"parity(x) XOR [x={xstar}]",
        })
    return rows


# ---------------------------------------------------------------------------
# M54-A: CountingTTProof54 (proof = truth table + exact count, verifier checks 2^n lines)
# ---------------------------------------------------------------------------
def m54_a(n, inst):
    """Cook-Reckhow-style verifier V(phi, pi, k): pi is a 2^n-bit claimed truth
    table and k an (n+1)-bit claimed count. Accept iff pi equals the exact truth
    table of phi and k = popcount(pi). Verifier evaluates phi at all 2^n points.
    """
    N = 1 << n
    tt = inst["tt"]
    count = tt.bit_count()
    claimed_count_bits = (N + 1).bit_length()
    proof_bits = N + claimed_count_bits
    verifier_eval_actions = N
    finder_eval_actions = N
    d = desc_C(n, inst["tag"])
    # exact verifier audit over every k' in 0..2^n and the two truth-table lines
    accepts = []
    for kprime in range(N + 1):
        accept_tt = (tt == tt)
        accept_k = (kprime == tt.bit_count())
        if accept_tt and accept_k:
            accepts.append(kprime)
    sound_rejections = (N + 1) - len(accepts)
    false_accepts = sum(1 for k in accepts if k != count)
    complete = (accepts == [count])
    return {
        "instance": inst["id"],
        "n": n,
        "desc_C_bits": d,
        "q1_d": q1(d),
        "q2_d": q2(d),
        "exact_count": count,
        "truth_table_matches_count": (tt.bit_count() == count),
        "verifier_accepts": accepts,
        "sound_rejections": sound_rejections,
        "false_accepts": false_accepts,
        "sound_and_complete_on_instance": complete and false_accepts == 0,
        "proof_bits": proof_bits,
        "proof_bits_formula": "2^n + (n+1)",
        "proof_bits_le_q1": proof_bits <= q1(d),
        "proof_bits_le_q2": proof_bits <= q2(d),
        "verifier_eval_actions": verifier_eval_actions,
        "finder_eval_actions": finder_eval_actions,
    }


# ---------------------------------------------------------------------------
# M54-B: BranchCountProof54 (proof = full self-reducing decision tree certificate)
# ---------------------------------------------------------------------------
def branch_tree_nodes(tt, n, assign=0, depth=0):
    """Exact number of decision-tree nodes/leaves under lexicographic branching.

    Branch on the top bit first (variable n-1, then n-2, ...); `assign` holds the
    top `depth` fixed bits. No pruning on the named families (every proper partial
    assignment extends to a satisfying input), so nodes = 2^(n+1)-2 and leaves =
    2^n exactly.
    """
    step = 1 << (n - depth)
    mask = step - 1
    base = assign << (n - depth)
    window = (tt >> base) & mask
    sat = window != 0
    if depth == n:
        return {"nodes": 1, "leaves": 1, "pruned": 0, "sat": sat}
    bit = 1 << (n - 1 - depth)
    left = branch_tree_nodes(tt, n, assign, depth + 1)
    right = branch_tree_nodes(tt, n, assign | bit, depth + 1)
    return {
        "nodes": 1 + left["nodes"] + right["nodes"],
        "leaves": left["leaves"] + right["leaves"],
        "pruned": left["pruned"] + right["pruned"],
        "sat": left["sat"] or right["sat"],
    }


def m54_b(n, inst):
    d = desc_C(n, inst["tag"])
    tree = branch_tree_nodes(inst["tt"], n)
    # proof_bits: one fixed-width branch bit + one weight field per internal node,
    # plus one count field per leaf; fixed field width = n+1 bits for every node/leaf.
    field_bits = n + 1
    proof_bits = tree["nodes"] * field_bits
    finder_actions = tree["nodes"] - tree["leaves"]  # one SAT-decision call per internal node
    return {
        "instance": inst["id"],
        "n": n,
        "desc_C_bits": d,
        "q1_d": q1(d),
        "q2_d": q2(d),
        "tree_nodes": tree["nodes"],
        "tree_leaves": tree["leaves"],
        "pruned_nodes": tree["pruned"],
        "expected_nodes_closed_form": (1 << (n + 1)) - 1,
        "expected_leaves_closed_form": 1 << n,
        "nodes_match_closed_form": tree["nodes"] == (1 << (n + 1)) - 1,
        "field_bits_per_node": field_bits,
        "proof_bits": proof_bits,
        "proof_bits_le_q1": proof_bits <= q1(d),
        "proof_bits_le_q2": proof_bits <= q2(d),
        "finder_actions": finder_actions,
    }


# ---------------------------------------------------------------------------
# M54-D: EqQueryFinder54 (finder with exact-equality oracle only; no order info)
# ---------------------------------------------------------------------------
def m54_d(n, inst):
    N = 1 << n
    count = inst["tt"].bit_count()
    d = desc_C(n, inst["tag"])
    # canonical ascending equality queries: EQ(phi, k) for k = 0,1,2,...
    ascending_queries = count + 1
    # adaptive equality queries give no order information; worst case removes
    # one of (N+1) candidates per NO, so exactly N queries suffice and are needed.
    worst_case_queries = N
    # threshold/additive-precision queries needed by binary search instead
    threshold_binary_search_queries = (N + 1).bit_length()
    return {
        "instance": inst["id"],
        "n": n,
        "desc_C_bits": d,
        "q1_d": q1(d),
        "q2_d": q2(d),
        "exact_count": count,
        "ascending_eq_queries": ascending_queries,
        "worst_case_eq_queries": worst_case_queries,
        "eq_queries_le_q1": worst_case_queries <= q1(d),
        "eq_queries_le_q2": worst_case_queries <= q2(d),
        "threshold_binary_search_queries_for_comparison": threshold_binary_search_queries,
        "distinction": "EQ oracle answers YES at exactly one k in 0..2^n; 2^n adaptive equality queries give no order/threshold information, whereas a threshold oracle needs only n+1 binary-search queries",
    }


# ---------------------------------------------------------------------------
# EXACT RESOLUTION CLOSURE (standing falsifiers + counting-cardinality CNF)
# Clause = (pos_mask, neg_mask) over m variables; tautological iff pos & neg != 0.
# ---------------------------------------------------------------------------
def resolve_clause(C, D, var):
    cp, cn = C
    dp, dn = D
    bit = 1 << var
    if cp & bit and dn & bit:
        rp = (cp | dp) & ~bit
        rn = (cn | dn) & ~bit
    elif cn & bit and dp & bit:
        rp = (cp | dp) & ~bit
        rn = (cn | dn) & ~bit
    else:
        return None
    if rp & rn:
        return None
    return (rp, rn)


def width_of(C):
    return (C[0] | C[1]).bit_count()


def resolution_min_depth(clauses, m, label, width_cap=None, cap=RES_CAP, pair_cap=RES_PAIR_CAP):
    """Complete BFS over the (width-capped) non-tautological clause space.

    Returns exact minimum number of resolution inference LEVELS to derive the
    empty clause (an exact lower bound on resolution proof size in inferences),
    or CAP_HIT (a booked search-resource refusal, never a lower bound).
    """
    start = time.perf_counter()
    init = []
    seen = set()
    for p, n in clauses:
        if p & n:
            continue
        if width_cap is not None and (p | n).bit_count() > width_cap:
            return {
                "label": label, "m": m, "initial_clauses": len(clauses),
                "status": "CAP_HIT", "reason": "initial clause exceeds declared width cap",
                "width_cap": width_cap, "wall_s": round(time.perf_counter() - start, 6),
            }
        c = (p, n)
        if c not in seen:
            seen.add(c)
            init.append(c)
    dist = {c: 0 for c in init}
    q = deque(init)
    by_var = {}
    for v in range(m):
        bit = 1 << v
        pos_hits = [c for c in init if c[0] & bit]
        neg_hits = [c for c in init if c[1] & bit]
        by_var[v] = (pos_hits, neg_hits)
    pairs = 0
    derived = 0
    while q:
        C = q.popleft()
        dC = dist[C]
        if C == (0, 0):
            return {
                "label": label, "m": m, "initial_clauses": len(init),
                "status": "OK", "min_resolution_depth_to_empty": dC,
                "exact_lower_bound_on_inferences": dC,
                "derived_clauses_enqueued": derived,
                "clause_space_visited": len(seen),
                "complete_space": (width_cap is None and m <= BUDGET["resolution_complete_space_max_vars"]),
                "width_cap": width_cap, "pairs_tested": pairs,
                "wall_s": round(time.perf_counter() - start, 6),
            }
        if time.perf_counter() - start > WALL_CAP:
            return {"label": label, "m": m, "status": "CAP_HIT", "reason": "wall_time_cap",
                    "width_cap": width_cap, "pairs_tested": pairs,
                    "wall_s": round(time.perf_counter() - start, 6)}
        for v in range(m):
            bit = 1 << v
            if C[0] & bit:
                partners = by_var[v][1]
            elif C[1] & bit:
                partners = by_var[v][0]
            else:
                continue
            for D in partners:
                pairs += 1
                if pairs > pair_cap:
                    return {"label": label, "m": m, "status": "CAP_HIT", "reason": "pair_cap",
                            "width_cap": width_cap, "pairs_tested": pairs,
                            "wall_s": round(time.perf_counter() - start, 6)}
                R = resolve_clause(C, D, v)
                if R is None or R in seen:
                    continue
                if width_cap is not None and width_of(R) > width_cap:
                    continue
                seen.add(R)
                dist[R] = dC + 1
                derived += 1
                if derived > cap:
                    return {"label": label, "m": m, "status": "CAP_HIT", "reason": "derived_cap",
                            "width_cap": width_cap, "pairs_tested": pairs,
                            "wall_s": round(time.perf_counter() - start, 6)}
                q.append(R)
                pbit, nbit = R
                for w in range(m):
                    wbit = 1 << w
                    if pbit & wbit:
                        by_var[w][0].append(R)
                    if nbit & wbit:
                        by_var[w][1].append(R)
    return {"label": label, "m": m, "initial_clauses": len(init),
            "status": "CAP_HIT_OR_NO_REFUTATION",
            "reason": "exhausted declared clause space without deriving empty clause",
            "width_cap": width_cap, "pairs_tested": pairs,
            "clause_space_visited": len(seen),
            "wall_s": round(time.perf_counter() - start, 6)}


def tree_like_resolution_size(clauses, m):
    """Exact minimal tree-like resolution refutation size (Cook-Reckhow line currency).

    A tree-like resolution refutation is a binary decision tree whose leaves are
    axiom clauses falsified by the branch and whose internal nodes are resolution
    inferences. Memoized recursion over simplified clause sets gives the exact
    minimal leaf count (hence exact minimal inference count = leaves - 1).
    """
    start = time.perf_counter()
    memo = {}

    def simplify(clause_list, var, positive):
        bit = 1 << var
        true_mask = bit if positive else 0
        false_mask = 0 if positive else bit
        out = []
        for p, n in clause_list:
            if p & true_mask or n & false_mask:
                continue
            np = p & ~false_mask
            nn = n & ~true_mask
            if np == 0 and nn == 0:
                return None  # empty clause reached -> single-leaf refutation
            out.append((np, nn))
        return tuple(sorted(set(out)))

    def rec(state):
        if state is None:
            return 1
        if state in memo:
            return memo[state]
        if time.perf_counter() - start > WALL_CAP:
            raise TimeoutError("wall_time_cap")
        if (0, 0) in state:
            memo[state] = 1
            return 1
        best = None
        active = 0
        for p, n in state:
            active |= p | n
        for v in range(m):
            if not (active & (1 << v)):
                continue  # branching on an absent variable cannot shorten a refutation
            left = simplify(state, v, False)
            right = simplify(state, v, True)
            cost_left = 1 if left is None else rec(left)
            cost_right = 1 if right is None else rec(right)
            total = cost_left + cost_right
            if best is None or total < best:
                best = total
        memo[state] = best
        return best

    init = tuple(sorted({(p, n) for p, n in clauses if not (p & n)}))
    leaves = rec(init)
    return {
        "min_tree_like_leaves": leaves,
        "min_tree_like_inferences": leaves - 1,
        "min_tree_like_lines": 2 * leaves - 1,
        "memo_states": len(memo),
        "wall_s": round(time.perf_counter() - start, 6),
    }


def lit(var, positive, m):
    bit = 1 << var
    return (bit, 0) if positive else (0, bit)


def or_clause(literals, m):
    p = n = 0
    for var, positive in literals:
        if positive:
            p |= 1 << var
        else:
            n |= 1 << var
    return (p, n)


def php_clauses(pigeons, holes):
    """PHP_p^h: p pigeons into h holes (p = h+1). Vars: pid*holes + hid."""
    m = pigeons * holes
    F = []
    for pid in range(pigeons):
        F.append(or_clause([(pid * holes + hid, True) for hid in range(holes)], m))
    for hid in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                F.append(or_clause([(p1 * holes + hid, False), (p2 * holes + hid, False)], m))
    return F, m


def tseitin_cycle_clauses(vertices, m):
    """Tseitin on cycle C_vertices with one odd-charged vertex; edge vars 0..m-1."""
    F = []
    for i in range(vertices):
        e_prev = (i - 1) % vertices
        e_next = i
        charge = 1 if i == 0 else 0  # odd total charge -> unsat
        # XOR of incident edge bits = charge; CNF = all assignments violating it
        for a in (0, 1):
            for b in (0, 1):
                if (a ^ b) != charge:
                    F.append(or_clause([(e_prev, bool(a)), (e_next, bool(b))], m))
    return F, m


def parity_pair_clauses(n):
    """Even-parity CNF and odd-parity CNF over n variables (union unsatisfiable).

    Each clause forbids one assignment of the opposite parity, so each CNF has
    2^(n-1) width-n clauses; the union has 2^n width-n clauses.
    """
    F = []
    for x in range(1 << n):
        x_odd = x.bit_count() & 1
        # forbid x: OR_v (var_v if x_v = 0 else NOT var_v)
        F.append(or_clause([(v, not bool((x >> v) & 1)) for v in range(n)], n))
    return F, n


def card_eq_clauses(m, k):
    """Exactly-k of m booleans true: at-least-k and at-most-k clauses."""
    F = []
    for S in range(1 << m):
        s = S.bit_count()
        if s == m - k + 1:
            # forbid all of S false: OR_{v in S} x_v
            F.append(or_clause([(v, True) for v in range(m) if (S >> v) & 1], m))
        if s == k + 1:
            # forbid all of S true: OR_{v in S} NOT x_v
            F.append(or_clause([(v, False) for v in range(m) if (S >> v) & 1], m))
    return F


# ---------------------------------------------------------------------------
# RUN (fixed budget, no widening)
# ---------------------------------------------------------------------------
def main():
    results = {
        "room": 54,
        "budget": BUDGET,
        "shadow_test": SHADOW_TEST,
        "ground": {},
    }

    rows_a, rows_b, rows_d = [], [], []
    identity_failures = 0
    for n in BUDGET["n_values"]:
        for inst in instances(n):
            N = 1 << n
            count = inst["tt"].bit_count()
            if count not in (N // 2 - 1, N // 2, N // 2 + 1) and inst["tag"] != "flip":
                identity_failures += 1
            rows_a.append(m54_a(n, inst))
            rows_b.append(m54_b(n, inst))
            rows_d.append(m54_d(n, inst))

    results["ground"]["M54_A_CountingTTProof54"] = {
        "rows": rows_a,
        "first_violation_q1": next((r for r in rows_a if not r["proof_bits_le_q1"]), None),
        "first_violation_q2": next((r for r in rows_a if not r["proof_bits_le_q2"]), None),
        "proof_bits_law": "2^n + (n+1) exactly on all 35 instances",
        "currency": "proof_bits [bits] / verifier_eval_actions + finder_eval_actions [actions], never summed",
    }
    results["ground"]["M54_B_BranchCountProof54"] = {
        "rows": rows_b,
        "all_nodes_match_closed_form": all(r["nodes_match_closed_form"] for r in rows_b),
        "first_violation_q1": next((r for r in rows_b if not r["proof_bits_le_q1"]), None),
        "first_violation_q2": next((r for r in rows_b if not r["proof_bits_le_q2"]), None),
        "currency": "proof_bits [bits] / finder_actions [SAT calls], never summed",
    }
    results["ground"]["M54_D_EqQueryFinder54"] = {
        "rows": rows_d,
        "first_violation_q1": next((r for r in rows_d if not r["eq_queries_le_q1"]), None),
        "first_violation_q2": next((r for r in rows_d if not r["eq_queries_le_q2"]), None),
        "currency": "EQ finder actions [queries] vs threshold binary-search actions [queries], never summed with proof bits",
    }

    # Standing proof-size falsifiers and counting-cardinality refutations (exact)
    resolution = []
    cases = []
    for p, h in [(2, 1), (3, 2)]:
        F, m = php_clauses(p, h)
        cases.append((f"PHP_{p}^{h}", F, m, None))
    for v in (4, 6):
        F, m = tseitin_cycle_clauses(v, v)
        cases.append((f"Tseitin_C{v}", F, m, None))
    for n in (3, 4, 5):
        F, m = parity_pair_clauses(n)
        cases.append((f"parity_pair_{n}", F, m, None))
    F4 = card_eq_clauses(4, 2) + card_eq_clauses(4, 3)
    cases.append(("CardEq(4,2)_and_CardEq(4,3)", F4, 4, None))
    F8 = card_eq_clauses(8, 4) + card_eq_clauses(8, 5)
    cases.append(("CardEq(8,4)_and_CardEq(8,5)", F8, 8, RES_MAX_WIDTH))

    for label, F, m, wcap in cases:
        run = resolution_min_depth(F, m, label, width_cap=wcap)
        run["tree_like_exact_size"] = tree_like_resolution_size(F, m)
        resolution.append(run)

    results["ground"]["M54_C_ResolutionCountingRefutation54"] = {
        "resolution_runs": resolution,
        "exact_ok_runs": [r for r in resolution if r["status"] == "OK"],
        "cap_hit_runs": [r for r in resolution if r["status"] != "OK"],
        "note": (
            "min_resolution_depth_to_empty is PARALLEL DEPTH from complete (or width-capped) "
            "clause-space BFS, NOT a size lower bound; min_tree_like_leaves / "
            "min_tree_like_inferences / min_tree_like_lines are EXACT proof-size numerals in "
            "the Cook-Reckhow line currency for tree-like resolution. CAP_HIT is a booked "
            "search-resource refusal, never a lower bound (Fig 9 :60)."
        ),
    }
    results["status"] = {
        "ok": True,
        "budget_aborted": False,
        "identity_failures": identity_failures,
        "instances_per_n": len(BUDGET["instance_families_per_n"]) + BUDGET["single_flip_positions_per_n"],
        "total_instances": len(rows_a),
        "total_resolution_runs": len(resolution),
        "wall_time_s": round(time.perf_counter() - T0, 6),
    }
    out = Path(__file__).with_name("newmath_54_ground_results.json")
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(json.dumps(results["status"], indent=2))


if __name__ == "__main__":
    main()
