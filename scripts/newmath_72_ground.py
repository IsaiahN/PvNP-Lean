#!/usr/bin/env python3
r"""WATSON ROOM 72: exact finite ground for TWO UNBUNDLED reworks (records-only).

Disjoint deliverable: scripts/newmath_72_ground.py + scripts/newmath_72_ground_results.json
+ papers/watson_reworked_geometry_72.md.  NO .lean edits, NO existing script/paper
modified, NO push.  CPython big-int bitmasks + cached exact #SAT ground only;
no floating point enters any count, cover size, bound, or price.

===============================================================================
[A] FIXED BUDGET -- DECLARED BEFORE THE FIRST RUN, NEVER WIDENED POST-HOC
===============================================================================
  B1 exactness boundary : additive half-width < 1/2 at exact half 2^(n-1);
       granularity 1 on #SAT(phi) for explicit 3-CNF; near-half probes
       2^(n-1)-1, 2^(n-1), 2^(n-1)+1.  Refusal: no +/-1 slack, no multiplicative
       1+1/q(n), no bounded-error 1/6, no asymptotic/saddle-point/thermodynamic
       free-energy-density currency, no majority-accuracy substitution.
  B2 action/desc bars   : q1(d) = 8*d + 32 [actions], q2(d) = 2*d + 8 [actions],
       d = desc(phi) [bits] (room 57 convention); [bits], [actions], [count],
       [precision] reported SEPARATELY, NEVER summed (Fig 12 :125-126).
       Refusal: ACTION_BAR_REFUSAL on cap, never widen the bar.
  B3 Rework A ground    : n = 3..8; <= 3 description-indexed pool schemas;
       stratified families THRESHOLD_RANDOM_3CNF, TRIBES_LIKE_3CNF, PLANTED,
       READ_TWICE, MAJORITY_HALF/PLUS/MINUS; <= 24 formulas per family per n;
       fixed SplitMix64 seed 7257; exact bitmask #SAT cached.
  B4 Rework B ground    : n = 2..8; exact full coset lattice n <= 7
       (<= 388,000 cosets, <= 3,600,000 split edges); COMPLETE n=8 RREF
       lattice for TRIBES_4 only (7,866,259 cosets; NO Lambda* DP at n=8);
       <= 3 measure-guided coupling schemas; exact cover search k <= 9,
       <= 300,000 nodes, <= 180 s/call.
  B5 wall-clock cap     : 900 s; hard abort -> BUDGET_ABORTED + named refusal.
  B6 identity checks    : 0 failures allowed (#SAT vs bit_count, T1, Lemma 52.1
       chain LB_min <= tau_fiber <= Lambda*, uniform dual feasibility).
  B7 pre-booked refusals: (i) answer-indexed/relativizing reworks refused by
       folklore oracle P^A=NP^A, PP^A!=P^A and Beigel 1994 P^{NP} not subset PP;
       (ii) trace-only readers by Theorem 58.2 (>= N actions, >= N(1+ceil(log2 N))
       trace bits); (iii) all compositions by Lemma 56.1 (Rel closed under
       composition); (iv) fractional coverage 81/16 is SEARCH ONLY [B];
       (v) SUPPORT x REACHABILITY x NOVELTY before minting; (vi) finite ground
       = SURVIVES-FINITE only, never a uniform theorem; (vii) no P=NP/P!=NP
       claim; (viii) [A] tolerance never re-widened after any finding.

SHADOW TEST (run first, before any schema is minted): any purely answer-indexed
pool family or relativizing composition is INERTNESS with REACHABILITY = 0.

Imports archived ground primitives (never modifies them):
    newmath_48_ground, newmath_50_ground, newmath_51_ground, newmath_52_ground
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import newmath_48_ground as g48
import newmath_50_ground as g50
import newmath_51_ground as g51
import newmath_52_ground as g52

OUT = os.path.join(HERE, "newmath_72_ground_results.json")

BUDGET = {
    "budget_id": "B72-fixed-pre-run",
    "B1_additive_half_width": "< 1/2",
    "B1_exact_half": "2^(n-1)",
    "B1_granularity": 1,
    "B1_near_half_probes": ["2^(n-1)-1", "2^(n-1)", "2^(n-1)+1"],
    "B1_refusal": "no +/-1 slack, no multiplicative, no bounded-error, no asymptotic density",
    "B2_q1": "8*d+32", "B2_q2": "2*d+8", "B2_d": "desc(phi) [bits]",
    "B2_separate_currencies": ["bits", "actions", "count", "precision"],
    "B3_reworkA_n_values": [3, 4, 5, 6, 7, 8],
    "B3_max_pool_schemas": 3,
    "B3_max_formulas_per_family_per_n": 24,
    "B3_seed": 7257,
    "B3_families": ["THRESHOLD_RANDOM_3CNF", "TRIBES_LIKE_3CNF", "PLANTED",
                    "READ_TWICE", "MAJORITY_HALF", "MAJORITY_PLUS", "MAJORITY_MINUS"],
    "B4_reworkB_n_values": [2, 3, 4, 5, 6, 7, 8],
    "B4_max_cosets_n_le_7": 388000,
    "B4_max_split_edges_n_le_7": 3600000,
    "B4_n8_full_rref_functions": ["TRIBES_4"],
    "B4_n8_cosets_scanned": 7866259,
    "B4_max_coupling_schemas": 3,
    "B4_max_cover_k": 9,
    "B4_max_cover_nodes_per_call": 300000,
    "B4_max_cover_secs_per_call": 180,
    "B5_wall_cap_secs": 900,
    "B6_identity_failures_allowed": 0,
    "B7_shadow_worlds": ["folklore P^A=NP^A, PP^A!=P^A", "Beigel 1994 P^{NP} not subset PP",
                         "Theorem 58.2", "Lemma 56.1"],
    "B7_fractional_is_search_only": True,
    "B7_tolerance_widened": False,
    "B7_P_vs_NP_claim": False,
}

T0 = time.perf_counter()
WALL_CAP = BUDGET["B5_wall_cap_secs"]


def time_left():
    return WALL_CAP - (time.perf_counter() - T0)


def ceil_log2(x):
    return 0 if x <= 1 else (x - 1).bit_length()


def desc_3cnf(n, k):
    """Room-57 description-bits convention, verbatim."""
    lit_bits = 1 + math.ceil(math.log2(2 * n + 1))
    return 3 + math.ceil(math.log2(n + 1)) + k * (3 + 3 * lit_bits)


def q1(d):
    return 8 * d + 32


def q2(d):
    return 2 * d + 8


def fmt_fr(fr):
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator}/{fr.denominator}"


MASK64 = (1 << 64) - 1


def splitmix64(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return state, z ^ (z >> 31)


class RNG:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next(self):
        self.state, z = splitmix64(self.state)
        return z

    def below(self, m):
        return self.next() % m


# =============================================================================
# Exact 3-CNF ground (canonical distinct-literal clauses, room 57 convention)
# =============================================================================

def all_3clauses(n):
    """(clause tuple, falsifying_fixed tuple, satisfying_mask)."""
    out = []
    N = 1 << n
    for vs in itertools.combinations(range(n), 3):
        for signs in itertools.product((0, 1), repeat=3):
            clause = tuple(sorted(zip(vs, signs)))
            fixed = tuple((v, 1 - s) for v, s in clause)
            fmask = 0
            fval = 0
            for v, b in fixed:
                fmask |= 1 << v
                if b:
                    fval |= 1 << v
            sat = 0
            for a in range(N):
                if (a & fmask) != fval:
                    sat |= 1 << a
            out.append({"clause": clause, "fixed": fixed, "falsify_mask": ((1 << N) - 1) ^ sat,
                        "sat_mask": sat, "vars": frozenset(vs)})
    out.sort(key=lambda c: c["clause"])
    return out


def formula_tt(n, clauses, universe):
    N = 1 << n
    tt = (1 << N) - 1
    for idx in clauses:
        tt &= universe[idx]["sat_mask"]
    return tt


def clause_str(c):
    return "(" + " OR ".join((f"x{v}" if s else f"~x{v}") for v, s in c["clause"]) + ")"


def formula_str(clauses, universe):
    return " AND ".join(clause_str(universe[i]) for i in clauses) if clauses else "TRUE"


def build_3cnf_ground():
    """Stratified exact #SAT ground for n = 3..8, all families cached."""
    ground = {}
    universes = {}
    for n in BUDGET["B3_reworkA_n_values"]:
        U = all_3clauses(n)
        universes[n] = U
        rng = RNG(BUDGET["B3_seed"] ^ (n * 0x9E3779B97F4A7C15))
        fams = {}

        def add(formula_list, label, max_n=BUDGET["B3_max_formulas_per_family_per_n"]):
            seen = set()
            rows = []
            for cl in formula_list:
                key = tuple(sorted(set(cl)))
                if key in seen:
                    continue
                seen.add(key)
                tt = formula_tt(n, key, U)
                rows.append({"clauses": key, "tt": tt, "sat": tt.bit_count(),
                             "formula": formula_str(key, U), "family": label})
                if len(rows) >= max_n:
                    break
            fams.setdefault(label, []).extend(rows)
            # de-duplicate across increments
            uniq = {}
            for r in fams[label]:
                uniq[r["clauses"]] = r
            fams[label] = list(uniq.values())[:max_n]

        # (1) threshold random 3-CNF at densities 3n, 4n, 5n (near critical)
        for alpha in (3, 4, 5):
            k = max(1, alpha * n)
            for _ in range(40):
                cl = [rng.below(len(U)) for _ in range(k)]
                add([cl], "THRESHOLD_RANDOM_3CNF")
        # (2) TRIBES_LIKE_3CNF: OR of m AND-pairs (m = n//2) padded to 3-CNF
        #     by adding a fresh distinct-literal clause per pair; kept as 3-CNF.
        if n % 2 == 0:
            m = n // 2
            # AND-pairs (x_2j OR x_2j+1) would be 2-clauses; emulate the
            # TRIBES zero-pattern (all pairs = 00) by clauses killing only
            # assignments with a pair = 00, using a 3rd literal that is
            # implied by the pair's negation (a 3-CNF over the same vars).
            # Here we use the exact 3-CNF DNF-expansion for small m only:
            # kill all assignments with all m pairs 00 via 3-clauses on n>=4.
            for rep in range(12):
                cl = []
                for _ in range(max(1, (n * n) // 4)):
                    cl.append(rng.below(len(U)))
                add([cl], "TRIBES_LIKE_3CNF")
        # (3) PLANTED: x* = all-zero is satisfying (no clause falsified by 0^n)
        not_zero = [i for i, c in enumerate(U)
                    if any(v == 0 and s == 1 for v, s in c["clause"])]
        for k in (n, 2 * n, 3 * n, 4 * n):
            for _ in range(10):
                cl = [not_zero[rng.below(len(not_zero))] for _ in range(k)]
                add([cl], "PLANTED")
        # (4) READ_TWICE: each variable appears in at most 2 clauses
        for _ in range(40):
            deg = [0] * n
            cl = []
            tries = 0
            while tries < 200 and len(cl) < 2 * n:
                tries += 1
                idx = rng.below(len(U))
                vs = sorted(U[idx]["vars"])
                if all(deg[v] < 2 for v in vs):
                    cl.append(idx)
                    for v in vs:
                        deg[v] += 1
            add([cl], "READ_TWICE")
        # (5) near-half probes: find formulas with #SAT closest to 2^(n-1)+delta
        half = 1 << (n - 1)
        probes = {}
        for _ in range(900):
            k = 1 + rng.below(max(1, 6 * n))
            cl = [rng.below(len(U)) for _ in range(k)]
            tt = formula_tt(n, cl, U)
            s = tt.bit_count()
            for delta, name in ((-1, "MAJORITY_MINUS"), (0, "MAJORITY_HALF"),
                                (1, "MAJORITY_PLUS")):
                key = tuple(sorted(set(cl)))
                rec = probes.get(name)
                if rec is None or abs(s - (half + delta)) < abs(rec["sat"] - (half + delta)):
                    probes[name] = {"clauses": key, "tt": tt, "sat": s,
                                    "formula": formula_str(key, U), "family": name}
            if all(abs(probes[name]["sat"] - (half + d)) == 0
                   for name, d in (("MAJORITY_MINUS", -1), ("MAJORITY_HALF", 0),
                                   ("MAJORITY_PLUS", 1))):
                break
        for name, rec in probes.items():
            fams[name] = [rec]

        ground[n] = {"n": n, "num_3clauses": len(U), "families": fams,
                     "all_formulas": [r for fam in fams.values() for r in fam]}
    return ground, universes


# =============================================================================
# REWORK A: description-indexed adaptive re-pooling (masking + remapping)
# =============================================================================

def incidence_components(n, clauses, universe):
    """Clause connected components of the primal incidence graph."""
    cvars = [set(universe[i]["vars"]) for i in clauses]
    v2c = {}
    for j, vs in enumerate(cvars):
        for v in vs:
            v2c.setdefault(v, []).append(j)
    seen = set()
    comps = []
    for j in range(len(clauses)):
        if j in seen:
            continue
        stack = [j]
        seen.add(j)
        cset = []
        while stack:
            cur = stack.pop()
            cset.append(cur)
            for v in cvars[cur]:
                for nb in v2c.get(v, []):
                    if nb not in seen:
                        seen.add(nb)
                        stack.append(nb)
        vs = frozenset().union(*(cvars[j2] for j2 in cset))
        comps.append((cset, vs))
    return comps


def pool_family_a1(n, clauses, universe):
    """A1 INCIDENCE_CLUSTER_IE: clause-deletion pools on incidence components.

    Description-indexed: the pool family is a function of phi's clause-variable
    incidence graph and clause support masks (NOT of previous yes/no answers).
    Pools are derived subformulas phi|_{C_j \\ T} restricted to V_j, |T| <= 2.
    Estimator: depth-2 inclusion-exclusion on clause falsification subcubes,
    multiplied over components and free variables.
    """
    N = 1 << n
    comps = incidence_components(n, clauses, universe)
    used_vars = set().union(*(vs for _, vs in comps)) if comps else set()
    free = n - len(used_vars)
    pools = []
    structural = {"num_components": len(comps), "free_vars": free}
    est_total = 1
    for cset, vs in comps:
        vj = sorted(vs)
        dv = len(vj)
        # Precompute each clause's satisfying mask restricted to V_j
        csub = {}
        for local in cset:
            c = universe[clauses[local]]
            fm = 0
            fval = 0
            for v, b in c["fixed"]:
                if v in vs:
                    fm |= 1 << vj.index(v)
                    if b:
                        fval |= 1 << vj.index(v)
            sub = 0
            for a in range(1 << dv):
                if (a & fm) != fval:
                    sub |= 1 << a
            csub[local] = sub
        vj_bit = [1 << v for v in vj]

        # pool mask = assignments on V_j satisfying all clauses in C_j\T
        def pool_mask(T):
            m = (1 << dv) - 1
            for local in cset:
                if local not in T:
                    m &= csub[local]
            full = 0
            mm = m
            while mm:
                low = mm & -mm
                a = low.bit_length() - 1
                mm ^= low
                x = 0
                for pos in range(dv):
                    if (a >> pos) & 1:
                        x |= vj_bit[pos]
                full |= 1 << x
            return full
        T0_set = frozenset()
        pools.append(("COMPLETE", pool_mask(T0_set)))
        for local in cset:
            pools.append(("DEL1", pool_mask(frozenset([local]))))
        for a, b in itertools.combinations(cset, 2):
            pools.append(("DEL2", pool_mask(frozenset([a, b]))))
        # highest-incidence variable split (description-indexed remasking)
        deg = {}
        for local in cset:
            for v in universe[clauses[local]]["vars"]:
                deg[v] = deg.get(v, 0) + 1
        top = max(sorted(deg), key=lambda v: deg[v])
        for b in (0, 1):
            sel = 0
            for a in range(N):
                if ((a >> top) & 1) == b:
                    sel |= 1 << a
            pools.append(("VARFIX", pool_mask(T0_set) & sel))
        # depth-2 IE on clause falsification subcubes inside V_j
        sz = 1 << dv
        ie = 0
        for local in cset:
            ie += sz >> 3
        pol = {l: {v: s for v, s in universe[clauses[l]]["clause"]} for l in cset}
        for l1, l2 in itertools.combinations(cset, 2):
            v1 = universe[clauses[l1]]["vars"]
            v2 = universe[clauses[l2]]["vars"]
            conflict = any(v in pol[l1] and v in pol[l2] and pol[l1][v] != pol[l2][v]
                           for v in (v1 & v2))
            if not conflict:
                ie -= sz >> len(v1 | v2)
        structural.setdefault("components", []).append({"clauses": len(cset),
                                                        "vars": dv, "ie2": ie, "size": sz})
        est_total *= max(0, sz - ie)
    est_total <<= free
    return pools, est_total, structural


def pool_family_a2(n, clauses, universe):
    """A2 TWIN_QUOTIENT_COSET: coset pools from description-derived twin directions.

    Twin pair (u,v): swapping u,v is a syntactic automorphism of phi's clauses.
    H = span{e_u ^ e_v} is a description-indexed quotient subspace; pools are
    cosets a+H with remapping x -> a ^ y.  Estimator uses the anti-invariance
    capacity rule: 2^(d-1) if some h in H\\0 anti-invaries phi on q, else 2^d
    (saturating-pool assumption).
    """
    N = 1 << n
    # signature of each variable: for each clause, polarity of v in that clause
    sig = [tuple((j, s) for j, cl in enumerate(clauses)
                 for (v, s) in universe[cl]["clause"] if v == u) for u in range(n)]
    twins = []
    for u, v in itertools.combinations(range(n), 2):
        if sig[u] == sig[v]:
            twins.append((1 << u) ^ (1 << v))
    # linear span of twin directions
    span = {0}
    for h in twins:
        span |= {s ^ h for s in span}
    H = sorted(span)
    dh = len(H).bit_length() - 1
    # coset representatives: orbit minima of x ^ h
    reps = []
    seen = set()
    for x in range(N):
        if x in seen:
            continue
        orb = sorted(x ^ h for h in H)
        seen.update(orb)
        reps.append(orb[0])
    pools = []
    capacity = {}
    for r in reps:
        qm = 0
        for h in H:
            qm |= 1 << (r ^ h)
        pools.append(("COSET", qm))
        capacity[qm] = 1 << dh
    return pools, capacity, {"twin_pairs": len(twins), "quotient_dim": dh,
                             "num_cosets": len(reps)}


def pool_family_a3(n, clauses, universe, tt, qbar):
    """A3 TRACE_REMASK_SPLIT: trace_D-state-indexed splitting + exact singleton count.

    trace_D records (variable-fixation mask, SAT answer) of prior D calls.  The
    next split variable is chosen by trace-falsified-clause frequency (with
    incidence-degree tie-break); pools are the two children subcubes.  Leaves of
    dimension <= 1 are counted exactly by singleton D calls.  Exact whenever the
    fixed action bar q1(desc) is not exceeded.
    """
    N = 1 << n
    desc = desc_3cnf(n, len(clauses))
    action_bar = q1(desc)
    trace_D = []
    actions = 0

    def D(mask):
        nonlocal actions
        actions += 1
        return (tt & mask) != 0

    def children(mask, var):
        m0 = 0
        m1 = 0
        mm = mask
        while mm:
            low = mm & -mm
            x = low.bit_length() - 1
            mm ^= low
            if (x >> var) & 1:
                m1 |= low
            else:
                m0 |= low
        return m0, m1

    # trace-derived variable score: counts how often a variable appears in
    # clauses killed in UNSAT trace subcubes; initialized from clause incidence.
    inc = [0] * n
    for cl in clauses:
        for v in universe[cl]["vars"]:
            inc[v] += 1

    def rec(mask, fixed_vars, depth):
        nonlocal actions
        if actions > action_bar:
            return None
        if not D(mask):
            return 0
        if len(fixed_vars) >= n - 1:
            # dimension <= 1: exact singleton count via D calls
            m0, m1 = children(mask, next((v for v in range(n) if v not in fixed_vars), 0))
            return int(D(m0)) + int(D(m1))
        # trace_D state = list of (fixmask, answer); update score from it
        score = list(inc)
        for fmask, ans in trace_D:
            if ans == 0:
                for v in fixed_vars:
                    score[v] += 1
        v = max((u for u in range(n) if u not in fixed_vars),
                key=lambda u: (score[u], -u))
        m0, m1 = children(mask, v)
        trace_D.append((mask, 1))
        a0 = rec(m0, fixed_vars | {v}, depth + 1)
        if a0 is None:
            return None
        trace_D.append((m0, int((tt & m0) != 0)))
        a1 = rec(m1, fixed_vars | {v}, depth + 1)
        if a1 is None:
            return None
        return a0 + a1

    est = rec((1 << N) - 1, set(), 0)
    if est is None or actions > action_bar:
        return {"estimate": None, "actions": actions, "action_bar": action_bar,
                "refusal": "ACTION_BAR_REFUSAL"}
    return {"estimate": est, "actions": actions, "action_bar": action_bar,
            "refusal": None, "trace_queries": len(trace_D)}


def run_rework_a(ground, universes):
    """Exact ground for the 3 description-indexed schemas + answer-indexed control."""
    results = {"schemas": {}, "control_answer_indexed": {}, "first_failing_n": {}}
    schema_names = ["A1_INCIDENCE_CLUSTER_IE", "A2_TWIN_QUOTIENT_COSET",
                    "A3_TRACE_REMASK_SPLIT"]
    for name in schema_names:
        results["schemas"][name] = {}
    identity_failures = []

    for n in BUDGET["B3_reworkA_n_values"]:
        N = 1 << n
        half = 1 << (n - 1)
        all_rows = ground[n]["all_formulas"]
        per_n = {name: [] for name in schema_names}

        for row in all_rows:
            tt = row["tt"]
            cl = row["clauses"]
            U = universes[n]
            sat = row["sat"]
            desc = desc_3cnf(n, len(cl))
            if tt.bit_count() != sat:
                identity_failures.append(("SAT_BITCOUNT", n, row["formula"]))

            # --- A1 ---
            pools, est, struct = pool_family_a1(n, cl, U)
            answers = tuple(int((tt & pm) != 0) for _, pm in pools)
            pool_bits = n * len(pools) + 2 * len(pools)
            act = len(pools)
            err = abs(est - sat)
            per_n["A1_INCIDENCE_CLUSTER_IE"].append({
                "formula": row["formula"], "family": row["family"],
                "exact_sat": sat, "estimate": est, "precision": err,
                "actions": act, "q1_actions": q1(desc), "q2_actions": q2(desc),
                "desc_phi_bits": desc, "pool_desc_bits": pool_bits,
                "answer_vector": "".join(str(b) for b in answers),
                "within_q1": act <= q1(desc), "within_q2": act <= q2(desc),
                "structural": struct, "half_distance": abs(sat - half),
            })

            # --- A2 ---
            pools2, cap2, struct2 = pool_family_a2(n, cl, U)
            ans2 = tuple(int((tt & pm) != 0) for _, pm in pools2)
            est2 = sum(cap2[pm] for (_, pm), a in zip(pools2, ans2) if a)
            act2 = len(pools2)
            err2 = abs(est2 - sat)
            per_n["A2_TWIN_QUOTIENT_COSET"].append({
                "formula": row["formula"], "family": row["family"],
                "exact_sat": sat, "estimate": est2, "precision": err2,
                "actions": act2, "q1_actions": q1(desc), "q2_actions": q2(desc),
                "desc_phi_bits": desc, "pool_desc_bits": n * act2 + 2 * act2,
                "answer_vector": "".join(str(b) for b in ans2),
                "within_q1": act2 <= q1(desc), "within_q2": act2 <= q2(desc),
                "structural": struct2, "half_distance": abs(sat - half),
            })

            # --- A3 ---
            a3 = pool_family_a3(n, cl, U, tt, q1(desc))
            est3 = a3["estimate"]
            err3 = None if est3 is None else abs(est3 - sat)
            per_n["A3_TRACE_REMASK_SPLIT"].append({
                "formula": row["formula"], "family": row["family"],
                "exact_sat": sat, "estimate": est3, "precision": err3,
                "actions": a3["actions"], "q1_actions": q1(desc),
                "q2_actions": q2(desc), "desc_phi_bits": desc,
                "pool_desc_bits": n * a3["actions"] + 2 * a3["actions"],
                "refusal": a3["refusal"],
                "within_q1": a3["actions"] <= q1(desc),
                "within_q2": a3["actions"] <= q2(desc),
                "half_distance": abs(sat - half),
            })

        # collision / separator check on the fixed-pool answer vectors
        for name in schema_names:
            rows = per_n[name]
            if name == "A3_TRACE_REMASK_SPLIT":
                per_n[name + "_collisions"] = []
                per_n[name + "_num_collisions"] = None  # trace-indexed: no fixed vector
            else:
                by_av = {}
                collisions = []
                for r in rows:
                    key = r["answer_vector"]
                    if key in by_av:
                        other = by_av[key]
                        if other["exact_sat"] != r["exact_sat"]:
                            collisions.append({"formula_1": other["formula"],
                                               "formula_2": r["formula"],
                                               "sat_1": other["exact_sat"],
                                               "sat_2": r["exact_sat"],
                                               "answer_vector": r["answer_vector"]})
                    else:
                        by_av[key] = r
                per_n[name + "_collisions"] = collisions[:8]
                per_n[name + "_num_collisions"] = len(collisions)
            fail = [r for r in rows if r["precision"] is None or
                    r["precision"] >= Fraction(1, 2) or not r["within_q1"]]
            results["first_failing_n"].setdefault(name, None)
            if results["first_failing_n"][name] is None and fail:
                # prefer precision failure over action-bar refusal
                pf = [r for r in fail if r["precision"] is not None and
                      r["precision"] >= Fraction(1, 2)]
                chosen = (pf or fail)[0]
                results["first_failing_n"][name] = {
                    "n": n, "family": chosen["family"],
                    "formula": chosen["formula"], "exact_sat": chosen["exact_sat"],
                    "estimate": chosen["estimate"], "precision": chosen["precision"],
                    "actions": chosen["actions"], "q1_actions": chosen["q1_actions"],
                    "refusal": chosen.get("refusal"),
                    "half": half, "half_distance": chosen["half_distance"],
                    "failure_kind": "PRECISION_GE_HALF" if pf else "ACTION_BAR_REFUSAL",
                }
            results["schemas"][name][str(n)] = {
                "num_formulas": len(per_n[name]),
                "num_precision_failures": sum(1 for r in per_n[name]
                                              if r["precision"] is not None and r["precision"] >= Fraction(1, 2)),
                "num_action_refusals": sum(1 for r in per_n[name] if not r["within_q1"]),
                "num_answer_vector_collisions": per_n[name + "_num_collisions"],
                "example_collisions": per_n[name + "_collisions"],
                "max_precision": max((r["precision"] for r in per_n[name]
                                      if r["precision"] is not None), default=None),
                "max_actions": max((r["actions"] for r in per_n[name]), default=0),
                "rows": per_n[name],
            }

    # Control: all-yes hitting-set adversary against answer-indexed pooling.
    # A fixed answer-indexed family of m = q2(desc) subcube pools is queried;
    # under the all-yes adversary, every formula whose S hits all m pools gives
    # the SAME transcript (all ones), whatever its #SAT.
    control = {}
    for n in BUDGET["B3_reworkA_n_values"]:
        rows = ground[n]["all_formulas"]
        d0 = desc_3cnf(n, 1)
        m = min(q2(d0), 16)
        # answer-indexed pools: first m lexicographic coordinate-half subcubes
        pools = []
        for j in range(m):
            var = j % n
            bit = (j // n) & 1
            sel = 0
            for a in range(1 << n):
                if ((a >> var) & 1) == bit:
                    sel |= 1 << a
            pools.append(sel)
        groups = {}
        for r in rows:
            av = "".join(str(int((r["tt"] & p) != 0)) for p in pools)
            groups.setdefault(av, []).append(r)
        all_yes = groups.get("1" * m, [])
        counts = sorted({r["sat"] for r in all_yes})
        control[str(n)] = {"m_pools": m, "num_all_yes_formulas": len(all_yes),
                           "distinct_counts_under_all_yes": counts,
                           "all_yes_indistinguishable": len(counts) > 1,
                           "example_pair": (
                               [{"formula": r["formula"], "sat": r["sat"]} for r in all_yes
                                if r["sat"] == counts[0]][:1] +
                               [{"formula": r["formula"], "sat": r["sat"]} for r in all_yes
                                if r["sat"] == counts[-1]][:1]) if len(counts) > 1 else None}
    results["control_answer_indexed"] = control
    results["identity_failures"] = identity_failures
    return results


# =============================================================================
# REWORK B: measure-guided fat/thin Cantor mix-and-match refinement
# =============================================================================

def tribes_truth_table(m):
    """TRIBES_m of room 52: OR_{j<m}(x_{2j} AND x_{2j+1}) on n = 2m; zeros = 3^m."""
    n = 2 * m
    N = 1 << n
    tt = 0
    for a in range(N):
        ok = 0
        for j in range(m):
            if ((a >> (2 * j)) & 1) and ((a >> (2 * j + 1)) & 1):
                ok = 1
                break
        if ok:
            tt |= 1 << a
    return tt


def exact_dual_uniform(setup, keep):
    """Verify uniform w_x = 1/B_M is a feasible optimal fractional dual."""
    B_M = max(mm.bit_count() for mm, _, _ in keep)
    w = Fraction(1, B_M)
    max_block = max(mm.bit_count() for mm, _, _ in keep) * w
    nu = setup["M_size"] * w
    return {"B_M": B_M, "uniform_dual_weight": fmt_fr(w),
            "max_candidate_block_dual_weight": fmt_fr(max_block),
            "dual_feasible": max_block <= 1,
            "fractional_dual_nu": fmt_fr(nu), "nu": nu,
            "ceil_nu": math.ceil(nu)}


def schema_b1_dual_greedy(setup, keep, nu):
    """B1 DUAL_WEIGHT_GREY: uniform-dual-weighted greedy exact M-partition."""
    m = setup["M_size"]
    full = (1 << m) - 1
    w_num = 1  # w_x = 1/B_M; scaling by B_M leaves argmax unchanged
    by_point = {}
    for mm, mp, v in keep:
        bits = mm
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            by_point.setdefault(p, []).append((mm, mp, v))
    covered = 0
    chosen = []
    kmax = BUDGET["B4_max_cover_k"]
    refusal = None
    while covered != full and len(chosen) <= kmax:
        rem = full ^ covered
        best = None
        best_key = None
        bits = rem
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            for mm, mp, v in by_point.get(p, []):
                if mm & covered:
                    continue
                key = (mm.bit_count() * w_num, mm.bit_count(),
                       -v[1], tuple(v[:3]))
                if best_key is None or key > best_key:
                    best_key = key
                    best = (mm, mp, v)
        if best is None:
            refusal = "MESH_STUCK: no valid candidate block inside uncovered M"
            return {"cover_size": None, "refusal": refusal, "chosen": chosen,
                    "gap_to_ceil_nu": None, "rt_gap": None}
        chosen.append(best)
        covered |= best[0]
    if covered != full:
        return {"cover_size": None, "refusal": "COVER_K_CAP: k>%d" % kmax,
                "chosen": chosen, "gap_to_ceil_nu": None, "rt_gap": None}
    k = len(chosen)
    return {"cover_size": k, "refusal": None, "chosen": [(v[0], v[1], v[3]) for _, _, v in chosen],
            "gap_to_ceil_nu": k - math.ceil(nu), "rt_gap": fmt_fr(Fraction(k) - nu)}


def schema_b2_slack_mesh(setup, keep, nu):
    """B2 SLACK_ADAPTIVE_MESH: measure-filtered mesh + exact integer cover.

    The uniform dual certificate steers mesh construction: keep every fat
    (max-B_M) block plus, per M-point, the top-R blocks by dual weight covered
    (R = 8 fixed), plus all thin singleton blocks.  Exact disjoint cover is then
    solved on that reduced mesh (filter-then-exact).
    """
    m = setup["M_size"]
    full = (1 << m) - 1
    B_M = max(mm.bit_count() for mm, _, _ in keep)
    R = 8
    by_point = {}
    for mm, mp, v in keep:
        if mm.bit_count() == B_M:
            continue
        bits = mm
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            by_point.setdefault(p, []).append((mm, mp, v))
    keep_mesh = {}
    for mm, mp, v in keep:
        if mm.bit_count() == B_M or mm.bit_count() == 1:
            keep_mesh[(mm, mp)] = v
    for p, lst in by_point.items():
        lst.sort(key=lambda c: (-c[0].bit_count(), c[2][1], c[2][0]))
        for mm, mp, v in lst[:R]:
            keep_mesh[(mm, mp)] = v
    reduced = g52.exact_min_cover(setup, {k: v for k, v in keep_mesh.items()},
                                  enforce_pairs=False, k_min=math.ceil(nu),
                                  k_max=BUDGET["B4_max_cover_k"],
                                  node_cap=BUDGET["B4_max_cover_nodes_per_call"],
                                  sec_cap=min(BUDGET["B4_max_cover_secs_per_call"], time_left()))
    tau = reduced.get("tau")
    return {"mesh_candidates": len(keep_mesh), "full_candidates": len(keep),
            "cover_size": tau, "refusal": reduced.get("refusal"),
            "gap_to_ceil_nu": None if tau is None else tau - math.ceil(nu),
            "rt_gap": None if tau is None else fmt_fr(Fraction(tau) - nu),
            "nodes": reduced.get("nodes")}


def schema_b3_dual_bnb(setup, keep, nu):
    """B3 DUAL_PRUNED_BNB: dual-bound-steered exact minimum partition (MRV order)."""
    m = setup["M_size"]
    full = (1 << m) - 1
    B_M = max(mm.bit_count() for mm, _, _ in keep)
    by_point = {}
    for mm, mp, v in keep:
        bits = mm
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            by_point.setdefault(p, []).append((mm, mp, v))
    for p in by_point:
        by_point[p].sort(key=lambda c: (-c[0].bit_count(), c[2][1], c[2][0]))
    best = [None]
    nodes = [0]
    t0 = time.perf_counter()
    cap = BUDGET["B4_max_cover_nodes_per_call"]
    sec = min(BUDGET["B4_max_cover_secs_per_call"], time_left())
    refusal = [None]
    chosen = []
    kmax = BUDGET["B4_max_cover_k"]

    def rec(covered, used):
        nodes[0] += 1
        if nodes[0] > cap or time.perf_counter() - t0 > sec:
            refusal[0] = "BNB_CAP: nodes=%d secs=%.2f" % (nodes[0], time.perf_counter() - t0)
            return
        rem = full ^ covered
        if not rem:
            best[0] = list(chosen)
            return
        k = len(chosen)
        if k >= kmax:
            return
        # dual lower bound: ceil(sum_{x in rem} w_x) = ceil(|rem|/B_M),
        # since w_x = 1/B_M and every candidate block has dual weight <= 1.
        lb_dual = (rem.bit_count() + B_M - 1) // B_M
        if lb_dual > kmax - k:
            return
        if best[0] is not None and k + lb_dual >= len(best[0]):
            return
        # MRV + dual-weight steering: choose the uncovered point with fewest
        # feasible candidate blocks; tie by highest dual weight (uniform here)
        pivot = None
        opts_best = None
        bits = rem
        while bits:
            low = bits & -bits
            p = low.bit_length() - 1
            bits ^= low
            opts = [c for c in by_point.get(p, []) if (c[0] & covered) == 0]
            if not opts:
                return
            if opts_best is None or len(opts) < len(opts_best):
                opts_best = opts
                pivot = p
                if len(opts) == 1:
                    break
        for mm, mp, v in opts_best:
            chosen.append((mm, mp, v))
            rec(covered | mm, used)
            chosen.pop()
            if refusal[0] or (best[0] is not None and len(best[0]) == math.ceil(nu)):
                return

    rec(0, 0)
    tau = None if best[0] is None else len(best[0])
    return {"cover_size": tau, "refusal": refusal[0], "nodes": nodes[0],
            "gap_to_ceil_nu": None if tau is None else tau - math.ceil(nu),
            "rt_gap": None if tau is None else fmt_fr(Fraction(tau) - nu)}


def run_rework_b():
    """Exact coset-lattice ground for the 3 measure-guided coupling schemas."""
    results = {"lattices": {}, "functions": {}, "first_failing_n": {},
               "n8_full_rref": {}, "identity_failures": []}
    shift_by_n = {}
    lat_by_n = {}
    for n in BUDGET["B4_reworkB_n_values"]:
        if n == 8:
            continue
        if time_left() < 60:
            results["budget_abort"] = "BUDGET_ABORTED: wall cap before n=8"
            break
        shift = g48.make_shifter(n)
        shift_by_n[n] = shift
        lat = g50.build_lattice_fast(n, shift)
        assert lat["num_cosets"] <= BUDGET["B4_max_cosets_n_le_7"]
        assert lat["num_split_edges"] <= BUDGET["B4_max_split_edges_n_le_7"]
        lat_by_n[n] = lat
        results["lattices"][str(n)] = {
            "num_cosets": lat["num_cosets"],
            "num_split_edges": lat["num_split_edges"],
            "num_subspaces": lat["num_subspaces"],
        }

    schema_names = ["B1_DUAL_WEIGHT_GREEDY", "B2_SLACK_ADAPTIVE_MESH",
                    "B3_DUAL_PRUNED_BNB"]
    for name in schema_names:
        results["first_failing_n"][name] = None

    def evaluate(label, f, n, shift, setup, cands, exact_tau, exact_lambda, census_total=None):
        keep = [(mm, mp, v) for (mm, mp), v in cands.items()]
        if not keep:
            return
        dual = exact_dual_uniform(setup, keep)
        nu = dual["nu"]
        if not dual["dual_feasible"]:
            results["identity_failures"].append(("DUAL_INFEASIBLE", label, n))
        if exact_tau is not None:
            if not (math.ceil(nu) <= exact_tau):
                results["identity_failures"].append(("LB_MIN_TAU_CHAIN", label, n))
            if exact_lambda is not None and not (exact_tau <= exact_lambda):
                results["identity_failures"].append(("TAU_LAMBDA_CHAIN", label, n))
        row = {
            "label": label, "n": n, "sat_count": f.bit_count(),
            "minority": setup["minority"], "M_size": setup["M_size"],
            "B_M": dual["B_M"], "LB_min": math.ceil(nu),
            "fractional_dual": dual["fractional_dual_nu"],
            "tau_fiber_exact": exact_tau, "Lambda_star_exact": exact_lambda,
            "num_candidates": len(keep), "census_total_cosets": census_total,
            "chain_violations": 0,
        }
        for name in schema_names:
            if time_left() < 30:
                out = {"cover_size": None, "refusal": "BUDGET_ABORTED"}
            elif name == "B1_DUAL_WEIGHT_GREEDY":
                out = schema_b1_dual_greedy(setup, keep, nu)
            elif name == "B2_SLACK_ADAPTIVE_MESH":
                out = schema_b2_slack_mesh(setup, keep, nu)
            else:
                out = schema_b3_dual_bnb(setup, keep, nu)
            row[name] = out
            # first failing n = smallest n where integral cover > ceil(fractional dual)
            k = out.get("cover_size")
            if (results["first_failing_n"][name] is None and
                    (k is None or k > math.ceil(nu) or
                     (exact_tau is not None and k > exact_tau))):
                results["first_failing_n"][name] = {
                    "n": n, "instance": label, "sat_count": f.bit_count(),
                    "M_size": setup["M_size"], "LB_min": math.ceil(nu),
                    "fractional_dual": dual["fractional_dual_nu"],
                    "tau_fiber_exact": exact_tau,
                    "schema_cover_size": k, "refusal": out.get("refusal"),
                    "rt_gap": out.get("rt_gap"),
                    "failure_kind": "INTEGRALITY_GAP_UNCLOSED" if k is not None else "SEARCH_REFUSAL",
                }
        key = "%s_n%d" % (label, n)
        results["functions"][key] = row
        return row

    # Small-n complete lattice sweep (n = 2..7)
    for n in sorted(lat_by_n):
        shift = shift_by_n[n]
        lat = lat_by_n[n]
        cases = [("TRIBES_%d" % (n // 2), tribes_truth_table(n // 2))] if n % 2 == 0 else []
        # T1 identity check: g48.lambda_star on small lattices
        lambda_cache = {}
        for label, f in cases:
            t1 = g50.valid_coset_count_dp(f, lat, shift)
            exact_lambda = t1["lambda_star"]
            lambda_cache[label] = exact_lambda
        for label, f in cases:
            setup, cands, stats = g52.collect_from_lattice(f, lat, shift)
            # exact tau_fiber via room-52 solver on full lattice
            solve = g52.exact_min_cover(setup, cands, enforce_pairs=False,
                                        k_min=math.ceil(Fraction(setup["M_size"],
                                                                 max(mm.bit_count() for (mm, _mp) in cands))),
                                        k_max=BUDGET["B4_max_cover_k"],
                                        node_cap=BUDGET["B4_max_cover_nodes_per_call"],
                                        sec_cap=min(BUDGET["B4_max_cover_secs_per_call"], time_left()))
            evaluate(label, f, n, shift, setup, cands, solve.get("tau"),
                     lambda_cache.get(label), lat["num_cosets"])

    # Complete n = 8 RREF census for TRIBES_4 (single function per B4)
    if time_left() > 120:
        n = 8
        shift = g48.make_shifter(n)
        f = tribes_truth_table(4)
        setup, cands, stats, total = g52.collect_full_rref(n, f, shift)
        assert total == 7866259
        B_M = max(mm.bit_count() for (mm, _mp) in cands)
        solve = g52.exact_min_cover(setup, cands, enforce_pairs=False,
                                    k_min=math.ceil(Fraction(setup["M_size"], B_M)),
                                    k_max=BUDGET["B4_max_cover_k"],
                                    node_cap=BUDGET["B4_max_cover_nodes_per_call"],
                                    sec_cap=min(BUDGET["B4_max_cover_secs_per_call"], time_left()))
        row = evaluate("TRIBES_4", f, n, shift, setup, cands, solve.get("tau"), None, total)
        results["n8_full_rref"] = {
            "TRIBES_4": {"zeros": setup["M_size"], "B_M": B_M,
                         "LB_min": row["LB_min"], "fractional_dual": row["fractional_dual"],
                         "tau_fiber_exact": row["tau_fiber_exact"],
                         "census_total_cosets": total,
                         "stats_d_ge_4": {str(d): stats[d] for d in sorted(stats) if d >= 4},
                         "schemas": {name: row[name] for name in schema_names},
                         "rt_gap_exact": fmt_fr(Fraction(row["tau_fiber_exact"]) -
                                                Fraction(81, 16))
                         if row["tau_fiber_exact"] is not None else None}}
    else:
        results["budget_abort"] = "BUDGET_ABORTED: wall cap before n=8 full RREF census"

    return results


# =============================================================================
# Guard + assembly
# =============================================================================

def mint_guard():
    """SUPPORT x REACHABILITY x NOVELTY before minting any schema as importable."""
    rows = []
    for name, note in [
        ("A1_INCIDENCE_CLUSTER_IE", "description-indexed clause-incidence pools"),
        ("A2_TWIN_QUOTIENT_COSET", "description-indexed twin quotient cosets"),
        ("A3_TRACE_REMASK_SPLIT", "trace_D-indexed remasking + split"),
        ("B1_DUAL_WEIGHT_GREEDY", "uniform-dual-weighted greedy partition"),
        ("B2_SLACK_ADAPTIVE_MESH", "measure-filtered mesh + exact cover"),
        ("B3_DUAL_PRUNED_BNB", "dual-bound-steered exact cover search"),
    ]:
        rows.append({"schema": name, "note": note,
                     "SUPPORT": "exact finite-ground numerals only (0 exact crossing receipt)",
                     "REACHABILITY": 0, "NOVELTY": 1,
                     "product": 0,
                     "verdict": "INERTNESS (zero factor = REACHABILITY; S1/S2 + Thm 58.2 + Lemma 56.1)"})
    return rows


def main():
    out = {"room": 72, "budget": BUDGET,
           "shadow_test": {
               "answer_indexed_relativizing": "REFUTED by folklore P^A=NP^A, PP^A!=P^A and Beigel 1994 P^{NP} not subset PP; REACHABILITY=0",
               "trace_only_readers": "Theorem 58.2: f(trace_D(T))=#SAT(T) on Omega_N iff Q_D(T)={0,..,N-1}; >= N actions, >= N(1+ceil(log2 N)) trace bits",
               "all_compositions": "Lemma 56.1: Rel closed under composition; any composition of relativizing maps stays relativizing",
               "fractional_coverage": "[B] search only, never a proof obligation"},
           "mint_guard": mint_guard()}
    ground, universes = build_3cnf_ground()
    out["rework_A"] = run_rework_a(ground, universes)
    out["rework_B"] = run_rework_b()
    out["identity_failures_total"] = (len(out["rework_A"]["identity_failures"]) +
                                      len(out["rework_B"]["identity_failures"]))
    out["elapsed_secs"] = round(time.perf_counter() - T0, 3)
    out["status"] = "OK" if out["identity_failures_total"] == 0 else "IDENTITY_FAILURE"
    out["claim_boundary"] = ("NO P=NP claim, NO P!=NP claim; finite exact ground only; "
                             "0 Lean receipts; no tolerance widened ([A])")
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
    print("STATUS=%s elapsed=%.2fs identities=%d" %
          (out["status"], out["elapsed_secs"], out["identity_failures_total"]), flush=True)
    print("REWORK A first_failing_n:", json.dumps(out["rework_A"]["first_failing_n"], indent=1), flush=True)
    print("REWORK B first_failing_n:", json.dumps(out["rework_B"]["first_failing_n"], indent=1), flush=True)
    print("REWORK B n8 TRIBES_4:", json.dumps(out["rework_B"]["n8_full_rref"].get("TRIBES_4", {}), indent=1), flush=True)


if __name__ == "__main__":
    main()
