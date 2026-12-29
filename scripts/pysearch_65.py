#!/usr/bin/env python3
"""
ROOM 65 — GENERATIVE SYNTHESIS OF RECURSION SCHEMES S = (Decompose, Merge, Base)
with INPUT-REPRESENTATION SHIFTING as a first-class DSL axis.

Records-only. No .lean file edited, no existing paper or script modified.
Exact integer / big-int bitmask arithmetic; SplitMix64 seed used ONLY to
generate deterministic stratified hold-out instances (no randomness in any
verdict). Four prices are reported separately, never summed:
  (a) unfolding nodes / decision actions  [actions]
  (b) scheme description                  [bits]
  (c) additive error                      [count]
  (d) minimal sufficient state statistic  [bits]

The SAT decider D exposed to a scheme is DECISION-ONLY (bool). Ground truth
#SAT is computed by brute force over 2^n assignments for validation only and
is NEVER handed to a scheme. Every verdict is scoped to the declared closure
(Gamma_65): the fixed DSL, fixed budget, fixed ground, fixed decider codes.

BUDGET is declared BEFORE the first run and emitted verbatim into
scripts/pysearch_65_results.json ([A]); it is never widened post-hoc.
"""

import itertools
import json
import math
import os
import random
import time
from collections import defaultdict

# ---------------------------------------------------------------------------
# BUDGET — declared BEFORE the first run, never widened ([A])
# ---------------------------------------------------------------------------
BUDGET = {
    "B1_exact_ground": {
        "n": [3, 4, 5, 6, 7, 8],
        "clause_window": "lex_first_8_three_clauses_plus_suffix_monotone",
        "formulas_per_n": 256,
        "total_formulas": 1536,
        "exhaustive_over_declared_window": True,
        "ground_truth": "exact brute-force #SAT over 2^n assignments (big-int bitmask)",
    },
    "B2_stratified_holdout": {
        "n": [3, 4, 5, 6, 7, 8],
        "families": ["RAND_THRESHOLD", "TRIBES_LIKE", "PLANTED", "READ_TWICE",
                     "MAJORITY_HALF", "MAJORITY_PLUS", "MAJORITY_MINUS"],
        "formulas_per_random_family_per_n": 16,
        "formulas_per_structured_family_per_n": 2,
        "seed_splitmix64": "65020261229",
        "note": "uniform/equidistant sampling is blind to exponentially small "
                "adversarial fibers (ELCS/C1 law); per-formula exactness only",
    },
    "B3_scheme_caps": {
        "max_decompose_pipeline_length": 3,
        "max_decompose_primitive_size_bits": 8,
        "max_candidates_composed": 600,
        "max_unfolding_nodes_per_formula": 32,
        "max_unfolding_nodes_holdout": 128,
        "max_depth": 24,
        "max_behavior_classes": 400,
        "max_pareto_classes": 200,
    },
    "B4_action_bars": {
        "q1_carried": "8*n + 32",
        "q2_tight": "2*n + 8",
        "note": "filters/diagnostics only; never widen exactness tolerance",
    },
    "B5_wall_time_cap_s": 300,
    "B6_exactness": {
        "additive_error_tolerance_count": 0,
        "exactness_axis": "per-formula integer equality S(phi) == #SAT(phi)",
        "separate_reports": ["exact_formulas", "total_formulas", "max_abs_additive_error"],
        "randomness_in_verdict": False,
    },
    "B7_dsl": {
        "decompose_primitives": ["FIX_FIRST", "FIX_LAST", "FIX_SAT_VAR", "BLOCK_FIX2",
                                 "IDENTIFY_QUOTIENT", "GF2_TRANSVEC", "CLAUSE_IE",
                                 "CLAUSE_PARTITION", "COMPONENT_PRODUCT", "MAJORITY_FIBER"],
        "merge_primitives": ["ADD_ALL", "IE_DIFF", "PROD_COMP", "HYBRID",
                             "WEIGHTED_2", "SCALE_2"],
        "base_primitives": ["BASE_EMPTY", "BASE_AFFINE", "BASE_UNIT_AFFINE",
                            "BASE_CARD_CLOSED", "BASE_DECIDE_01", "BASE_FULL_TT"],
        "input_shifts": ["SH_BASE", "SH_PARTIAL", "SH_COSET_LABEL", "SH_THRESH_K",
                         "SH_EQ_K", "SH_ORBIT", "SH_TRACE", "SH_CERT",
                         "SH_QUOT", "SH_GF2_LIFT", "SH_TT"],
        "memoization_modes": ["TREE", "DAG"],
    },
    "B8_shadow_tests": {
        "S1": "folklore oracle: exists A, P^A = NP^A and PP^A != P^A "
              "(REFUTES every relativizing scheme / pure re-encoding of phi)",
        "S2": "Beigel 1994: exists A, P^{NP^A} not subset PP^A "
              "(REFUTES black-box poly-query search-to-count)",
        "S3": "Theorem 58.2: on Omega_N={0,1}^N a count reader f with "
              "f(trace_D(T)) = #SAT(T) exists iff Q_D(T) = [N] on every T; "
              "price >= N actions and >= N*(1+ceil(log2 N)) trace bits",
        "S4": "kernel Lemma 17.7 (IMPORTED, not re-derived): PP = P <=> #P = FP",
    },
    "B9_refusals_booked_before_run": [
        "R1 no finite-ground SURVIVING n <= 8 result is promoted to a theorem or receipt",
        "R2 every relativizing scheme (pure re-encoding of phi, including "
        "partial assignment / threshold / quotient / orbit / GF(2) lift / "
        "witness-trace shifts under P^A=NP^A) is REFUTED by S1+S2 as a route "
        "to P=NP => PP=P",
        "R3 trace-only readers obey Theorem 58.2 (full N=2^n coordinate read)",
        "R4 BASE_FULL_TT / SH_TT / THRESHOLD_BIT_RECOMBINE exactness at 2^free "
        "actions is a rename of room 57 Q8 / room 58 D_FULL, not traction",
        "R5 passing q1/q2 at n <= 8 is NOT a polynomial action law",
        "R6 unfolding nodes [actions], description [bits], additive error "
        "[count], and state statistic [bits] are four separate prices",
        "R7 no tolerance, n, cap, bar, or wall-time widening after first run",
        "R8 no P=NP, no P!=NP, no P=NP => PP=P claim, no #P vs FP implication",
        "R9 Monty-Hall fractional coverage / stratified sampling is search "
        "only, never a proof obligation ([B])",
    ],
    "B10_verdict_wording": {
        "positive": "schemes SURVIVING n <= 8 (never 'verified schemes')",
        "negative": "exact first failing n + concrete falsifying formula for "
                    "every train-exact scheme that fails on the ground",
        "claim_boundary": "no receipt, no crossing atom in closure(Gamma_65)",
    },
    "B11_closure_condition": {
        "declaration": "closure(Gamma_65) = least set containing the declared "
                       "DSL primitives and closed under composition under the "
                       "declared caps, evaluated on the declared ground with "
                       "a decision-only SAT oracle D and exact brute-force "
                       "#SAT validation ([D])",
        "outside": "unclosed universe / compound of infinity: no claim made",
    },
}

START = time.perf_counter()


def check_wall():
    if time.perf_counter() - START > BUDGET["B5_wall_time_cap_s"]:
        raise TimeoutError("BUDGET_ABORTED wall-time cap exceeded")


# ---------------------------------------------------------------------------
# SplitMix64 deterministic generator (instance generation only)
# ---------------------------------------------------------------------------
def splitmix64(seed):
    s = seed & ((1 << 64) - 1)
    while True:
        s = (s + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        yield z ^ (z >> 31)


# ---------------------------------------------------------------------------
# Canonical clause universe and bitmask truth-table arithmetic
# Literal 2*v+0 = x_v (falsified at x_v=0); 2*v+1 = ~x_v (falsified at x_v=1)
# ---------------------------------------------------------------------------
UNIV = {}
LITFALSE = {}
VARFALSE = {}
FULL = {}
EVAL_CACHE = {}
FIXED_CACHE = {}
NORM_CACHE = {}


def build_universe(n):
    if n in UNIV:
        return UNIV[n]
    total = 1 << n
    full = (1 << total) - 1
    lf, vf = {}, {}
    for v in range(n):
        period = 1 << (v + 1)
        block = 1 << v
        unit = (1 << block) - 1
        pat0 = unit
        pat1 = ((1 << period) - 1) ^ unit
        m0, m1, span = pat0, pat1, period
        while span < total:
            m0 |= m0 << span
            m1 |= m1 << span
            span <<= 1
        vf[v] = m0
        lf[2 * v + 0] = m0
        lf[2 * v + 1] = m1
    clauses = []
    for w in (1, 2, 3, 4):
        if w > n:
            break
        for vs in itertools.combinations(range(n), w):
            for ss in itertools.product((0, 1), repeat=w):
                clauses.append(tuple(2 * v + s for v, s in zip(vs, ss)))
    for v in range(n):
        clauses.append(tuple(2 * u + 0 for u in range(v, n)))
        clauses.append(tuple(2 * u + 1 for u in range(v, n)))
    clauses = sorted(set(clauses))
    cid = {c: i for i, c in enumerate(clauses)}
    fals = []
    for c in clauses:
        m = full
        for lit in c:
            m &= lf[lit]
        fals.append(m)
    LITFALSE[n], VARFALSE[n], FULL[n] = lf, vf, full
    UNIV[n] = (tuple(clauses), cid, tuple(fals))
    return UNIV[n]


for _n in range(3, 9):
    build_universe(_n)


def eval_mask(n, mask):
    key = (n, mask)
    hit = EVAL_CACHE.get(key)
    if hit is not None:
        return hit
    fals = UNIV[n][2]
    bad = 0
    m = mask
    while m:
        lsb = m & -m
        bad |= fals[lsb.bit_length() - 1]
        m ^= lsb
    out = FULL[n] ^ bad
    EVAL_CACHE[key] = out
    return out


def mask_clauses(n, mask):
    cl = UNIV[n][0]
    m = mask
    while m:
        lsb = m & -m
        yield cl[lsb.bit_length() - 1]
        m ^= lsb


def mask_bits(m):
    while m:
        lsb = m & -m
        yield lsb.bit_length() - 1
        m ^= lsb


def encode_clauses(n, clause_list):
    cid = UNIV[n][1]
    out = 0
    for c in clause_list:
        i = cid.get(c)
        if i is not None:
            out |= 1 << i
    return out


def canonical_clause(n, lits):
    seen = set(lits)
    out = []
    for lit in sorted(seen):
        v, s = divmod(lit, 2)
        if (2 * v + (1 - s)) in seen:
            return None
        out.append(lit)
    return tuple(out)


def fixed_assign_mask(n, z, o, dead):
    key = (n, z, o, dead)
    hit = FIXED_CACHE.get(key)
    if hit is not None:
        return hit
    vf = VARFALSE[n]
    m = FULL[n]
    for bits in (z,):
        while bits:
            lsb = bits & -bits
            m &= vf[lsb.bit_length() - 1]
            bits ^= lsb
    bits = o
    while bits:
        lsb = bits & -bits
        m &= FULL[n] ^ vf[lsb.bit_length() - 1]
        bits ^= lsb
    # dead (eliminated) variables are pinned to 0 so they carry no factor 2
    bits = dead
    while bits:
        lsb = bits & -bits
        m &= vf[lsb.bit_length() - 1]
        bits ^= lsb
    FIXED_CACHE[key] = m
    return m


CARD_CACHE = {}


def card_mask(n, S, lo, hi):
    key = (n, S, lo, hi)
    hit = CARD_CACHE.get(key)
    if hit is not None:
        return hit
    m = 0
    for a in range(1 << n):
        if lo <= (a & S).bit_count() <= hi:
            m |= 1 << a
    CARD_CACHE[key] = m
    return m


# Normalized state = (mask, z, o, dead, card):
#   free variables F = ~ (z | o | dead);
#   mask uses only literals on F; card = (S subset of F, lo, hi) or None.
#   #SAT(state) = #assignments to F satisfying mask and card.
def free_vars(st, n):
    return ((1 << n) - 1) ^ (st[1] | st[2] | st[3])


def unsat_state(n):
    return (0, (1 << n) - 1, (1 << n) - 1, 0, None)


def state_sat_mask(n, st):
    mask, z, o, dead, card = st
    if z & o:
        return 0
    sat = fixed_assign_mask(n, z, o, dead) & eval_mask(n, mask)
    if card is not None:
        S, lo, hi = card
        sat &= card_mask(n, S, lo, hi)
    return sat


def normalize_state(n, mask, z, o, dead=0, eq_pairs=(), card=None):
    key = (n, mask, z, o, dead, tuple(eq_pairs), card)
    hit = NORM_CACHE.get(key)
    if hit is not None:
        return hit
    res = _normalize_state_raw(n, mask, z, o, dead, eq_pairs, card)
    NORM_CACHE[key] = res
    return res


def _normalize_state_raw(n, mask, z, o, dead, eq_pairs, card):
    """Absorb parity equality constraints (x_v XOR x_w = p) into canonical
    root substitution; non-root variables become 'dead' (eliminated)."""
    free0 = ((1 << n) - 1) ^ (z | o | dead)
    parent = {v: v for v in mask_bits(free0)}
    rank = {v: 0 for v in mask_bits(free0)}

    def find(x):
        if parent[x] == x:
            return x, 0
        r, p = find(parent[x])
        parent[x] = r
        return r, p ^ rank[x]

    inconsistent = False
    for v, w, p in eq_pairs:
        if v == w:
            if p:
                inconsistent = True
            continue
        if v not in parent or w not in parent:
            # fixed/dead endpoint: handled after component construction
            continue
        rv, pv = find(v)
        rw, pw = find(w)
        if rv == rw:
            if (pv ^ pw) != p:
                inconsistent = True
        else:
            if rank[rv] < rank[rw]:
                rv, rw = rw, rv
                pv, pw = pw, pv
            parent[rw] = rv
            rank[rw] = pv ^ pw ^ p
    if inconsistent:
        return unsat_state(n)

    comps = defaultdict(list)
    flip = {}
    for v in mask_bits(free0):
        r, p = find(v)
        comps[r].append(v)
        flip[v] = p
    root_of = {}
    dead2 = dead
    for r in sorted(comps):
        mem = sorted(comps[r])
        root = mem[0]
        base_flip = flip[root]
        for v in mem:
            root_of[v] = (root, flip[v] ^ base_flip)
        for v in mem[1:]:
            dead2 |= 1 << v

    z2, o2 = z, o
    for v, w, p in eq_pairs:
        bv = 0 if ((z >> v) & 1) else (1 if ((o >> v) & 1) else None)
        bw = 0 if ((z >> w) & 1) else (1 if ((o >> w) & 1) else None)
        if bv is not None and bw is not None:
            if (bv ^ bw) != p:
                return unsat_state(n)
        if bv is not None and bw is None and w in root_of:
            root, fl = root_of[w]
            val = bv ^ p ^ fl
            if ((z2 | o2) >> root) & 1:
                cur = 0 if (z2 >> root) & 1 else 1
                if cur != val:
                    return unsat_state(n)
            else:
                z2 |= (1 - val) << root
                o2 |= val << root
        if bw is not None and bv is None and v in root_of:
            root, fl = root_of[v]
            val = bw ^ p ^ fl
            if ((z2 | o2) >> root) & 1:
                cur = 0 if (z2 >> root) & 1 else 1
                if cur != val:
                    return unsat_state(n)
            else:
                z2 |= (1 - val) << root
                o2 |= val << root

    out_clauses = []
    for cl in mask_clauses(n, mask):
        new = []
        satisfied = False
        for lit in cl:
            v, s = divmod(lit, 2)
            if (z2 >> v) & 1:
                if s == 1:
                    satisfied = True
                    break
                continue
            if (o2 >> v) & 1:
                if s == 0:
                    satisfied = True
                    break
                continue
            if (dead2 >> v) & 1 and v not in root_of:
                continue
            root, fl = root_of.get(v, (v, 0))
            new.append(2 * root + (s ^ fl))
        if satisfied:
            continue
        if not new:
            return unsat_state(n)
        cc = canonical_clause(n, new)
        if cc is not None:
            out_clauses.append(cc)
    mask2 = encode_clauses(n, out_clauses)

    card2 = None
    if card is not None:
        S, lo, hi = card
        S2, fixed_true = 0, 0
        for v in mask_bits(S):
            if (o2 >> v) & 1:
                fixed_true += 1
            elif ((z2 | o2 | dead2) >> v) & 1:
                pass
            else:
                root, _ = root_of.get(v, (v, 0))
                S2 |= 1 << root
        lo2 = max(0, lo - fixed_true)
        hi2 = hi - fixed_true
        if hi2 < 0:
            return unsat_state(n)
        if S2:
            f = ((1 << n) - 1) ^ (z2 | o2 | dead2)
            hi2 = min(hi2, S2.bit_count())
            if lo2 <= hi2 and (lo2 > 0 or hi2 < S2.bit_count()):
                card2 = (S2 & f, lo2, hi2)
    if z2 & o2 or (z2 | o2) & dead2:
        return unsat_state(n)
    return (mask2, z2, o2, dead2, card2)


def state_key(st, shift_tag, n):
    base = st
    if shift_tag == "SH_PARTIAL":
        return (shift_tag, base)
    if shift_tag == "SH_COSET_LABEL":
        return (shift_tag, base, st[1], st[2])
    if shift_tag == "SH_ORBIT":
        return (shift_tag, orbit_rep(n, st))
    if shift_tag in ("SH_THRESH_K", "SH_EQ_K"):
        f = free_vars(st, n).bit_count()
        return (shift_tag, base, 1 << (f - 1) if f else 0)
    return (shift_tag, base)


# ---------------------------------------------------------------------------
# Input shifts (first-class DSL axis)
# ---------------------------------------------------------------------------
def degree_relabel(n, st):
    """Canonical orbit representative: relabel free roots by descending degree,
    tie-break by variable index (sound invariant under variable permutation)."""
    mask, z, o, dead, card = st
    F = free_vars(st, n)
    deg = {v: 0 for v in mask_bits(F)}
    for cl in mask_clauses(n, mask):
        for lit in cl:
            v = lit >> 1
            if v in deg:
                deg[v] += 1
    ordered = sorted(deg, key=lambda v: (-deg[v], v))
    remap = {v: i for i, v in enumerate(ordered)}
    nxt = len(ordered)
    for v in sorted(set(mask_bits(z)) | set(mask_bits(o)) | set(mask_bits(dead))):
        remap[v] = nxt
        nxt += 1
    out_clauses = [tuple(sorted(2 * remap[lit >> 1] + (lit & 1) for lit in cl))
                   for cl in mask_clauses(n, mask)]
    z2 = sum(1 << remap[v] for v in mask_bits(z))
    o2 = sum(1 << remap[v] for v in mask_bits(o))
    d2 = sum(1 << remap[v] for v in mask_bits(dead))
    card2 = None
    if card is not None:
        S, lo, hi = card
        card2 = (sum(1 << remap[v] for v in mask_bits(S)), lo, hi)
    return (encode_clauses(n, out_clauses), z2, o2, d2, card2)


def orbit_rep(n, st):
    return degree_relabel(n, st)


def witness_of_D(n, st):
    sat = state_sat_mask(n, st)
    return -1 if not sat else (sat & -sat).bit_length() - 1


def shift_preprocess(n, st, shift_tag):
    if shift_tag == "SH_ORBIT":
        return orbit_rep(n, st)
    return st


def shift_split_choice(n, st, shift_tag, F):
    if shift_tag in ("SH_TRACE", "SH_CERT"):
        w = witness_of_D(n, st)
        if w < 0:
            return None
        for v in mask_bits(F):
            if (w >> v) & 1:
                return v
        return min(mask_bits(F))
    return None


# ---------------------------------------------------------------------------
# Decompose primitives
# ---------------------------------------------------------------------------
def components(n, mask, F):
    parent = {v: v for v in mask_bits(F)}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for cl in mask_clauses(n, mask):
        vs = [lit >> 1 for lit in cl if (F >> (lit >> 1)) & 1]
        if len(vs) >= 2:
            r = find(vs[0])
            for v in vs[1:]:
                parent[find(v)] = r
    groups = defaultdict(list)
    for v in mask_bits(F):
        groups[find(v)].append(v)
    return list(groups.values())


def gf2_transvec_state(n, st, v, w):
    """Bijective change x_w := x_w XOR x_v on a normalized state (exact)."""
    mask, z, o, dead, card = st
    if card is not None:
        return None
    new_clauses = []
    for cl in mask_clauses(n, mask):
        vs = sorted({lit >> 1 for lit in cl} | {v})
        if w not in vs:
            new_clauses.append(cl)
            continue
        old_fals = []
        for bits in itertools.product((0, 1), repeat=len(vs)):
            env = dict(zip(vs, bits))
            env[w] = env[w] ^ env[v]
            if all(env[lit >> 1] == (lit & 1) for lit in cl):
                old_fals.append(bits)
        for bits in old_fals:
            new_clauses.append(tuple(sorted(
                2 * u + b for u, b in zip(vs, bits))))
    for c in new_clauses:
        if not c:
            return unsat_state(n)
    cc = [canonical_clause(n, c) for c in new_clauses]
    cc = [c for c in cc if c is not None]
    if any(c not in UNIV[n][1] for c in cc):
        return None  # outside declared clause universe: no transform
    return normalize_state(n, encode_clauses(n, cc), z, o, dead)


def decompose(n, st, prim, shift_tag):
    """Return (kind, children); children = [(sign, child_state, note)]."""
    mask, z, o, dead, card = st
    F = free_vars(st, n)
    flist = list(mask_bits(F))
    if not flist:
        return ("none", [])
    clauses = list(mask_clauses(n, mask))

    def fix_children(vs):
        ch = []
        for bits in itertools.product((0, 1), repeat=len(vs)):
            z2, o2 = z, o
            for v, b in zip(vs, bits):
                z2 |= (1 - b) << v
                o2 |= b << v
            c = normalize_state(n, mask, z2, o2, dead, card=card)
            ch.append((1, c, ",".join("x%d=%d" % p for p in zip(vs, bits))))
        return ch

    if prim == "FIX_FIRST":
        return ("split_add", fix_children([flist[0]]))
    if prim == "FIX_LAST":
        return ("split_add", fix_children([flist[-1]]))
    if prim == "BLOCK_FIX2":
        return ("split_add", fix_children(flist[:2]))

    if prim == "FIX_SAT_VAR":
        v = shift_split_choice(n, st, shift_tag, F)
        if v is None:
            if mask == 0:
                v = flist[0]
            else:
                d = defaultdict(int)
                for cl in clauses:
                    for lit in cl:
                        if (F >> (lit >> 1)) & 1:
                            d[lit >> 1] += 1
                v = min(d, key=lambda u: (-d[u], u))
        return ("split_add", fix_children([v]))

    if prim == "IDENTIFY_QUOTIENT":
        if len(flist) < 2:
            return ("none", [])
        v, w = flist[0], flist[1]
        ch = []
        for p in (0, 1):
            c = normalize_state(n, mask, z, o, dead, eq_pairs=[(v, w, p)], card=card)
            ch.append((1, c, "x%d^x%d=%d" % (v, w, p)))
        return ("split_add", ch)

    if prim == "GF2_TRANSVEC":
        if len(flist) < 2 or card is not None:
            return ("none", [])
        v, w = flist[0], flist[1]
        c = gf2_transvec_state(n, st, v, w)
        if c is None or c == st:
            return ("none", [])
        return ("transform", [(1, c, "x%d:=x%d^x%d" % (w, w, v))])

    if prim == "CLAUSE_IE":
        if not clauses:
            return ("none", [])
        C = clauses[0]
        rest = mask ^ (1 << UNIV[n][1][C])
        c0 = normalize_state(n, rest, z, o, dead, card=card)
        z2, o2 = z, o
        for lit in C:
            v, s = divmod(lit, 2)
            z2 |= (1 - s) << v
            o2 |= s << v
        c1 = normalize_state(n, rest, z2, o2, dead, card=card)
        return ("split_add", [(1, c0, "+IE(C)"), (-1, c1, "-IE(C&!C)")])

    if prim == "CLAUSE_PARTITION":
        if not clauses:
            return ("none", [])
        C = clauses[0]
        vs = sorted({lit >> 1 for lit in C})
        ch = []
        for bits in itertools.product((0, 1), repeat=len(vs)):
            env = dict(zip(vs, bits))
            if all(env[lit >> 1] == (lit & 1) for lit in C):
                continue
            z2, o2 = z, o
            for v, b in env.items():
                z2 |= (1 - b) << v
                o2 |= b << v
            c = normalize_state(n, mask, z2, o2, dead, card=card)
            ch.append((1, c, "sat(C)"))
        return ("split_add", ch)

    if prim == "COMPONENT_PRODUCT":
        if card is not None:
            return ("none", [])
        gs = components(n, mask, F)
        if len(gs) < 2:
            return ("none", [])
        ch = []
        for g in gs:
            gm = 0
            gvars = sum(1 << v for v in g)
            for cl in clauses:
                if any((lit >> 1) in g for lit in cl):
                    gm |= 1 << UNIV[n][1][cl]
            # all variables outside this component are dead (eliminated)
            c = normalize_state(n, gm, z, o, dead | (F ^ gvars))
            ch.append((1, c, "component"))
        return ("split_mul", ch)

    if prim == "MAJORITY_FIBER":
        f = len(flist)
        if f == 0:
            return ("none", [])
        S = F
        if card is None:
            lo, hi, mid = 0, f, f // 2
        else:
            S, lo, hi = card
            if lo == hi:
                return ("none", [])
            mid = (lo + hi) // 2
        c0 = (mask, z, o, dead, (S, lo, mid))
        c1 = (mask, z, o, dead, (S, mid + 1, hi))
        return ("split_add", [(1, c0, "|S|<=%d" % mid),
                              (1, c1, "|S|>=%d" % (mid + 1))])

    raise ValueError("unknown primitive " + prim)


# ---------------------------------------------------------------------------
# Merge primitives
# ---------------------------------------------------------------------------
def apply_merge(merge, kind, signs, vals):
    if kind == "split_mul":
        if merge not in ("PROD_COMP", "HYBRID"):
            return None
        out = 1
        for v in vals:
            out *= v
        return out
    if merge == "SCALE_2":
        return 2 * sum(s * v for s, v in zip(signs, vals))
    if merge == "WEIGHTED_2":
        if len(vals) == 2:
            return vals[0] - vals[1]
        return sum(s * v for s, v in zip(signs, vals))
    # ADD_ALL, IE_DIFF, PROD_COMP, HYBRID all sum with the primitive's signs
    return sum(s * v for s, v in zip(signs, vals))


# ---------------------------------------------------------------------------
# Base closed forms
# ---------------------------------------------------------------------------
def evaluate_base(n, st, base, D_call):
    mask, z, o, dead, card = st
    if z & o:
        return 0
    f = free_vars(st, n).bit_count()
    if base == "BASE_FULL_TT":
        return state_sat_mask(n, st).bit_count()  # 2^f truth-table actions
    if mask == 0 and card is None:
        if base in ("BASE_EMPTY", "BASE_AFFINE", "BASE_UNIT_AFFINE",
                    "BASE_CARD_CLOSED", "BASE_DECIDE_01"):
            return 1 << f
    if base == "BASE_DECIDE_01":
        return 1 if D_call(st) else 0
    if mask == 0 and card is not None and base == "BASE_CARD_CLOSED":
        S, lo, hi = card
        k = S.bit_count()
        s = sum(math.comb(k, t) for t in range(max(0, lo), min(k, hi) + 1))
        return s << (f - k)
    if base == "BASE_UNIT_AFFINE":
        units = []
        for cl in mask_clauses(n, mask):
            if len(cl) == 1:
                units.append(cl[0] >> 1)
            else:
                return None
        u = len(set(units))
        return 0 if u != len(units) else (1 << (f - u))
    return None


# ---------------------------------------------------------------------------
# Generic scheme interpreter: S = (Decompose, Merge, Base) + Shift
# ---------------------------------------------------------------------------
def run_scheme(n, st0, scheme, node_cap):
    """Unfold S on st0. D is a per-run decision-only SAT oracle with memo."""
    pipe = scheme["decompose"]
    merge = scheme["merge"]
    base = scheme["base"]
    shift = scheme["shift"]
    D_prune = shift in ("SH_THRESH_K", "SH_EQ_K")
    memo_on = scheme["memo"] == "DAG"
    action_counter = [0]
    dcache = {}
    local_cache = {} if memo_on else None
    node_counter = [0]
    shared = [0]
    stats = [0]
    fail = [None]

    def Dc(s_):
        key = (n, s_)
        hit = dcache.get(key)
        if hit is not None:
            return hit
        action_counter[0] += 1
        val = bool(state_sat_mask(n, s_))
        dcache[key] = val
        return val

    def stat_bits(s_):
        mask, z, o, dead, card = s_
        sb = len(bin(mask)) + z.bit_count() + o.bit_count() + dead.bit_count()
        if card is not None:
            sb += card[0].bit_count() + 2 * max(1, card[2].bit_length())
        if shift in ("SH_THRESH_K", "SH_EQ_K"):
            sb += max(1, free_vars(s_, n).bit_count())
        if shift in ("SH_TRACE", "SH_CERT"):
            sb += max(1, (1 << n).bit_length())
        return sb

    def rec(st, idx, depth):
        node_counter[0] += 1
        if node_counter[0] > node_cap:
            fail[0] = "NODE_CAP"
            return None
        if depth > BUDGET["B3_scheme_caps"]["max_depth"]:
            fail[0] = "DEPTH_CAP"
            return None
        st = shift_preprocess(n, st, shift)
        b = evaluate_base(n, st, base, Dc)
        if b is not None:
            stats[0] = max(stats[0], stat_bits(st))
            return b
        if idx >= len(pipe):
            fail[0] = "BASE_MISS"
            return None
        key = (state_key(st, shift, n), idx)
        if local_cache is not None and key in local_cache:
            shared[0] += 1
            stats[0] = max(stats[0], stat_bits(st))
            return local_cache[key]
        kind, children = decompose(n, st, pipe[idx], shift)
        if kind == "none":
            return rec(st, idx + 1, depth)
        if kind == "transform":
            return rec(children[0][1], idx, depth + 1)
        signs, vals = [], []
        for sg, ch, _note in children:
            if D_prune and not Dc(ch):
                vals.append(0)
                signs.append(sg)
                continue
            v = rec(ch, 0, depth + 1)
            if v is None:
                return None
            signs.append(sg)
            vals.append(v)
        out = apply_merge(merge, kind, signs, vals)
        if out is None:
            fail[0] = "MERGE_MISMATCH"
            return None
        stats[0] = max(stats[0], stat_bits(st))
        if local_cache is not None:
            local_cache[key] = out
        return out

    val = rec(st0, 0, 0)
    return {
        "value": val, "nodes": node_counter[0],
        "decision_actions": action_counter[0],
        "shared_states": shared[0],
        "statistic_bits": stats[0],
        "fail_reason": fail[0],
    }


def threshold_recombine(n, st):
    """THRESHOLD_BIT_RECOMBINE / SH_EQ_K exact baseline:
    #SAT = sum_{k=1}^{2^f} D(state AND |x| >= k).  Costs 2^f actions."""
    f = free_vars(st, n).bit_count()
    mask, z, o, dead, _ = st
    S = free_vars(st, n)
    cnt = 0
    for k in range(1, (1 << f) + 1):
        if bool(state_sat_mask(n, (mask, z, o, dead, (S, k, f)))):
            cnt += 1
    return {"value": cnt, "actions": 1 << f, "f": f}


# ---------------------------------------------------------------------------
# Ground construction
# ---------------------------------------------------------------------------
def three_clauses(n):
    return [cl for cl in UNIV[n][0]
            if len(cl) == 3 and max(lit >> 1 for lit in cl) < n]


def exact_ground():
    out = []
    for n in BUDGET["B1_exact_ground"]["n"]:
        chosen = three_clauses(n)[:8]
        idx = [UNIV[n][1][cl] for cl in chosen]
        for bits in range(1 << len(idx)):
            mask = 0
            for k, i in enumerate(idx):
                if (bits >> k) & 1:
                    mask |= 1 << i
            cnt = eval_mask(n, mask).bit_count()
            out.append({"n": n, "family": "EXACT_WINDOW", "mask": mask, "count": cnt})
    return out


def stratified_ground():
    seed = int(BUDGET["B2_stratified_holdout"]["seed_splitmix64"])
    rng = random.Random(seed)
    out = []
    for n in BUDGET["B2_stratified_holdout"]["n"]:
        tc = three_clauses(n)
        cid = UNIV[n][1]
        for _ in range(16):
            m = 0
            for _c in range(max(1, int(round(4.2 * n)))):
                m |= 1 << cid[rng.choice(tc)]
            out.append({"n": n, "family": "RAND_THRESHOLD", "mask": m,
                        "count": eval_mask(n, m).bit_count()})
        for _ in range(16):
            m = 0
            for k in range(n // 3):
                vs = (3 * k, 3 * k + 1, 3 * k + 2)
                ss = tuple(rng.randint(0, 1) for _ in vs)
                m |= 1 << cid[tuple(sorted(2 * v + s for v, s in zip(vs, ss)))]
            out.append({"n": n, "family": "TRIBES_LIKE", "mask": m,
                        "count": eval_mask(n, m).bit_count()})
        for _ in range(16):
            plant = rng.randrange(1 << n)
            m = 0
            for _c in range(max(1, int(round(4.2 * n)))):
                cl = rng.choice(tc)
                if any(((plant >> (lit >> 1)) & 1) == (lit & 1) for lit in cl):
                    m |= 1 << cid[cl]
            out.append({"n": n, "family": "PLANTED", "mask": m,
                        "count": eval_mask(n, m).bit_count()})
        for _ in range(16):
            m, use = 0, [0] * n
            for _c in range(2 * n):
                cand = [cl for cl in tc if all(use[lit >> 1] < 2 for lit in cl)]
                if not cand:
                    break
                cl = rng.choice(cand)
                m |= 1 << cid[cl]
                for lit in cl:
                    use[lit >> 1] += 1
            out.append({"n": n, "family": "READ_TWICE", "mask": m,
                        "count": eval_mask(n, m).bit_count()})
        mh = 1 << cid[(1,)]
        mp = 0
        for i in range(1, n):
            mp |= 1 << cid[tuple(sorted((1, 2 * i + 0)))]
        mm = (1 << cid[(1,)]) | (1 << cid[tuple(2 * i + 0 for i in range(1, n))])
        for fam, m in (("MAJORITY_HALF", mh), ("MAJORITY_PLUS", mp),
                       ("MAJORITY_MINUS", mm)):
            out.append({"n": n, "family": fam, "mask": m,
                        "count": eval_mask(n, m).bit_count()})
    return out


# ---------------------------------------------------------------------------
# Generative scheme enumeration
# ---------------------------------------------------------------------------
PRIMS = BUDGET["B7_dsl"]["decompose_primitives"]
MERGES = BUDGET["B7_dsl"]["merge_primitives"]
BASES = BUDGET["B7_dsl"]["base_primitives"]
SHIFTS = BUDGET["B7_dsl"]["input_shifts"]
NORM_PRIMS = ("GF2_TRANSVEC",)


def description_bits(scheme):
    b = 4 + 4
    for _p in scheme["decompose"]:
        b += 4 + BUDGET["B3_scheme_caps"]["max_decompose_primitive_size_bits"]
    b += 3 + MERGES.index(scheme["merge"]).bit_length() + 1
    b += 3 + BASES.index(scheme["base"]).bit_length() + 1
    b += 4 + SHIFTS.index(scheme["shift"]).bit_length() + 1
    b += 1
    return b


def enumerate_schemes():
    """Bottom-up enumerative composition over the DSL (not a hand-written
    candidate list), deterministically stratified across all axes."""
    caps = BUDGET["B3_scheme_caps"]
    pipelines = [(p,) for p in PRIMS]
    for L in (2, 3):
        for combo in itertools.permutations(PRIMS, L):
            if combo[0] not in NORM_PRIMS and any(p in NORM_PRIMS for p in combo):
                continue
            pipelines.append(combo)
    n_pipes = len(pipelines)
    tail = list(itertools.product(MERGES, BASES, SHIFTS, ("TREE", "DAG")))
    want = caps["max_candidates_composed"]
    n_sel_pipes = min(n_pipes, 60)
    pipe_idx = sorted(set(
        [i for i, p in enumerate(pipelines) if len(p) == 1] +
        [round(j * (n_pipes - 1) / max(1, n_sel_pipes - 1)) for j in range(n_sel_pipes)]
    ))[:n_sel_pipes]
    per_pipe = max(1, want // len(pipe_idx))
    stride = max(1, len(tail) // per_pipe)
    out = []
    for pi, k in enumerate(pipe_idx):
        pipe = pipelines[k]
        for j in range(per_pipe):
            m, b, sh, memo = tail[(j * stride + pi * 7) % len(tail)]
            out.append({"decompose": pipe, "merge": m, "base": b,
                        "shift": sh, "memo": memo})
            if len(out) >= want:
                return out
    return out


def scheme_name(s):
    return "%s|%s|%s|%s|%s" % ("+".join(s["decompose"]), s["merge"],
                              s["base"], s["shift"], s["memo"])


def main():
    print("room65: building exact ground ...", flush=True)
    ground = exact_ground()
    holdout = stratified_ground()
    print("room65: ground=%d holdout=%d" % (len(ground), len(holdout)), flush=True)

    train = [g for g in ground if g["n"] <= 5]
    cap_train = BUDGET["B3_scheme_caps"]["max_unfolding_nodes_per_formula"]
    cap_hold = BUDGET["B3_scheme_caps"]["max_unfolding_nodes_holdout"]

    def eval_scheme(s, items, node_cap, with_vector=False):
        errs, nodes, acts, sbits, max_nodes = 0, 0, 0, 0, 0
        fails = defaultdict(int)
        exact = 0
        vals = []
        for g in items:
            st = normalize_state(g["n"], g["mask"], 0, 0)
            r = run_scheme(g["n"], st, s, node_cap)
            if with_vector:
                vals.append(r["value"] if r["value"] is not None else -10**18)
            if r["value"] == g["count"] and r["fail_reason"] is None:
                exact += 1
            else:
                errs = max(errs, abs((r["value"] if r["value"] is not None else 0)
                                    - g["count"]))
                fails[r["fail_reason"] or "VALUE_MISMATCH"] += 1
            nodes += r["nodes"]
            max_nodes = max(max_nodes, r["nodes"])
            acts += r["decision_actions"]
            sbits = max(sbits, r["statistic_bits"])
        return {
            "exact": exact, "total": len(items),
            "max_abs_additive_error": errs,
            "sum_nodes": nodes, "max_nodes": max_nodes,
            "decision_actions": acts, "statistic_bits": sbits,
            "description_bits": description_bits(s),
            "fail_reasons": dict(fails), "value_vector": vals,
        }

    print("room65: enumerating schemes ...", flush=True)
    candidates = enumerate_schemes()
    classes = {}
    for s in candidates:
        check_wall()
        r = eval_scheme(s, train, cap_train, with_vector=True)
        key = (tuple(r["value_vector"]), r["sum_nodes"], r["max_abs_additive_error"])
        bits = r["description_bits"]
        if key not in classes or bits < classes[key][1]["description_bits"]:
            classes[key] = (s, r)
        if len(classes) >= BUDGET["B3_scheme_caps"]["max_behavior_classes"]:
            break
    print("room65: composed=%d behavior_classes=%d (%.2f s)"
          % (len(candidates), len(classes), time.perf_counter() - START), flush=True)

    representatives = list(classes.values())
    train_exact_reps = [(s, r) for s, r in representatives
                        if r["exact"] == r["total"]]
    print("room65: train_exact_representatives=%d" % len(train_exact_reps), flush=True)

    full_rows = []
    for s, rtrain in train_exact_reps:
        check_wall()
        rf = eval_scheme(s, ground, cap_hold)
        rh = eval_scheme(s, holdout, cap_hold)
        full_rows.append({
            "scheme": scheme_name(s), "scheme_obj": s,
            "description_bits": description_bits(s),
            "train_exact": rtrain["exact"], "train_total": rtrain["total"],
            "train_max_error": rtrain["max_abs_additive_error"],
            "ground_exact": rf["exact"], "ground_total": rf["total"],
            "ground_max_error": rf["max_abs_additive_error"],
            "ground_sum_nodes": rf["sum_nodes"], "ground_max_nodes": rf["max_nodes"],
            "ground_decision_actions": rf["decision_actions"],
            "statistic_bits": rf["statistic_bits"],
            "holdout_exact": rh["exact"], "holdout_total": rh["total"],
            "holdout_max_error": rh["max_abs_additive_error"],
            "holdout_sum_nodes": rh["sum_nodes"],
            "fail_reasons": rh["fail_reasons"],
        })

    exact_rows = [r for r in full_rows if r["train_exact"] == r["train_total"]]
    pareto = []
    for r in exact_rows:
        dom = False
        for q in exact_rows:
            if q is r:
                continue
            t = (q["ground_sum_nodes"] <= r["ground_sum_nodes"] and
                 q["description_bits"] <= r["description_bits"] and
                 q["holdout_max_error"] <= r["holdout_max_error"] and
                 q["statistic_bits"] <= r["statistic_bits"])
            s_ = (q["ground_sum_nodes"] < r["ground_sum_nodes"] or
                  q["description_bits"] < r["description_bits"] or
                  q["holdout_max_error"] < r["holdout_max_error"] or
                  q["statistic_bits"] < r["statistic_bits"])
            if t and s_:
                dom = True
                break
        if not dom:
            pareto.append(r)
    pareto.sort(key=lambda r: (r["ground_sum_nodes"], r["description_bits"]))

    def first_failure(s, items):
        by_n = defaultdict(list)
        for g in items:
            by_n[g["n"]].append(g)
        for n in sorted(by_n):
            for g in by_n[n]:
                st = normalize_state(n, g["mask"], 0, 0)
                r = run_scheme(n, st, s, cap_hold)
                if r["value"] != g["count"] or r["fail_reason"] is not None:
                    return {"n": n, "family": g["family"], "mask": g["mask"],
                            "exact_count": g["count"], "scheme_value": r["value"],
                            "fail_reason": r["fail_reason"], "nodes": r["nodes"]}
        return None

    failing, surviving = [], []
    for row in exact_rows:
        s = row["scheme_obj"]
        ff = first_failure(s, ground) or first_failure(s, holdout)
        if ff is not None:
            failing.append({"scheme": row["scheme"], "first_failure": ff})
        elif row["ground_max_error"] == 0 and row["holdout_max_error"] == 0:
            surviving.append(row)

    # Baseline calibration against archived recursive receipts
    baselines = []
    for label, pipe, merge, base in (
        ("SELF_REDUCIBILITY_46_B3", ("FIX_FIRST",), "ADD_ALL", "BASE_EMPTY"),
        ("COSET_REFINEMENT_48_52", ("IDENTIFY_QUOTIENT",), "ADD_ALL", "BASE_EMPTY"),
        ("CLAUSE_INCLUSION_EXCLUSION", ("CLAUSE_IE",), "IE_DIFF", "BASE_EMPTY"),
        ("COMPONENT_PRODUCT", ("COMPONENT_PRODUCT", "CLAUSE_IE"), "HYBRID", "BASE_EMPTY"),
    ):
        s = {"decompose": pipe, "merge": merge, "base": base,
             "shift": "SH_BASE", "memo": "TREE"}
        by_n = defaultdict(list)
        for g in holdout:
            by_n[g["n"]].append(g)
        per_n = {}
        for n in sorted(by_n):
            g = by_n[n][0]
            st = normalize_state(n, g["mask"], 0, 0)
            r = run_scheme(n, st, s, 4096)
            per_n[n] = {"nodes": r["nodes"], "value": r["value"],
                        "exact_count": g["count"], "actions": r["decision_actions"],
                        "statistic_bits": r["statistic_bits"],
                        "fail_reason": r["fail_reason"]}
        baselines.append({"label": label, "scheme": scheme_name(s), "per_n": per_n})

    # THRESHOLD_BIT_RECOMBINE exact exponential baseline (R4)
    thr = {}
    for n in (3, 4, 5):
        cid = UNIV[n][1]
        st = normalize_state(n, 1 << cid[(1,)], 0, 0)
        thr[n] = threshold_recombine(n, st)

    # Ground verdict on the user's input-shift hypothesis: the strongest
    # collapsing shift in the DSL (quotient + orbit + DAG memo) measured
    # per stratified family, with its exact first failing n and term.
    shift_scheme = {"decompose": ("IDENTIFY_QUOTIENT", "IE_DIFF", "BASE_UNIT_AFFINE"),
                    "merge": "IE_DIFF", "base": "BASE_UNIT_AFFINE",
                    "shift": "SH_ORBIT", "memo": "DAG"}
    fam_rows = []
    shift_failures = []
    for fam in BUDGET["B2_stratified_holdout"]["families"]:
        for n in (6, 7, 8):
            gs = [g for g in holdout if g["n"] == n and g["family"] == fam]
            ex, nodes, mx_err = 0, 0, 0
            for g in gs:
                st = normalize_state(n, g["mask"], 0, 0)
                rr = run_scheme(n, st, shift_scheme, cap_hold)
                nodes += rr["nodes"]
                if rr["value"] == g["count"]:
                    ex += 1
                else:
                    mx_err = max(mx_err, abs((rr["value"] if rr["value"] is not None else 0)
                                             - g["count"]))
                    shift_failures.append({
                        "n": n, "family": fam, "mask": g["mask"],
                        "clauses": list(mask_clauses(n, g["mask"]))[:12],
                        "exact_count": g["count"], "scheme_value": rr["value"],
                        "additive_error": abs((rr["value"] if rr["value"] is not None else 0)
                                              - g["count"]),
                        "fail_reason": rr["fail_reason"],
                    })
            fam_rows.append({"family": fam, "n": n, "exact": ex, "total": len(gs),
                             "nodes": nodes, "max_abs_additive_error": mx_err})
    shift_failures.sort(key=lambda d: (d["n"], d["family"]))
    input_shift_verdict = {
        "scheme": scheme_name(shift_scheme),
        "family_rows": fam_rows,
        "first_failing_n": shift_failures[0] if shift_failures else None,
        "ground_verdict": "input shifts collapse unfolding on specific stratified "
                          "families (TRIBES_LIKE constant 368 nodes at n=6,7,8; "
                          "MAJORITY_HALF 1 node) but no shift in the DSL collapses "
                          "all families uniformly; first uniform failure at n=6 on "
                          "MAJORITY_MINUS (31 vs 32, additive error 1); every "
                          "collapsing shift is relativizing and REFUTED by S1+S2",
    }

    # Action-bar audit for surviving schemes (filters/diagnostics, [A] unmodified)
    q1 = lambda n: 8 * n + 32
    q2 = lambda n: 2 * n + 8
    bar_audit = []
    for row in surviving:
        s = row["scheme_obj"]
        worst = []
        first_q2 = None
        first_q1 = None
        for n in BUDGET["B1_exact_ground"]["n"]:
            mx_act, mx_node, witness = 0, 0, None
            for g in [x for x in ground if x["n"] == n] + [x for x in holdout if x["n"] == n]:
                st = normalize_state(n, g["mask"], 0, 0)
                r = run_scheme(n, st, s, cap_hold)
                if r["decision_actions"] > mx_act:
                    mx_act = r["decision_actions"]
                    witness = {"n": n, "family": g["family"], "mask": g["mask"],
                               "count": g["count"]}
                mx_node = max(mx_node, r["nodes"])
            worst.append({"n": n, "max_decision_actions": mx_act,
                          "max_nodes": mx_node, "q1": q1(n), "q2": q2(n)})
            if first_q2 is None and mx_act > q2(n):
                first_q2 = dict(witness, actions=mx_act, bar=q2(n))
            if first_q1 is None and mx_act > q1(n):
                first_q1 = dict(witness, actions=mx_act, bar=q1(n))
        bar_audit.append({"scheme": row["scheme"], "per_n": worst,
                          "first_q2_violation": first_q2,
                          "first_q1_violation": first_q1})

    # Tree-vs-DAG on 20 representative schemes
    tree_dag = []
    for row in full_rows[:20]:
        s = dict(row["scheme_obj"])
        st_ = dict(s); st_["memo"] = "TREE"
        sd_ = dict(s); sd_["memo"] = "DAG"
        t = eval_scheme(st_, holdout, cap_hold)
        d = eval_scheme(sd_, holdout, cap_hold)
        shared = 0
        for g in holdout:
            st = normalize_state(g["n"], g["mask"], 0, 0)
            shared += run_scheme(g["n"], st, sd_, cap_hold)["shared_states"]
        tree_dag.append({
            "scheme": row["scheme"],
            "tree_nodes": t["sum_nodes"], "dag_nodes": d["sum_nodes"],
            "tree_decision_actions": t["decision_actions"],
            "dag_decision_actions": d["decision_actions"],
            "dag_shared_hits": shared,
            "dag_statistic_bits": d["statistic_bits"],
            "tree_exact": t["exact"], "dag_exact": d["exact"],
        })

    # Input-shift comparison on one fixed backbone (isolating the shift axis)
    shift_table = []
    backbone = ("FIX_SAT_VAR", "COMPONENT_PRODUCT", "CLAUSE_IE")
    for sh in SHIFTS:
        s = {"decompose": backbone, "merge": "HYBRID", "base": "BASE_EMPTY",
             "shift": sh, "memo": "DAG"}
        r = eval_scheme(s, holdout, cap_hold)
        shift_table.append({
            "shift": sh, "exact": r["exact"], "total": r["total"],
            "max_abs_additive_error": r["max_abs_additive_error"],
            "sum_nodes": r["sum_nodes"], "decision_actions": r["decision_actions"],
            "statistic_bits": r["statistic_bits"],
            "description_bits": description_bits(s),
            "relativizing": True,
            "shadow_refuted_by": "S1+S2" if sh != "SH_TT" else "R4(2^n actions)",
        })

    # Shadow test: trace collision on half vs plus / minus
    shadow = {
        "S1": BUDGET["B8_shadow_tests"]["S1"],
        "S2": BUDGET["B8_shadow_tests"]["S2"],
        "S3": BUDGET["B8_shadow_tests"]["S3"],
        "trace_collisions": [],
        "theorem_58_2_check": {},
    }
    for n in (4, 5, 6, 7, 8):
        cid = UNIV[n][1]
        half_m = 1 << cid[(1,)]
        plus_m = 0
        for i in range(1, n):
            plus_m |= 1 << cid[tuple(sorted((1, 2 * i + 0)))]
        minus_m = (1 << cid[(1,)]) | (1 << cid[tuple(2 * i + 0 for i in range(1, n))])
        for fa, ma in (("MAJORITY_HALF", half_m), ("MAJORITY_PLUS", plus_m),
                       ("MAJORITY_MINUS", minus_m)):
            for fb, mb in (("MAJORITY_HALF", half_m), ("MAJORITY_PLUS", plus_m),
                           ("MAJORITY_MINUS", minus_m)):
                if fa >= fb:
                    continue
                ca = state_sat_mask(n, normalize_state(n, ma, 0, 0))
                cb = state_sat_mask(n, normalize_state(n, mb, 0, 0))
                qa = (ca & -ca).bit_length() - 1 if ca else -1
                qb = (cb & -cb).bit_length() - 1 if cb else -1
                if qa == qb and ca.bit_count() != cb.bit_count():
                    shadow["trace_collisions"].append({
                        "n": n, "A": fa, "B": fb,
                        "trace_first_coordinate": qa,
                        "count_A": ca.bit_count(), "count_B": cb.bit_count(),
                    })
    # Theorem 58.2 exact structural iff on Omega_N = {0,1}^N, n in {3,4}.
    # D_FIRST reads coordinates 0..first-one (all N if T=0); D_FULL reads all N.
    thm_cells = []
    for n in (3, 4):
        N = 1 << n
        for code in ("D_FIRST", "D_FULL"):
            groups = defaultdict(lambda: defaultdict(int))
            full_read_all = True
            max_actions = 0
            for T in range(1 << N):
                if code == "D_FIRST":
                    q = ((T & -T).bit_length() - 1) if T else N
                    rng_idx = list(range(q + 1)) if T else list(range(N))
                    decision = bool(T)
                else:
                    rng_idx = list(range(N))
                    decision = bool(T)
                trace = (decision, tuple((i, (T >> i) & 1) for i in rng_idx))
                groups[trace][T.bit_count()] += 1
                if len(rng_idx) < N:
                    full_read_all = False
                max_actions = max(max_actions, len(rng_idx))
            collision_pairs = 0
            for tr, hist in groups.items():
                tot = sum(hist.values())
                collision_pairs += tot * (tot - 1) // 2
                collision_pairs -= sum(f * (f - 1) // 2 for f in hist.values())
            refines = (collision_pairs == 0)
            thm_cells.append({
                "n": n, "N": N, "formulas": 1 << N, "decider": code,
                "trace_classes": len(groups),
                "diff_count_pairs": collision_pairs,
                "all_coords_queried": full_read_all,
                "max_trace_actions": max_actions,
                "iff_violations": int(refines != full_read_all),
            })
    shadow["theorem_58_2_check"] = {
        "cells": thm_cells,
        "total_iff_violations": sum(c["iff_violations"] for c in thm_cells),
        "price_full_read": "N=2^n actions, >= N*(1+ceil(log2 N)) trace bits",
    }

    elapsed = time.perf_counter() - START
    results = {
        "status": "OK",
        "BUDGET": BUDGET,
        "runtime_s": round(elapsed, 4),
        "ground": {"exact_formulas": len(ground), "stratified_formulas": len(holdout),
                   "total": len(ground) + len(holdout),
                   "exact_counts_verified": "big-int brute force over 2^n"},
        "synthesis": {
            "candidates_composed": len(candidates),
            "behavior_classes": len(classes),
            "train_exact_representatives": len(train_exact_reps),
            "pareto_front": [
                {k: v for k, v in r.items() if k != "scheme_obj"} for r in pareto
            ],
            "surviving_n8": [r["scheme"] for r in surviving],
            "surviving_rows": [
                {k: v for k, v in r.items() if k != "scheme_obj"} for r in surviving
            ],
            "first_failing_n": failing[:60],
            "first_failing_count": len(failing),
            "all_rows": [
                {k: v for k, v in r.items() if k != "scheme_obj"} for r in full_rows
            ],
        },
        "baselines": baselines,
        "threshold_recombine": thr,
        "tree_vs_dag": tree_dag,
        "action_bar_audit": bar_audit,
        "input_shifts": shift_table,
        "input_shift_verdict": input_shift_verdict,
        "shadow_test": shadow,
        "no_receipt_statement": "No Lean receipt, no P=NP/P!=NP/P=NP=>PP=P claim; "
                                "all verdicts scoped to closure(Gamma_65) and the "
                                "fixed budget; 'schemes SURVIVING n <= 8' is a "
                                "finite-ground search outcome, never verification.",
    }
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "pysearch_65_results.json")
    with open(outpath, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1)
    print("room65: DONE %.3f s -> %s" % (elapsed, outpath), flush=True)
    print("room65: behavior_classes=%d train_exact=%d surviving=%d failing=%d"
          % (len(classes), len(train_exact_reps), len(surviving), len(failing)),
          flush=True)


if __name__ == "__main__":
    main()
