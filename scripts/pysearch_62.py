#!/usr/bin/env python3
"""
ROOM 62 — GENERAL BOTTOM-UP ENUMERATIVE SYNTHESIS DRIVER over a fixed
polynomial-time DSL, searching for a Python-computable functional F(phi, D)
that outputs exact #SAT(phi) with poly(n) calls to a SAT-decision oracle D.

Records-only. No Lean edits. Exact integer arithmetic only; no randomness in
any verdict (the SplitMix64 seed is used ONLY for deterministic generation of
stratified hold-out instances).

BUDGET is fixed at the head of this file BEFORE the first run and is emitted
verbatim into scripts/pysearch_62_results.json ([A]). It is never widened.

CPython performance device: every candidate program's behavior vector over the
exhaustive small-n ground is stored as a BIT-SLICED Python big-int vector
(tuple of L ints; word k has bit g = k-th bit of F(phi_g)). Composition by
ADD/SUB/MUL is C-level big-int bitwise arithmetic over the entire ground at
once, so thousands of compositions cost milliseconds.

HONEST FRAME: this driver is a census-completion + falsification tool inside a
declared DSL closure. A positive result (a candidate schema SURVIVING n <= 8)
would be a major breakthrough; a negative result is scoped strictly to
"no program of cost <= c in DSL X agrees with #SAT on the tested ground" and
implies NOTHING about #P vs FP. Any pure query-DSL program relativizes and is
REFUTED by the folklore oracle (P^A = NP^A, PP^A != P^A) + Beigel 1994.
"""

import itertools
import json
import os
import time
from collections import defaultdict

# ---------------------------------------------------------------------------
# BUDGET — declared BEFORE the first run, never widened post-hoc ([A])
# ---------------------------------------------------------------------------
BUDGET = {
    "B1_train_ground": {
        "n": [3, 4, 5],
        "clause_window": "lex_first_10_three_clauses",
        "formulas_per_n": {"3": 256, "4": 1024, "5": 1024},
        "total_formulas": 2304,
        "exhaustive_over_declared_window": True,
        "ground_truth": "exact brute-force #SAT over 2^n assignments (big-int bitmask)",
    },
    "B2_heldout_exhaustive_windows": {
        "n": [6, 7, 8],
        "windows": ["lex_first_10_three_clauses", "lex_10_to_19_three_clauses"],
        "formulas_per_cell": 1024,
        "total_formulas": 6144,
    },
    "B3_stratified_holdout": {
        "n": [3, 4, 5, 6, 7, 8],
        "families": ["RAND_THRESHOLD", "TRIBES_LIKE", "PLANTED", "READ_TWICE",
                     "MAJORITY_HALF", "MAJORITY_PLUS", "MAJORITY_MINUS"],
        "formulas_per_random_family_per_n": 16,
        "seed_splitmix64": "6202601",
        "note": "per-formula hold-out tests; uniform/equidistant sampling is blind "
                "to exponentially small adversarial fibers (ELCS/C1 law)",
    },
    "B4_synthesis_caps": {
        "max_program_size_nodes": 5,
        "max_actions_per_formula": 128,
        "max_beam_per_size": 500,
        "max_candidates_composed": 120000,
        "max_depth": 5,
        "bit_slice_width": 16,
        "max_pareto_classes": 300,
    },
    "B5_trace_cap": {"max_trace_steps": 4096,
                     "decider_bank": ["D_FIRST", "D_LAST", "D_MID", "D_DPLL"]},
    "B6_exactness": {
        "additive_error_tolerance_count": 0,
        "exactness_axis": "per-formula binary exactness: M(phi) == #SAT(phi)",
        "separate_reports": ["exact_formulas_count", "max_abs_additive_error"],
        "comparison": "exact integer equality of bit-sliced behavior vector and ground vector",
        "randomness_in_verdict": False,
    },
    "B7_wall_time_cap_s": 300,
    "B8_action_bars": {
        "q1_carried": "8*n + 32",
        "q2_tight": "2*n + 8",
        "note": "bars are filters/diagnostics, never widen exactness tolerance",
    },
    "B9_initial_dsl_layers": {
        "formula_layer": ["K0_SYNTAX", "K1_FIX1", "K2_FIX2", "K3_IDENT", "K4_ADDUNIT",
                          "K5_ADDCL", "K6_CARD", "K7_GF2", "K8_PRODUCT"],
        "query_layer": ["Q_QUERY_D", "Q_BRANCH", "Q_BOUNDED_LOOP", "Q_BINARY_SEARCH"],
        "code_trace_layer": ["K9_TRACE", "K10_TRACE_QUERY"],
        "arithmetic_aggregation": ["ADD", "SUB", "MUL", "SUM_ALL", "LINQ_ALT",
                                   "INTERP", "MOBIUS_HADAMARD"],
    },
    "B10_representative_convention": {
        "rule": "ONE representative per observational-equivalence class, "
                "shortest by description bits (tie-break: actions, size, depth, syntax)",
        "record": ["representative", "class_size", "description_bits", "actions"],
    },
    "B11_refusals_booked_before_run": [
        "R1 no finite-ground exact functional is promoted to an asymptotic theorem",
        "R2 pure query-DSL programs relativize and are REFUTED by S1+S2; only "
        "code/trace-augmented programs can be non-relativizing a priori",
        "R3 trace-only readers are bounded by Theorem 58.2 (trace reader exists "
        "iff all 2^n coordinates queried)",
        "R4 K12_TRUTH exactness at 2^n actions is a rename of room 57 Q8 / room 58 "
        "D_FULL, not traction",
        "R5 passing q1/q2 at n<=8 is NOT a polynomial action law",
        "R6 query-layer D-calls [actions], program description [bits], exactness "
        "[count] and max additive error [count] are separate currencies, never summed",
        "R7 no tolerance, n, cap, bar, or wall-time widening after the first run",
        "R8 no P=NP, no P!=NP, no P=NP => PP=P claim, no implication for #P not subset FP",
    ],
    "B12_shadow_tests": {
        "S1": "folklore oracle: exists A, P^A = NP^A and PP^A != P^A (REFUTES pure query layer)",
        "S2": "Beigel 1994: exists A, P^{NP^A} not subset PP^A (REFUTES black-box search-to-count)",
        "S3": "Theorem 58.2: trace reader exists iff all N=2^n coordinates queried",
        "S4": "kernel Lemma 17.7: PP = P <=> #P = FP (IMPORTED, not re-derived)",
    },
    "B13_verdict_definition": {
        "surviving_n8": "candidate schema SURVIVING n <= 8 (never 'verified schema')",
        "first_failing_n": "least n in {3,...,8} where a train-exact schema has a "
                           "per-formula exactness failure or exceeds the fixed action cap",
        "falsifying_pair": "(phi, psi) with M(phi) == M(psi) and #SAT(phi) != #SAT(psi), "
                           "plus a single-formula error witness",
        "negative_scope": "no program of cost <= c in DSL X agrees with #SAT on the tested ground",
    },
    "B14_input_representation_axis": {
        "representations": ["REPR_PLAIN_CNF", "REPR_THRESHOLD_PAIR", "REPR_EQUALITY_PAIR",
                            "REPR_QUOTIENT", "REPR_COSET_ORBIT", "REPR_WEIGHTED_LIFT",
                            "REPR_CODE_TRACE"],
        "shadow_ceiling": "a pure re-encoding of phi is relativizing and is REFUTED by "
                          "P^A = NP^A, PP^A != P^A; only REPR_CODE_TRACE supplies "
                          "non-oracle information; Theorem 58.2 applies to trace-only readers",
    },
}

START = time.perf_counter()
L = BUDGET["B4_synthesis_caps"]["bit_slice_width"]
DSL_EXTENSIONS = []  # logged explicitly if a failure analysis motivates a new family
ALL_WORD = 0
G_TOTAL = 0


def check_wall():
    if time.perf_counter() - START > BUDGET["B7_wall_time_cap_s"]:
        raise TimeoutError("BUDGET_ABORTED wall-time cap exceeded")


# ---------------------------------------------------------------------------
# Canonical clause universe and exact decider (C-level big-int arithmetic)
# ---------------------------------------------------------------------------
UNIV_CACHE = {}
FALSIFY_CACHE = {}
D_CACHE = {}


def all_clauses(nv):
    if nv in UNIV_CACHE:
        return UNIV_CACHE[nv]
    res = [()]  # empty clause = contradiction (CID 0)
    for w in (1, 2, 3):
        for vs in itertools.combinations(range(nv), w):
            for ss in itertools.product((0, 1), repeat=w):
                res.append(tuple(2 * v + s for v, s in zip(vs, ss)))
    res.sort()
    UNIV_CACHE[nv] = (res, {cl: i for i, cl in enumerate(res)})
    return UNIV_CACHE[nv]


def lit_false_mask(nv, lit):
    v, s = divmod(lit, 2)
    block = 1 << v
    period = 1 << (v + 1)
    unit = (1 << block) - 1
    pat = unit if s == 0 else (((1 << period) - 1) ^ unit)
    total = 1 << nv
    m = pat
    span = period
    while span < total:
        m |= m << span
        span <<= 1
    return m


def falsify_table(nv):
    if nv in FALSIFY_CACHE:
        return FALSIFY_CACHE[nv]
    clauses, _ = all_clauses(nv)
    lit_cache = {}
    tab = []
    for cl in clauses:
        m = (1 << (1 << nv)) - 1
        for lit in cl:
            if lit not in lit_cache:
                lit_cache[lit] = lit_false_mask(nv, lit)
            m &= lit_cache[lit]
        tab.append(m)
    FALSIFY_CACHE[nv] = tab
    return tab


def decider(nv, mask):
    """Exact SAT decider on CNF bitmask over universe(nv) -> (bool, int).
    Simulates D for ground evaluation; each program call is booked as 1 action."""
    key = (nv, mask)
    hit = D_CACHE.get(key)
    if hit is not None:
        return hit
    tab = falsify_table(nv)
    unsat = 0
    m = mask
    while m:
        lsb = m & -m
        unsat |= tab[lsb.bit_length() - 1]
        m ^= lsb
    cnt = (1 << nv) - unsat.bit_count()
    out = (cnt > 0, cnt)
    D_CACHE[key] = out
    return out


def mask_bits(mask):
    m = mask
    while m:
        lsb = m & -m
        yield lsb.bit_length() - 1
        m ^= lsb


def three_clauses(n):
    return [cl for cl in sorted(all_clauses(n)[1]) if len(cl) == 3]


def ground_cell(n, window):
    tc = three_clauses(n)
    chosen = tc[:10] if window == "lex_first_10_three_clauses" else tc[10:20]
    cid = all_clauses(n)[1]
    idx = [cid[cl] for cl in chosen]
    formulas = []
    for bits in range(1 << len(idx)):
        mask, b, k = 0, bits, 0
        while b:
            if b & 1:
                mask |= 1 << idx[k]
            b >>= 1
            k += 1
        formulas.append((mask, decider(n, mask)[1]))
    return {"n": n, "window": window, "clauses": chosen, "formulas": formulas}


# ---------------------------------------------------------------------------
# Polynomial-time formula transformations (formula layer)
# ---------------------------------------------------------------------------
def map_clause(cl, nv_out):
    c = all_clauses(nv_out)[1].get(cl)
    return 0 if c is None else (1 << c)


def fix_formula(mask, n, i, b, nv_out):
    out = 0
    # literal (i,s) is TRUE under x_i=b iff s = 1-b; FALSE iff s = b
    fl, tl = 2 * i + b, 2 * i + (1 - b)
    clauses = all_clauses(n)[0]
    for cid in mask_bits(mask):
        cl = clauses[cid]
        if fl in cl:
            new = tuple(x for x in cl if x != fl)  # may be () = empty clause
            out |= map_clause(new, nv_out)
        elif tl not in cl:
            out |= map_clause(cl, nv_out)
    return out


def ident_formula(mask, n, i, j, nv_out):
    out = 0
    clauses = all_clauses(n)[0]
    for cid in mask_bits(mask):
        new = sorted({(2 * i + (lit & 1)) if (lit >> 1) == j else lit
                      for lit in clauses[cid]})
        vs = [lit >> 1 for lit in new]
        if len(vs) == len(set(vs)):
            out |= map_clause(tuple(new), nv_out)
    return out


def add_clause_formula(mask, n, cl, nv_out):
    return mask | map_clause(cl, nv_out)


def card_ge_gadget(S, k, n, nv_out=None):
    """Exact cardinality marker: fresh y <-> (>= k of S true)."""
    if nv_out is None:
        nv_out = n + 2
    y, out = n, 0
    for T in itertools.combinations(S, len(S) - k + 1):
        out |= map_clause(tuple(sorted([2 * y + 1] + [2 * v for v in T])), nv_out)
    for T in itertools.combinations(S, k):
        out |= map_clause(tuple(sorted([2 * y] + [2 * v + 1 for v in T])), nv_out)
    return out


def gf2_restrict_formula(mask, n, spec, nv_out=None):
    """Invertible GF(2) transvection x_v := y_v XOR y_w in 3-CNF with aux z = XOR."""
    if nv_out is None:
        nv_out = n + 2
    v, w = spec
    z = n
    aux = 0
    for cl_t in ((2 * z + 1, 2 * v, 2 * w),
                 (2 * z + 1, 2 * v + 1, 2 * w + 1),
                 (2 * z, 2 * v, 2 * w + 1),
                 (2 * z, 2 * v + 1, 2 * w)):
        aux |= map_clause(tuple(sorted(cl_t)), nv_out)
    clauses = all_clauses(n)[0]
    out = 0
    for cid in mask_bits(mask):
        new = []
        for lit in clauses[cid]:
            var, s = divmod(lit, 2)
            new.append(2 * z + s if var == v else lit)
        new = tuple(sorted(set(new)))
        out |= map_clause(new, nv_out)
    return (out | aux) if out else 0


def prod_formula(mask, n):
    """Disjoint union / self-product: phi(x) AND phi(y), #SAT = count^2."""
    clauses = all_clauses(n)[0]
    out = mask
    for cid in mask_bits(mask):
        out |= map_clause(tuple(sorted(lit + 2 * n for lit in clauses[cid])), 2 * n)
    return out


def prefix_exact_formula(mask, n, k, t):
    """phi AND (exactly t of first k vars true), 3-CNF for k <= 3."""
    out = mask
    vs = list(range(k))
    for T in itertools.combinations(vs, k - t + 1):
        out |= map_clause(tuple(sorted(2 * v for v in T)), n)
    for T in itertools.combinations(vs, t + 1):
        out |= map_clause(tuple(sorted(2 * v + 1 for v in T)), n)
    return out


# ---------------------------------------------------------------------------
# Explicit small decider programs and bounded trace statistics (code layer)
# ---------------------------------------------------------------------------
def trace_stats(n, mask, code):
    tab = falsify_table(n)
    bad = 0
    for cid in mask_bits(mask):
        bad |= tab[cid]
    sat = ((1 << (1 << n)) - 1) ^ bad
    total = 1 << n
    cap = BUDGET["B5_trace_cap"]["max_trace_steps"]
    if code == "D_FIRST":
        q = (sat & -sat).bit_length() if sat else total + 1
    elif code == "D_LAST":
        q = (total - sat.bit_length()) if sat else total + 1
    elif code == "D_MID":
        h = 1 << (n - 1)
        low, high = sat & ((1 << h) - 1), sat >> h
        q = ((low & -low).bit_length() + h) if low else (
            total - h - high.bit_length() if high else total + 1)
    elif code == "D_DPLL":
        clauses = all_clauses(n)[0]
        todo = [list(clauses[cid]) for cid in mask_bits(mask)]
        steps, branches = 0, 0
        while todo and steps < cap:
            steps += 1
            unit = next((cl[0] for cl in todo if len(cl) == 1), None)
            if unit is None:
                branches += 1
                unit = min(todo, key=min)[0]
            v, s = divmod(unit, 2)
            nt, ok = [], True
            for cl in todo:
                if 2 * v + (1 - s) in cl:
                    c2 = [x for x in cl if x != 2 * v + (1 - s)]
                    if not c2:
                        ok = False
                        break
                    nt.append(c2)
                elif 2 * v + s not in cl:
                    nt.append(cl)
            if not ok:
                break
            todo = nt
        return (min(steps, cap + 1), branches)
    else:
        raise ValueError(code)
    return (min(q, cap + 1), 0)


# ---------------------------------------------------------------------------
# Query layer: Query_D(psi): bit + bounded control flow
# (branch, bounded loop, binary search over an assignment/count range)
# ---------------------------------------------------------------------------
def query_branch_first(mask, n):
    """IF Query_D(FIX(0,0)) THEN 2^(n-1) ELSE 0 (branch on one query bit)."""
    return (1 << (n - 1)) if decider(n, fix_formula(mask, n, 0, 0, n))[0] else 0


def query_branch_nested(mask, n):
    """IF Query_D(FIX(0,0)) THEN Query_D(FIX(0,1)) ELSE Query_D(FIX(1,0))."""
    if decider(n, fix_formula(mask, n, 0, 0, n))[0]:
        return int(decider(n, fix_formula(mask, n, 0, 1, n))[0])
    return int(decider(n, fix_formula(mask, n, 1, 0, n))[0])


def query_bounded_loop(mask, n):
    """BOUNDED LOOP t=0..min(n,3): accumulate Query_D(phi & exactly t of first 3 vars)."""
    k = min(n, 3)
    return sum(int(decider(n, prefix_exact_formula(mask, n, k, t))[0]) for t in range(k + 1))


def query_binary_search_min(mask, n):
    """BINARY SEARCH over truth-table range [0,2^n): monotone prefix-sat predicate
    P(prefix) = Query_D(phi restricted to high-order assignment prefix).
    Returns lexicographically first satisfying assignment index, else 2^n.
    Uses at most n+1 D-calls [actions]."""
    if not decider(n, mask)[0]:
        return 1 << n
    prefix = []
    for i in range(n - 1, -1, -1):
        trial = prefix + [(i, 0)]
        fm = mask
        for var, b in trial:
            fm = fix_formula(fm, n, var, b, n)
        if decider(n, fm)[0]:
            prefix = trial
        else:
            prefix = prefix + [(i, 1)]
    val = 0
    for var, b in prefix:
        val |= b << var
    return val


def query_trace_branch(mask, n):
    """CODE/TRACE + QUERY: IF (trace D_FIRST queries <= 2^(n-1))
    THEN Query_D(FIX(0,0)) ELSE Query_D(FIX(0,1)). 1 trace inspection + 1 D-call."""
    t_q = trace_stats(n, mask, "D_FIRST")[0]
    if t_q <= (1 << (n - 1)):
        return int(decider(n, fix_formula(mask, n, 0, 0, n))[0])
    return int(decider(n, fix_formula(mask, n, 0, 1, n))[0])


# ---------------------------------------------------------------------------
# Bit-sliced exact integer vectors (C-level big-int SIMD)
# ---------------------------------------------------------------------------
def bs_const(val, G):
    """Two's-complement L-bit encoding of a scalar broadcast over G lanes."""
    allbits = (1 << G) - 1
    v = val & ((1 << L) - 1)
    return tuple(allbits if (v >> k) & 1 else 0 for k in range(L))


def _add_planes(x, y, W):
    carry = 0
    out = []
    for k in range(W):
        a, b = x[k], y[k]
        out.append(a ^ b ^ carry)
        carry = (a & b) | (carry & (a ^ b))
    return tuple(out)


def bs_add(x, y):
    return _add_planes(x, y, L)


def bs_sub(x, y):
    borrow = 0
    out = []
    for k in range(L):
        a, b = x[k], y[k]
        out.append(a ^ b ^ borrow)
        borrow = ((~a & b) | (borrow & ~(a ^ b))) & ALL_WORD
    return tuple(out)


def bs_mul(x, y):
    """Exact two's-complement L-bit multiplication via 2L-plane schoolbook."""
    if all(w == 0 for w in x[1:]) and all(w == 0 for w in y[1:]):
        return (x[0] & y[0],) + (0,) * (L - 1)
    W = 2 * L
    X = list(x) + ([x[L - 1]] * L if x[L - 1] else [0] * L)
    Y = list(y) + ([y[L - 1]] * L if y[L - 1] else [0] * L)
    z = tuple(0 for _ in range(W))
    for k in range(W):
        yk = Y[k]
        if yk == 0:
            continue
        term = [0] * W
        for j in range(W - k):
            term[j + k] = X[j] & yk
        z = _add_planes(z, tuple(term), W)
    return z[:L]


def bs_decode(vec, G):
    """Decode L-plane two's-complement vector to G exact signed integers."""
    out = [0] * G
    nbytes = (G + 7) // 8
    for k in range(L):
        w = vec[k].to_bytes(nbytes, "little")
        for j, byte in enumerate(w):
            base, b = j * 8, byte
            while b:
                low = b & -b
                idx = base + low.bit_length() - 1
                if idx < G:
                    out[idx] |= 1 << k
                b ^= low
    half = 1 << (L - 1)
    mod = 1 << L
    return [u - mod if u >= half else u for u in out]


# ---------------------------------------------------------------------------
# DSL atom table: name, family, actions(n) expression, desc_bits, kind, payload, layer
# ---------------------------------------------------------------------------
ATOM_SPECS = [
    ("C_ZERO", "K0_SYNTAX", "0", 8, "const", 0, "syntax"),
    ("C_ONE", "K0_SYNTAX", "0", 8, "const", 1, "syntax"),
    ("C_POW", "K0_SYNTAX", "0", 8, "const", "pow", "syntax"),
    ("C_HALF", "K0_SYNTAX", "0", 8, "const", "half", "syntax"),
    ("C_CLAUSES", "K0_SYNTAX", "0", 8, "const", "clauses", "syntax"),
    ("C_N", "K0_SYNTAX", "0", 8, "const", "n", "syntax"),
    ("FIX1_SUM", "K1_FIX1", "2*n", 12, "family", "sum", "formula"),
    ("FIX1_FIRST_0", "K1_FIX1", "1", 12, "single", ("fix", 0, 0), "formula"),
    ("FIX1_FIRST_1", "K1_FIX1", "1", 12, "single", ("fix", 0, 1), "formula"),
    ("FIX1_LAST_0", "K1_FIX1", "1", 12, "single", ("fix", "last", 0), "formula"),
    ("FIX1_LAST_1", "K1_FIX1", "1", 12, "single", ("fix", "last", 1), "formula"),
    ("FIX2_SUM", "K2_FIX2", "4*n*(n-1)//2", 12, "family", "sum", "formula"),
    ("IDENT_SUM", "K3_IDENT", "n*(n-1)", 12, "family", "sum", "formula"),
    ("IDENT_FIRST", "K3_IDENT", "1", 12, "single", ("ident", 0, 1), "formula"),
    ("ADDUNIT_SUM", "K4_ADDUNIT", "2*n", 12, "family", "sum", "formula"),
    ("ADDUNIT_FIRST_0", "K4_ADDUNIT", "1", 12, "single", ("addunit", 0, 0), "formula"),
    ("ADDUNIT_FIRST_1", "K4_ADDUNIT", "1", 12, "single", ("addunit", 0, 1), "formula"),
    ("ADDCL_SUM", "K5_ADDCL", "min(8*n*(n-1)*(n-2)//6, 24)", 12, "family", "sum", "formula"),
    ("CARD_SUM", "K6_CARD", "len(CARD_SPECS(n))", 12, "family", "sum", "formula"),
    ("GF2_SUM", "K7_GF2", "len(GF2_SPECS(n))", 12, "family", "sum", "formula"),
    ("PROD_SELF", "K8_PRODUCT", "1", 12, "single", ("prod",), "formula"),
    ("TRACE_FIRST_Q", "K9_TRACE", "0", 14, "trace", ("D_FIRST", 0), "code_trace"),
    ("TRACE_LAST_Q", "K9_TRACE", "0", 14, "trace", ("D_LAST", 0), "code_trace"),
    ("TRACE_MID_Q", "K9_TRACE", "0", 14, "trace", ("D_MID", 0), "code_trace"),
    ("TRACE_DPLL_B", "K9_TRACE", "0", 14, "trace", ("D_DPLL", 1), "code_trace"),
    ("Q_BRANCH_FIRST", "Q_BRANCH", "1", 16, "query", "branch_first", "query"),
    ("Q_BRANCH_NESTED", "Q_BRANCH", "2", 16, "query", "branch_nested", "query"),
    ("Q_BOUNDED_LOOP", "Q_BOUNDED_LOOP", "min(n,3)+1", 16, "query", "loop", "query"),
    ("Q_BINARY_SEARCH", "Q_BINARY_SEARCH", "n+1", 18, "query", "bsearch", "query"),
    ("Q_TRACE_BRANCH", "K10_TRACE_QUERY", "1", 18, "query", "trace_branch", "code_trace"),
    ("INTERP_SUM", "K10_INTERP", "min(n,3)+1", 12, "family", "sum", "formula"),
    ("INTERP_ALT", "K10_INTERP", "min(n,3)+1", 14, "family", "linq_alt", "formula"),
    ("INTERP_DEG1", "K10_INTERP", "2", 16, "family", "interp1", "formula"),
    ("INTERP_DEG2", "K10_INTERP", "3", 16, "family", "interp2", "formula"),
    ("MOBIUS_HAD", "K11_MOBIUS", "4", 16, "family", "mobius", "formula"),
    ("TRUTH_SUM", "K12_TRUTH", "2**n", 12, "family", "sum", "formula"),
]
ATOM_BY_NAME = {s[0]: s for s in ATOM_SPECS}

# Explicit INPUT-REPRESENTATION SHIFT axis: what object is queried/consumed
REPR_TAG = {}
for _n, _fam, _af, _bits, _kind, _pay, _layer in ATOM_SPECS:
    if _layer == "code_trace":
        REPR_TAG[_n] = "REPR_CODE_TRACE"
    elif _fam in ("K3_IDENT",):
        REPR_TAG[_n] = "REPR_QUOTIENT"
    elif _fam in ("K7_GF2",):
        REPR_TAG[_n] = "REPR_COSET_ORBIT"
    elif _fam in ("K6_CARD", "K8_PRODUCT", "K11_MOBIUS"):
        REPR_TAG[_n] = "REPR_WEIGHTED_LIFT"
    elif _fam in ("K10_INTERP", "Q_BOUNDED_LOOP", "K5_ADDCL", "K4_ADDUNIT"):
        REPR_TAG[_n] = "REPR_EQUALITY_PAIR"
    elif _fam in ("Q_BINARY_SEARCH", "K12_TRUTH"):
        REPR_TAG[_n] = "REPR_THRESHOLD_PAIR"
    else:
        REPR_TAG[_n] = "REPR_PLAIN_CNF"


def repr_set(expr):
    if expr[0] == "ATOM":
        return {REPR_TAG[expr[1]]}
    return repr_set(expr[1]) | repr_set(expr[2])


def repr_primary(expr):
    rs = repr_set(expr)
    if "REPR_CODE_TRACE" in rs:
        return "REPR_CODE_TRACE"
    for r in ("REPR_WEIGHTED_LIFT", "REPR_COSET_ORBIT", "REPR_QUOTIENT",
              "REPR_EQUALITY_PAIR", "REPR_THRESHOLD_PAIR", "REPR_PLAIN_CNF"):
        if r in rs:
            return r
    return "REPR_PLAIN_CNF"


def card_specs(n):
    vs = list(range(min(n, 4)))
    out = [(S, k) for S in itertools.combinations(vs, 3) for k in (1, 2, 3)]
    out += [(S, k) for S in itertools.combinations(vs, 4) for k in (2, 3)]
    return out[:12]


def gf2_specs(n):
    return [] if n < 3 else [(0, 1), (1, 0), (0, 2), (n - 1, n - 2)][:4]


def actions_expr(expr, n):
    op = expr[0]
    if op == "ATOM":
        af = ATOM_BY_NAME[expr[1]][2]
        table = {
            "0": 0, "1": 1, "2": 2, "3": 3, "4": 4,
            "2*n": 2 * n, "4*n*(n-1)//2": 4 * (n * (n - 1) // 2),
            "n*(n-1)": n * (n - 1),
            "min(8*n*(n-1)*(n-2)//6, 24)": min(8 * (n * (n - 1) * (n - 2) // 6), 24),
            "len(CARD_SPECS(n))": len(card_specs(n)),
            "len(GF2_SPECS(n))": len(gf2_specs(n)),
            "min(n,3)+1": min(n, 3) + 1, "n+1": n + 1, "2**n": 1 << n,
        }
        return table[af]
    return actions_expr(expr[1], n) + actions_expr(expr[2], n)


def desc_expr(expr):
    if expr[0] == "ATOM":
        return ATOM_BY_NAME[expr[1]][3]
    return 8 + desc_expr(expr[1]) + desc_expr(expr[2])


def size_expr(expr):
    return 1 if expr[0] == "ATOM" else 1 + size_expr(expr[1]) + size_expr(expr[2])


def depth_expr(expr):
    return 1 if expr[0] == "ATOM" else 1 + max(depth_expr(expr[1]), depth_expr(expr[2]))


def fmt_expr(expr):
    return expr[1] if expr[0] == "ATOM" else "(" + fmt_expr(expr[1]) + " " + expr[0] + " " + fmt_expr(expr[2]) + ")"


def uses_code_trace(expr):
    if expr[0] == "ATOM":
        return ATOM_BY_NAME[expr[1]][6] == "code_trace"
    return uses_code_trace(expr[1]) or uses_code_trace(expr[2])


def uses_query_layer(expr):
    if expr[0] == "ATOM":
        return ATOM_BY_NAME[expr[1]][6] == "query"
    return uses_query_layer(expr[1]) or uses_query_layer(expr[2])


def eval_single(name, n, mask):
    spec = ATOM_BY_NAME[name]
    kind, payload = spec[4], spec[5]
    cid = all_clauses(n)[1]
    if kind == "const":
        return {"pow": 1 << n, "half": 1 << (n - 1), "clauses": mask.bit_count(),
                "n": n}.get(payload, payload)
    if kind == "trace":
        return trace_stats(n, mask, payload[0])[payload[1]]
    if kind == "query":
        return {"branch_first": query_branch_first, "branch_nested": query_branch_nested,
                "loop": query_bounded_loop, "bsearch": query_binary_search_min,
                "trace_branch": query_trace_branch}[payload](mask, n)
    if kind == "single":
        if payload[0] == "fix":
            i = n - 1 if payload[1] == "last" else payload[1]
            return int(decider(n, fix_formula(mask, n, i, payload[2], n))[0])
        if payload[0] == "ident":
            return int(decider(n, ident_formula(mask, n, payload[1], payload[2], n))[0])
        if payload[0] == "addunit":
            return int(decider(n, add_clause_formula(mask, n, (2 * payload[1] + payload[2],), n))[0])
        if payload[0] == "prod":
            return int(decider(2 * n, prod_formula(mask, n))[0])
    if kind == "family":
        k = min(n, 3)
        if payload == "sum":
            f = spec[1]
            if f == "K1_FIX1":
                return sum(int(decider(n, fix_formula(mask, n, i, b, n))[0])
                           for i in range(n) for b in (0, 1))
            if f == "K2_FIX2":
                return sum(int(decider(n, fix_formula(fix_formula(mask, n, i, b, n), n, j, c, n))[0])
                           for (i, j) in itertools.combinations(range(n), 2)
                           for b in (0, 1) for c in (0, 1))
            if f == "K3_IDENT":
                return sum(int(decider(n, ident_formula(mask, n, i, j, n))[0])
                           for i in range(n) for j in range(n) if i != j)
            if f == "K4_ADDUNIT":
                return sum(int(decider(n, add_clause_formula(mask, n, (2 * i + b,), n))[0])
                           for i in range(n) for b in (0, 1))
            if f == "K5_ADDCL":
                return sum(int(decider(n, mask | (1 << cid[cl]))[0]) for cl in three_clauses(n)[:24])
            if f == "K6_CARD":
                return sum(int(decider(n + 2, mask | card_ge_gadget(S, kk, n, n + 2))[0])
                           for S, kk in card_specs(n))
            if f == "K7_GF2":
                return sum(int(decider(n + 2, gf2_restrict_formula(mask, n, sp, n + 2))[0])
                           for sp in gf2_specs(n))
            if f == "K10_INTERP":
                return sum(int(decider(n, prefix_exact_formula(mask, n, k, t))[0])
                           for t in range(k + 1))
            if f == "K12_TRUTH":
                tot = 0
                for a in range(1 << n):
                    fm = mask
                    for i in range(n):
                        fm = fix_formula(fm, n, i, (a >> i) & 1, n)
                    tot += int(decider(n, fm)[0])
                return tot
        if payload == "linq_alt":
            return sum(((-1) ** t) * int(decider(n, prefix_exact_formula(mask, n, k, t))[0])
                       for t in range(k + 1))
        if payload in ("interp1", "interp2"):
            d = 1 if payload == "interp1" else 2
            pts = [(t, int(decider(n, prefix_exact_formula(mask, n, k, t))[0]))
                   for t in range(d + 1)]
            target = k + 1
            val = 0
            for i, (ti, yi) in enumerate(pts):
                num, den = 1, 1
                for j, (tj, _) in enumerate(pts):
                    if i != j:
                        num *= target - tj
                        den *= ti - tj
                val += yi * num // den
            return val
        if payload == "mobius":
            vals = [int(decider(n, fix_formula(fix_formula(mask, n, 0, b0, n), n, 1, b1, n))[0])
                    if n >= 2 else int(decider(n, fix_formula(mask, n, 0, b0, n))[0])
                    for b0 in (0, 1) for b1 in (0, 1)]
            return sum(((-1) ** (b0 ^ b1)) * vals[2 * b0 + b1] for b0 in (0, 1) for b1 in (0, 1))
    raise ValueError((name, kind, payload))


def build_ground_vector(cells):
    G = sum(len(c["formulas"]) for c in cells)
    global ALL_WORD, G_TOTAL
    ALL_WORD = (1 << G) - 1
    G_TOTAL = G
    ground_vals = []
    for c in cells:
        ground_vals.extend(cnt for _, cnt in c["formulas"])
    gw = [0] * L
    p = 0
    for cnt in ground_vals:
        for k in range(L):
            if (cnt >> k) & 1:
                gw[k] |= 1 << p
        p += 1
    ground_bs = tuple(gw)
    atom_vecs = {}
    for name in ATOM_BY_NAME:
        check_wall()
        words = [0] * L
        p = 0
        for c in cells:
            n = c["n"]
            for mask, _ in c["formulas"]:
                v = eval_single(name, n, mask)
                if not (-(1 << (L - 1)) <= v < (1 << (L - 1))):
                    raise ValueError("atom out of signed bit-slice range: " + name)
                for k in range(L):
                    if (v >> k) & 1:
                        words[k] |= 1 << p
                p += 1
        atom_vecs[name] = tuple(words)
    return {"G": G, "ground_vals": ground_vals, "ground_bs": ground_bs, "atom_vecs": atom_vecs}


def compose_vec(op, x, y):
    return {"ADD": bs_add, "SUB": bs_sub, "MUL": bs_mul}[op](x, y)


def eval_ast(expr, atom_vecs):
    if expr[0] == "ATOM":
        return atom_vecs[expr[1]]
    return compose_vec(expr[0], eval_ast(expr[1], atom_vecs), eval_ast(expr[2], atom_vecs))


# ---------------------------------------------------------------------------
# Stratified hold-out families (deterministic SplitMix64 generation)
# ---------------------------------------------------------------------------
def splitmix64(seed):
    x = seed & 0xFFFFFFFFFFFFFFFF
    while True:
        x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = x
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        yield z ^ (z >> 31)


def stratified_cell(n):
    rng = splitmix64(int(BUDGET["B3_stratified_holdout"]["seed_splitmix64"]) + 1000 * n)
    tc = three_clauses(n)
    cid = all_clauses(n)[1]
    K = BUDGET["B3_stratified_holdout"]["formulas_per_random_family_per_n"]
    target = round(4.267 * n)
    items = []

    def add(fam, mask):
        items.append((fam, mask, decider(n, mask)[1]))

    # RAND_THRESHOLD: deterministic near-threshold random 3-CNFs
    pool = list(tc)
    for _ in range(K):
        # Fisher-Yates using declared SplitMix64 stream
        pool = list(tc)
        for j in range(len(pool) - 1, 0, -1):
            k = next(rng) % (j + 1)
            pool[j], pool[k] = pool[k], pool[j]
        m = 0
        for cl in pool[:min(target, len(pool))]:
            m |= 1 << cid[cl]
        add("RAND_THRESHOLD", m)

    # TRIBES_LIKE: blocking triples in two disjoint variable blocks
    b1 = list(range(min(3, n)))
    b2 = list(range(3, min(6, n))) if n >= 6 else []
    for _ in range(K):
        m = 0
        for vs in itertools.combinations(b1, 3):
            m |= 1 << cid[tuple(sorted(2 * v + 1 for v in vs))]
        for vs in itertools.combinations(b2, 3):
            m |= 1 << cid[tuple(sorted(2 * v for v in vs))]
        for _e in range(next(rng) % 4):
            cl = pool[next(rng) % len(pool)]
            m |= 1 << cid[cl]
        add("TRIBES_LIKE", m)

    # PLANTED: planted assignment, clauses satisfied by it
    for _ in range(K):
        star = next(rng) & ((1 << n) - 1)
        m, used = 0, 0
        for cl in pool:
            if used >= target:
                break
            sat_by_star = any(((star >> (lit >> 1)) & 1) == (1 - (lit & 1)) for lit in cl)
            if sat_by_star:
                m |= 1 << cid[cl]
                used += 1
        add("PLANTED", m)

    # READ_TWICE: sliding windows of 3 vars with step 2, each var in <= 2 clauses
    for _ in range(K):
        m = 0
        for start in range(0, n - 2, 2):
            cl = tuple(sorted(2 * (start + j) + ((next(rng) >> j) & 1) for j in range(3)))
            m |= 1 << cid[cl]
        add("READ_TWICE", m)

    # MAJORITY_HALF / PLUS / MINUS: strict-majority boundary probes from
    # exhaustive lex-first-10 clause subsets, target 2^(n-1) + delta
    for delta, name in ((-1, "MAJORITY_MINUS"), (0, "MAJORITY_HALF"), (1, "MAJORITY_PLUS")):
        tgt = (1 << (n - 1)) + delta
        chosen10 = tc[:10]
        idx = [cid[cl] for cl in chosen10]
        best, best_err = None, None
        for bits in range(1 << len(idx)):
            m, b, k = 0, bits, 0
            while b:
                if b & 1:
                    m |= 1 << idx[k]
                b >>= 1
                k += 1
            cnt = decider(n, m)[1]
            err = abs(cnt - tgt)
            if err == 0:
                best, best_err = (m, cnt, True), 0
                break
            if best_err is None or err < best_err:
                best, best_err = (m, cnt, False), err
        items.append((name, best[0], best[1]))
    return {"n": n, "window": "stratified", "items": items,
            "majority_target_reached": {"MAJORITY_MINUS": (1 << (n - 1)) - 1,
                                        "MAJORITY_HALF": 1 << (n - 1),
                                        "MAJORITY_PLUS": (1 << (n - 1)) + 1}}


# ---------------------------------------------------------------------------
# General bottom-up enumerative synthesis with semantic deduplication
# ---------------------------------------------------------------------------
def synthesize(train_cells):
    tv = build_ground_vector(train_cells)
    G, ground_bs = tv["G"], tv["ground_bs"]
    ground_vals = tv["ground_vals"]
    by_behavior = {}       # hash -> list of (vec, representative expr)
    class_size = {}        # hash -> number of composed programs with this exact behavior
    best_rep = {}          # hash -> shortest-by-description-bits representative
    all_exact = []
    stats = {"composed": 0, "deduped": 0, "hash_collisions": 0, "exact_on_train": 0}

    def rep_key(e):
        return (desc_expr(e), actions_expr(e, 5), size_expr(e), depth_expr(e), fmt_expr(e))

    def exactness(vec):
        preds = bs_decode(vec, G)
        return (sum(1 for p, g in zip(preds, ground_vals) if p == g),
                max(abs(p - g) for p, g in zip(preds, ground_vals)))

    def insert(e, vec):
        stats["composed"] += 1
        h = hash(vec)
        if h in by_behavior:
            for old_vec, old_e in by_behavior[h]:
                if old_vec == vec:
                    stats["deduped"] += 1
                    class_size[h] += 1
                    if rep_key(e) < rep_key(best_rep[h]):
                        best_rep[h] = e
                        for i, (v2, e2) in enumerate(by_behavior[h]):
                            if e2 == old_e:
                                by_behavior[h][i] = (vec, e)
                                break
                    return
            stats["hash_collisions"] += 1
        by_behavior[h] = [(vec, e)]
        class_size[h] = 1
        best_rep[h] = e
        if vec == ground_bs:
            all_exact.append(e)
            stats["exact_on_train"] += 1

    cap = BUDGET["B4_synthesis_caps"]["max_beam_per_size"]
    max_size = BUDGET["B4_synthesis_caps"]["max_program_size_nodes"]
    max_actions = BUDGET["B4_synthesis_caps"]["max_actions_per_formula"]
    max_depth = BUDGET["B4_synthesis_caps"]["max_depth"]
    max_cand = BUDGET["B4_synthesis_caps"]["max_candidates_composed"]

    layers = [[] for _ in range(max_size + 1)]
    for name in ATOM_BY_NAME:
        e = ("ATOM", name)
        v = tv["atom_vecs"][name]
        insert(e, v)
        layers[1].append((e, v))
    if len(layers[1]) > cap:
        layers[1] = sorted(layers[1], key=lambda ev: rep_key(ev[0]))[:cap]

    for size in range(2, max_size + 1):
        check_wall()
        pool = [ev for s in range(1, size) for ev in layers[s]]
        new_layer = []
        for i, (e1, v1) in enumerate(pool):
            for j, (e2, v2) in enumerate(pool):
                if i > j:
                    continue
                for op in ("ADD", "SUB", "MUL"):
                    if stats["composed"] >= max_cand:
                        break
                    e = (op, e1, e2)
                    if size_expr(e) > size or depth_expr(e) > max_depth:
                        continue
                    if max(actions_expr(e, 3), actions_expr(e, 5)) > max_actions:
                        continue
                    vec = compose_vec(op, v1, v2)
                    insert(e, vec)
                    new_layer.append((e, vec))
            if stats["composed"] >= max_cand:
                break
        if len(new_layer) > cap:
            # beam key is O(1): never decode behavior vectors inside the inner loop
            new_layer = sorted(new_layer, key=lambda ev: rep_key(ev[0]))[:cap]
        layers[size] = new_layer
    reps = [(best_rep[h], class_size[h], exactness(by_behavior[h][0][0]))
            for h in best_rep]
    return tv, reps, all_exact, stats


def pareto_front(reps, cap):
    """Exactness axis = exact formula count (maximize) and max additive error
    (minimize), with query-layer actions [actions] and description [bits] kept
    strictly separate; never summed."""
    objs = [(a, err, actions_expr(e, 5), desc_expr(e), size_expr(e), e, cls)
            for e, cls, (a, err) in reps]
    front = []
    for x in objs:
        dominated = False
        for y in objs:
            if y[5] is x[5]:
                continue
            if (y[0] >= x[0] and y[1] <= x[1] and y[2] <= x[2] and y[3] <= x[3]
                    and y[4] <= x[4] and (y[0] > x[0] or y[1] < x[1] or y[2] < x[2]
                                          or y[3] < x[3] or y[4] < x[4])):
                dominated = True
                break
        if not dominated:
            front.append(x)
    return sorted(front, key=lambda t: (-t[0], t[1], t[2], t[3], t[4], fmt_expr(t[5])))[:cap]


def build_bundle(cells):
    """Precompute ground + all atom behavior vectors once for a test population."""
    return build_ground_vector(cells)


def mask_to_clauses(n, mask):
    clauses = all_clauses(n)[0]
    return [list(clauses[i]) for i in mask_bits(mask)]


def test_candidate(expr, exhaustive_cells, strat_cells, exh_bundle, strat_bundle):
    """Per-formula hold-out test on exhaustive windows and stratified families.
    Cells whose D-call action count exceeds the fixed cap are REFUSED, not run ([A])."""
    exact_formulas, total_formulas = 0, 0
    max_err = 0
    wrong = []
    wrong_by_n = defaultdict(int)
    refused_n = set()
    witnesses = {"error_witness": None, "collision_pair": None}
    pos = 0
    cap = BUDGET["B4_synthesis_caps"]["max_actions_per_formula"]
    for cell in exhaustive_cells:
        preds = exh_bundle["preds"][pos:pos + len(cell["formulas"])]
        pos += len(cell["formulas"])
        if actions_expr(expr, cell["n"]) > cap:
            refused_n.add(cell["n"])
            continue
        by_pred = defaultdict(list)
        for idx, (p, g) in enumerate(zip(preds, [g for _, g in cell["formulas"]])):
            total_formulas += 1
            if p == g:
                exact_formulas += 1
            else:
                wrong_by_n[cell["n"]] += 1
                max_err = max(max_err, abs(p - g))
                if witnesses["error_witness"] is None:
                    witnesses["error_witness"] = {
                        "cell": "n%d_%s" % (cell["n"], cell["window"]),
                        "formula_index": idx, "pred": p, "exact": g, "additive_error": p - g}
            by_pred[p].append((idx, g))
        if witnesses["collision_pair"] is None:
            for p, items in by_pred.items():
                gs = sorted({g for _, g in items})
                if len(gs) >= 2:
                    i1 = next(i for i, g in items if g == gs[0])
                    i2 = next(i for i, g in items if g == gs[1])
                    witnesses["collision_pair"] = {
                        "cell": "n%d_%s" % (cell["n"], cell["window"]), "pred_equal": p,
                        "phi": {"index": i1, "exact": gs[0], "clauses": mask_to_clauses(cell["n"], cell["formulas"][i1][0])},
                        "psi": {"index": i2, "exact": gs[1], "clauses": mask_to_clauses(cell["n"], cell["formulas"][i2][0])}}
                    break
    # per-formula stratified hold-out results
    per_formula = []
    for idx, (p, g) in enumerate(zip(strat_bundle["preds"], strat_bundle["ground_vals"])):
        meta = strat_bundle["meta"][idx]
        n, fam = meta["n"], meta["family"]
        if actions_expr(expr, n) > cap:
            refused_n.add(n)
            per_formula.append({"n": n, "family": fam, "index": meta["index"],
                                "pred": None, "exact": g, "exact_match": None, "budget_refused": True})
            continue
        ok = (p == g)
        total_formulas += 1
        if ok:
            exact_formulas += 1
        else:
            wrong_by_n[n] += 1
            max_err = max(max_err, abs(p - g))
            wrong.append({"n": n, "family": fam, "index": meta["index"],
                          "pred": p, "exact": g, "additive_error": p - g})
        per_formula.append({"n": n, "family": fam, "index": meta["index"],
                            "pred": p, "exact": g, "exact_match": ok})
    return {"exact_formulas": exact_formulas, "total_formulas": total_formulas,
            "max_abs_additive_error": max_err, "wrong_count": sum(wrong_by_n.values()),
            "wrong_by_n": {str(k): wrong_by_n[k] for k in sorted(wrong_by_n)},
            "refused_n": sorted(refused_n), "first_wrong": wrong[0] if wrong else None,
            "witnesses": witnesses, "stratified_per_formula": per_formula}


def main():
    t0 = time.perf_counter()
    train_cells = [ground_cell(n, "lex_first_10_three_clauses") for n in BUDGET["B1_train_ground"]["n"]]
    tv, reps, exact_exprs, stats = synthesize(train_cells)
    cap = BUDGET["B4_synthesis_caps"]["max_pareto_classes"]
    front = pareto_front(reps, cap)
    exact_train_reps = [(e, cls, ex) for e, cls, ex in reps if ex[1] == 0]
    exact_train_front = pareto_front(exact_train_reps, cap)

    exhaustive_cells = [ground_cell(n, win)
                        for n in BUDGET["B2_heldout_exhaustive_windows"]["n"]
                        for win in BUDGET["B2_heldout_exhaustive_windows"]["windows"]]
    strat_cells = [stratified_cell(n) for n in BUDGET["B3_stratified_holdout"]["n"]]
    # attach exact ground to exhaustive n=3,4,5 too for per-formula hold-out coverage
    early_cells = [ground_cell(n, "lex_10_to_19_three_clauses")
                   for n in (3, 4, 5) if len(three_clauses(n)) >= 20]
    all_exh = early_cells + exhaustive_cells
    exh_bundle = build_bundle(all_exh)
    strat_bundle = build_bundle([{"n": sc["n"], "window": "stratified", "formulas":
                                  [(mask, cnt) for _, mask, cnt in sc["items"]]}
                                 for sc in strat_cells])
    strat_bundle["meta"] = [{"n": sc["n"], "family": fam, "index": idx}
                            for sc in strat_cells for idx, (fam, _, _) in enumerate(sc["items"])]

    def full_test(expr):
        exh_bundle["preds"] = bs_decode(eval_ast(expr, exh_bundle["atom_vecs"]), exh_bundle["G"])
        strat_bundle["preds"] = bs_decode(eval_ast(expr, strat_bundle["atom_vecs"]), strat_bundle["G"])
        check_wall()
        res = test_candidate(expr, all_exh, strat_cells, exh_bundle, strat_bundle)
        res["actions_by_n"] = {str(n): actions_expr(expr, n) for n in range(3, 9)}
        res["desc_bits"] = desc_expr(expr)
        res["size"] = size_expr(expr)
        res["depth"] = depth_expr(expr)
        res["uses_query_layer"] = uses_query_layer(expr)
        res["uses_code_trace"] = uses_code_trace(expr)
        res["relativizing"] = not uses_code_trace(expr)
        return res

    front_out = []
    for a, err, a5, bits, sz, e, cls in front:
        row = {"expr": fmt_expr(e), "ast": list(e), "class_size": cls,
               "train_exact_formulas": a, "train_max_abs_error": err,
               "query_actions_n5": a5, "desc_bits": bits, "size": sz}
        row.update(full_test(e))
        fail_n = next((n for n in range(3, 9)
                       if row["wrong_by_n"].get(str(n), 0) > 0 or n in row["refused_n"]), None)
        row["first_failing_n"] = fail_n
        front_out.append(row)
    exact_front_out = []
    for a, err, a5, bits, sz, e, cls in exact_train_front:
        row = {"expr": fmt_expr(e), "ast": list(e), "class_size": cls,
               "train_exact_formulas": a, "train_max_abs_error": err,
               "query_actions_n5": a5, "desc_bits": bits, "size": sz}
        row.update(full_test(e))
        # exact first failing n: least n with a per-formula failure or cap exceed
        fail_n = None
        for n in range(3, 9):
            cap_exceeded = actions_expr(e, n) > BUDGET["B4_synthesis_caps"]["max_actions_per_formula"]
            if row["wrong_by_n"].get(str(n), 0) > 0 or cap_exceeded:
                fail_n = n
                break
        row["first_failing_n"] = fail_n
        exact_front_out.append(row)

    # INPUT-REPRESENTATION SHIFT axis: best program per representation on stratified hold-out
    cap = BUDGET["B4_synthesis_caps"]["max_actions_per_formula"]
    by_repr = {}
    for e, cls, (a, err) in sorted(reps, key=lambda t: (-t[2][0], t[2][1], desc_expr(t[0]), actions_expr(t[0], 5)))[:300]:
        check_wall()
        strat_bundle["preds"] = bs_decode(eval_ast(e, strat_bundle["atom_vecs"]), strat_bundle["G"])
        pairs = [(p, g) for (p, g), m in zip(zip(strat_bundle["preds"], strat_bundle["ground_vals"]), strat_bundle["meta"])
                 if actions_expr(e, m["n"]) <= cap]
        ex = sum(1 for p, g in pairs if p == g)
        me = max((abs(p - g) for p, g in pairs), default=0)
        r = repr_primary(e)
        key = (-ex, me, actions_expr(e, 5), desc_expr(e), fmt_expr(e))
        if r not in by_repr or key < by_repr[r][0]:
            first_bad = next((strat_bundle["meta"][i] | {"pred": p, "exact": g, "additive_error": p - g}
                              for i, (p, g) in enumerate(zip(strat_bundle["preds"], strat_bundle["ground_vals"]))
                              if actions_expr(e, strat_bundle["meta"][i]["n"]) <= cap and p != g), None)
            by_repr[r] = (key, {"representation": r, "expr": fmt_expr(e),
                                "class_size": cls, "query_actions_n5": actions_expr(e, 5),
                                "desc_bits": desc_expr(e), "train_exact_formulas": a,
                                "train_max_abs_error": err,
                                "stratified_exact_formulas": ex,
                                "stratified_total": strat_bundle["G"],
                                "stratified_max_abs_error": me,
                                "first_failing_term": first_bad,
                                "relativizing": not uses_code_trace(e),
                                "shadow_ceiling": BUDGET["B14_input_representation_axis"]["shadow_ceiling"]})

    # same axis restricted to poly-bar programs (q1(5)=72 actions) without TRUTH_SUM
    by_repr_poly = {}
    q1_n5 = 8 * 5 + 32
    for e, cls, (a, err) in sorted(reps, key=lambda t: (-t[2][0], t[2][1], desc_expr(t[0]), actions_expr(t[0], 5))):
        if actions_expr(e, 5) > q1_n5 or "TRUTH_SUM" in fmt_expr(e):
            continue
        r = repr_primary(e)
        if r in by_repr_poly:
            continue
        check_wall()
        strat_bundle["preds"] = bs_decode(eval_ast(e, strat_bundle["atom_vecs"]), strat_bundle["G"])
        pairs = [(p, g) for (p, g), m in zip(zip(strat_bundle["preds"], strat_bundle["ground_vals"]), strat_bundle["meta"])
                 if actions_expr(e, m["n"]) <= cap]
        ex = sum(1 for p, g in pairs if p == g)
        me = max((abs(p - g) for p, g in pairs), default=0)
        first_bad = next((strat_bundle["meta"][i] | {"pred": p, "exact": g, "additive_error": p - g}
                          for i, (p, g) in enumerate(zip(strat_bundle["preds"], strat_bundle["ground_vals"]))
                          if actions_expr(e, strat_bundle["meta"][i]["n"]) <= cap and p != g), None)
        by_repr_poly[r] = {"representation": r, "expr": fmt_expr(e), "class_size": cls,
                           "query_actions_n5": actions_expr(e, 5), "desc_bits": desc_expr(e),
                           "train_exact_formulas": a, "train_max_abs_error": err,
                           "stratified_exact_formulas": ex, "stratified_total": len(pairs),
                           "stratified_max_abs_error": me, "first_failing_term": first_bad,
                           "relativizing": not uses_code_trace(e),
                           "shadow_ceiling": BUDGET["B14_input_representation_axis"]["shadow_ceiling"]}

    elapsed = time.perf_counter() - t0
    out = {
        "BUDGET": BUDGET,
        "DSL_EXTENSIONS": DSL_EXTENSIONS,
        "status": "OK",
        "wall_time_s": round(elapsed, 6),
        "cache_entries": len(D_CACHE),
        "train": {
            "G": tv["G"], "distinct_counts": sorted(set(tv["ground_vals"])),
            "ground_histogram": {str(k): tv["ground_vals"].count(k) for k in sorted(set(tv["ground_vals"]))},
            "atom_count": len(ATOM_BY_NAME),
            "synthesis_stats": stats,
            "distinct_behavior_classes": len(reps),
            "exact_on_train_classes": len(exact_train_reps),
            "exact_on_train_programs": stats["exact_on_train"],
            "pareto_front_size": len(front),
            "representative_sample": [
                {"expr": fmt_expr(e), "class_size": cls, "desc_bits": desc_expr(e),
                 "query_actions_n5": actions_expr(e, 5), "exact_formulas": a, "max_abs_error": err}
                for e, cls, (a, err) in sorted(reps, key=lambda t: (-t[2][0], t[2][1], t[1]))[:12]],
            "atom_diagnostics": {name: {"distinct_outputs": len(set(bs_decode(vec, tv["G"]))),
                                        "exact_formulas": sum(1 for p, g in zip(bs_decode(vec, tv["G"]), tv["ground_vals"]) if p == g),
                                        "max_abs_error": max(abs(p - g) for p, g in zip(bs_decode(vec, tv["G"]), tv["ground_vals"]))}
                                 for name, vec in tv["atom_vecs"].items()},
        },
        "pareto_front": front_out,
        "exact_train_front": exact_front_out,
        "input_representation_axis": {r: by_repr[r][1] for r in sorted(by_repr)},
        "input_representation_axis_polybar": {r: by_repr_poly[r] for r in sorted(by_repr_poly)},
        "stratified_target_reached": {str(n): stratified_cell(n)["majority_target_reached"]
                                      for n in BUDGET["B3_stratified_holdout"]["n"]},
        "no_receipt_no_claim": "records-only; 0 Lean edits; candidate schemas SURVIVING n<=8 only; "
                               "no P=NP/P!=NP claim; no implication for #P not subset FP",
    }
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "pysearch_62_results.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    print(json.dumps({
        "status": out["status"], "wall_time_s": out["wall_time_s"],
        "train_G": tv["G"], "composed": stats["composed"], "deduped": stats["deduped"],
        "distinct_behavior_classes": len(reps), "exact_on_train_classes": len(exact_train_reps),
        "pareto_front_size": len(front), "cache_entries": len(D_CACHE),
        "first_fails": [r["first_failing_n"] for r in exact_front_out[:10]],
        "surviving_n8": sum(1 for r in exact_front_out if r["first_failing_n"] is None),
    }, indent=1))
    return out


if __name__ == "__main__":
    main()
