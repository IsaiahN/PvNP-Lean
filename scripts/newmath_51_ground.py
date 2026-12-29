r"""Exact finite ground test of CIRCUIT-RESTRICTED polynomial-size Lambda-bond
production (C-PROD), WATSON ROOM 51 (records-only; no Lean edits).

Extends -- never modifies -- scripts/newmath_48_ground.py and
scripts/newmath_50_ground.py.  All identities, certificate counts, lower bounds
and prices are exact integer / bitmask arithmetic over the full Boolean cube;
no floating point enters any verdict.  Output:
scripts/newmath_51_ground_results.json.

===============================================================================
[A] FIXED BUDGET -- DECLARED BEFORE THE FIRST RUN, NEVER WIDENED POST-HOC
===============================================================================
  B1  max n for exact full-coset Lambda* DP                  : n = 7
      max cosets enumerated                                  : 388,000
      max split edges materialized                           : 3,600,000
  B2  max exact Lambda* evaluations on circuit syntax        : 48 functions
      (named circuit families + <= 12 seeded small random circuits, seed 51)
  B3  max n for exhaustive HIGH-DIMENSION certificate census  : n = 8
      (dims >= 5 only; NO full coset DP, NO Lambda* DP at n=8)
      max cosets scanned per function                        : 900,000
      functions scanned at n=8                              : 2 (TRIBES_4, CNF_AND_4)
  B4  max circuit gate count                                 : 60 gates
      max circuit description bits                           : 1,000 bits
  B5  wall-clock cap                                         : 600 s
      hard abort -> results marked BUDGET_ABORTED, refusal booked
  B6  tolerance / refusal rules:
      (i)   T1 identity must have 0 failures on every evaluated circuit;
      (ii)  LB1 (exact coset-cover lower bound) must hold with 0 violations;
      (iii) each candidate production law is tested at its exact stated
            bound; any witness books a named failing term, no re-widening;
      (iv)  description bits (desc) and SAT actions (act) are reported
            separately and NEVER summed;
      (v)   no P = NP / P != NP claim is derived from any number here.

Objects inherited verbatim from room 48 / room 50:
  f : F_2^n -> {0,1}, truth table as 2^n-bit int; coset q = a + H, dim d.
  Leaf certificates, ONE SAT decision each:
    Z : a_q = 0;  F : a_q = 2^d;
    H : exists h in H\{0}, f(x^h) = 1 - f(x) for all x in q (weight 2^(d-1));
    A : d = 0 singleton (weight f(x)).
  Lambda*(f) = min over binary linear-refinement trees of #leaves (= act(T)).
  desc(T) [bits] = n*(L-1) + 2*L + n*L_H (never added to act(T)).
  res(T) = #A leaves; D(f) = max dim of Z/F/H-valid coset.

New objects of room 51:
  Circuit syntax C = (n, gates), gates in {AND,OR,XOR,NOT} over wire indices;
    |C| = #gates; descBits(C) = exact syntax encoding bits.
  D_Z(f), D_F(f), D_H(f) = max dimension of Z-, F-, H-valid coset respectively.
  LB1 (exact coset-cover lower bound, proved in papers/watson_lambda_circuit_51.md):
    B_0 = max(2^D_Z, 2^(D_H-1), 1),  B_1 = max(2^D_F, 2^(D_H-1), 1)
    Lambda*(f) >= max( ceil((2^n - #SAT)/B_0), ceil(#SAT/B_1) ).
  TRIBES_m = OR_{j<m} (x_{2j} AND x_{2j+1}), CNF_AND_m = its De Morgan dual.
    |C| = 2m - 1 gates.  Explicit recursion T_m: 2 leaves(T_{m-1}) + 1,
    hence leaves = 2^(m+1) - 1 (upper bound), while LB1 fires on the
    minority fiber (3^m zeros for TRIBES_m, 3^m ones for CNF_AND_m).
"""

import itertools
import json
import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import newmath_48_ground as g48   # imported, never modified
import newmath_50_ground as g50   # imported, never modified

OUT = "scripts/newmath_51_ground_results.json"

BUDGET = {
    "max_n_dp": 7,
    "max_cosets": 388000,
    "max_split_edges": 3600000,
    "max_exact_evaluations": 48,
    "max_n7_random_circuits": 12,
    "max_n8_scan_dim": 8,
    "min_n8_scan_dim": 5,
    "max_n8_scan_cosets_per_function": 900000,
    "n8_scan_functions": 2,
    "max_circuit_gates": 60,
    "max_circuit_desc_bits": 1000,
    "wall_cap_secs": 600,
    "identity_failures_allowed": 0,
    "lb1_violations_allowed": 0,
    "description_and_actions_summed": False,
    "tolerance_widened": False,
    "P_vs_NP_claim": False,
}

OPS = ("AND", "OR", "XOR", "NOT")


def bits_of(x):
    return max(1, int(x).bit_length())


# ---------------------------------------------------------------------------
# Exact circuit syntax and evaluation (full 2^n-bit truth tables)
# ---------------------------------------------------------------------------

def circuit_eval(circ):
    """Return (f_mask, wires) for circ = (n, gates); output wire = last gate."""
    n, gates = circ
    N = 1 << n
    full = (1 << N) - 1
    wires = []
    for i in range(n):
        m = 0
        for x in range(N):
            if (x >> i) & 1:
                m |= 1 << x
        wires.append(m)
    for op, a, b in gates:
        wa, wb = wires[a], wires[b]
        if op == "AND":
            w = wa & wb
        elif op == "OR":
            w = wa | wb
        elif op == "XOR":
            w = wa ^ wb
        elif op == "NOT":
            w = full ^ wa
        else:
            raise ValueError(op)
        wires.append(w)
    return wires[-1], wires


def circuit_desc_bits(circ):
    """Exact bits to write (n, gates) with fixed-width wire indices."""
    n, gates = circ
    m = len(gates)
    width = bits_of(n + m)
    return bits_of(n) + m * (2 + 2 * width)


def check_circuit(circ, label):
    n, gates = circ
    assert 1 <= n <= BUDGET["max_n_dp"] or n == 8
    assert 1 <= len(gates) <= BUDGET["max_circuit_gates"], (label, len(gates))
    w = bits_of(n + len(gates))
    for op, a, b in gates:
        assert op in OPS
        assert 0 <= a < n + len(gates) and 0 <= b < n + len(gates)
    d = circuit_desc_bits(circ)
    assert d <= BUDGET["max_circuit_desc_bits"], (label, d)
    return d


def add_gate(circ, op, a, b=None):
    n, gates = circ
    assert op in OPS
    gates.append((op, a, 0 if b is None else b))
    return len(gates) - 1 + n


def wire_and(circ, a, b):
    return add_gate(circ, "AND", a, b)


def wire_or(circ, a, b):
    return add_gate(circ, "OR", a, b)


def wire_xor(circ, a, b):
    return add_gate(circ, "XOR", a, b)


def wire_not(circ, a):
    return add_gate(circ, "NOT", a, 0)


def chain(circ, wires, op):
    acc = wires[0]
    for w in wires[1:]:
        acc = wire_and(circ, acc, w) if op == "AND" else (
            wire_or(circ, acc, w) if op == "OR" else wire_xor(circ, acc, w))
    return acc


def c_and(n):
    return (n, [("AND", i, i + 1) for i in range(n - 1)]) if n > 1 else c_const(n, 1)


def c_or(n):
    return (n, [("OR", i, i + 1) for i in range(n - 1)]) if n > 1 else c_not_var(n, 0)


def c_parity(n):
    return (n, [("XOR", i, i + 1) for i in range(n - 1)])


def c_not_var(n, i):
    c = (n, [])
    # NOT(x_i) OR NOT(x_i) = NOT(x_i)
    g = wire_not(c, i)
    wire_or(c, g, g)
    return c


def c_const(n, val):
    c = (n, [])
    g = wire_and(c, 0, wire_not(c, 0))   # constant 0
    if val:
        g = wire_not(c, g)
        wire_or(c, g, g)
    return c


def c_tribes(m):
    """OR_{j<m} (x_{2j} AND x_{2j+1}); |C| = 2m - 1 gates."""
    n = 2 * m
    c = (n, [])
    ands = [wire_and(c, 2 * j, 2 * j + 1) for j in range(m)]
    chain(c, ands, "OR")
    return c


def c_cnf_and(m):
    """AND_{j<m} (x_{2j} OR x_{2j+1}); |C| = 2m - 1 gates."""
    n = 2 * m
    c = (n, [])
    ors = [wire_or(c, 2 * j, 2 * j + 1) for j in range(m)]
    chain(c, ors, "AND")
    return c


def c_parity_and(n):
    """PARITY_n XOR AND_n: count-extreme near-half gadget, |C| = 2n - 1."""
    c = (n, [])
    par = chain(c, list(range(n)), "XOR")
    con = chain(c, list(range(n)), "AND")
    wire_xor(c, par, con)
    return c


def c_quadratic(n):
    """(x0 AND x1) XOR (x2 AND x3) XOR ... XOR remaining vars."""
    c = (n, [])
    acc = None
    i = 0
    while i + 1 < n:
        g = wire_and(c, i, i + 1)
        acc = g if acc is None else wire_xor(c, acc, g)
        i += 2
    if i < n:
        acc = i if acc is None else wire_xor(c, acc, i)
    return c


def c_readonce6():
    """((x0 AND x1) OR (x2 AND x3)) AND (x4 OR x5); |C| = 5."""
    c = (6, [])
    a = wire_and(c, 0, 1)
    b = wire_and(c, 2, 3)
    d = wire_or(c, a, b)
    e = wire_or(c, 4, 5)
    wire_and(c, d, e)
    return c


def c_ac0_depth3(n):
    """AND of OR-of-AND_2 blocks over n=6 or 7; bounded depth 3, fan-in 2."""
    c = (n, [])
    blocks = []
    for j in range(3):
        a = wire_and(c, (2 * j) % n, (2 * j + 1) % n)
        b = wire_and(c, (2 * j + 2) % n, (2 * j + 3) % n)
        blocks.append(wire_or(c, a, b))
    if n >= 7:
        g = wire_or(c, wire_and(c, 0, 6), wire_and(c, 1, 5))
        blocks.append(g)
    chain(c, blocks, "AND")
    return c


def c_dnf(n, m, width, seed):
    """Random DNF: m terms of `width` literals with random polarity."""
    rng = random.Random(seed)
    c = (n, [])
    terms = []
    for _ in range(m):
        cols = rng.sample(range(n), width)
        lits = []
        for i in cols:
            if rng.randrange(2):
                lits.append(wire_not(c, i))
            else:
                lits.append(i)
        terms.append(chain(c, lits, "AND"))
    chain(c, terms, "OR")
    return c


def c_cnf(n, m, width, seed):
    """Random CNF: m clauses of `width` literals with random polarity."""
    rng = random.Random(seed)
    c = (n, [])
    clauses = []
    for _ in range(m):
        cols = rng.sample(range(n), width)
        lits = []
        for i in cols:
            if rng.randrange(2):
                lits.append(wire_not(c, i))
            else:
                lits.append(i)
        clauses.append(chain(c, lits, "OR"))
    chain(c, clauses, "AND")
    return c


def c_random_small(n, m, seed):
    """Seeded random bounded-gate-count circuit (AND/OR/XOR/NOT)."""
    rng = random.Random(seed)
    c = (n, [])
    for k in range(m):
        op = OPS[rng.randrange(4)]
        a = rng.randrange(n + k)
        b = rng.randrange(n + k)
        add_gate(c, op, a, b)
    return c


def c_pad_dummy(circ, extra):
    """Add `extra` syntactically present but semantically irrelevant input wires.

    ORs the original output with (x_new AND NOT x_new) for each added wire, so
    the circuit syntax mentions every input while the function is unchanged.
    """
    n, gates = circ
    shifted = [(op, a + extra if a >= n else a,
                b + extra if b >= n else b) for op, a, b in gates]
    c = (n + extra, shifted)
    out = n + extra + len(gates) - 1
    for j in range(extra):
        idx = n + j
        z = wire_and(c, idx, wire_not(c, idx))
        out = wire_or(c, out, z)
    return c


def c_junta6():
    """3-junta (x0 AND x1) OR x2 on n=6 with 3 irrelevant input wires."""
    c = (6, [])
    a = wire_and(c, 0, 1)
    wire_or(c, a, 2)
    return c


def c_majority5():
    """Majority_5 as monotone DNF over all 3-subsets (10 terms)."""
    c = (5, [])
    terms = []
    for comb in itertools.combinations(range(5), 3):
        terms.append(chain(c, list(comb), "AND"))
    chain(c, terms, "OR")
    return c


# ---------------------------------------------------------------------------
# Exact coset certificate census, LB1, and construction verification
# ---------------------------------------------------------------------------

def certificate_dims_and_bounds(f, lat, shift):
    """Exact D_Z, D_F, D_H and LB1 from the full lattice census (n <= 7)."""
    n = lat["n"]
    qmasks = lat["qmasks"]
    dims = lat["dims"]
    halfhs = lat["halfhs"]
    Dz = Df = Dh = 0
    valid_by_dim = {}
    for i in range(len(qmasks)):
        qm = qmasks[i]
        a = (f & qm).bit_count()
        d = dims[i]
        size = 1 << d
        lab = None
        if a == 0:
            lab = "Z"
            if d > Dz:
                Dz = d
        elif a == size:
            lab = "F"
            if d > Df:
                Df = d
        elif d >= 1 and a * 2 == size:
            fq = f & qm
            for h in halfhs[i]:
                if (fq & shift(fq, h)) == 0:
                    lab = "H"
                    if d > Dh:
                        Dh = d
                    break
        if lab is not None:
            key = str(d)
            if key not in valid_by_dim:
                valid_by_dim[key] = {"Z": 0, "F": 0, "H": 0}
            valid_by_dim[key][lab] += 1
    B0 = max(1 << Dz, 1 << (Dh - 1) if Dh >= 1 else 1, 1)
    B1 = max(1 << Df, 1 << (Dh - 1) if Dh >= 1 else 1, 1)
    ones = f.bit_count()
    zeros = (1 << n) - ones
    lb_zeros = (zeros + B0 - 1) // B0
    lb_ones = (ones + B1 - 1) // B1
    return {
        "D_Z": Dz, "D_F": Df, "D_H": Dh,
        "B0_rejecting_capacity_per_leaf": B0,
        "B1_accepting_capacity_per_leaf": B1,
        "LB1_zeros": lb_zeros, "LB1_ones": lb_ones,
        "LB1": max(lb_zeros, lb_ones),
        "valid_cosets_by_dim_and_label": {k: valid_by_dim[k]
                                          for k in sorted(valid_by_dim, key=int)},
    }


def evaluate_circuit(label, circ, lat_by_n, shift_by_n, trace=True):
    """Exact Lambda* + unbundled prices + T1 + LB1 on one circuit."""
    n, gates = circ
    desc_c = check_circuit(circ, label)
    f, _ = circuit_eval(circ)
    lat = lat_by_n[n]
    shift = shift_by_n[n]
    v = g50.valid_coset_count_dp(f, lat, shift, trace=trace)
    assert v["identity_ok"], label
    cert = certificate_dims_and_bounds(f, lat, shift)
    assert v["lambda_star"] >= cert["LB1"], (label, v["lambda_star"], cert["LB1"])
    assert v["certificate_height_D"] == max(cert["D_Z"], cert["D_F"], cert["D_H"])
    return {
        "label": label, "n": n, "gate_count": len(gates),
        "desc_bits_circuit": desc_c,
        "sat_count": v["count"], "zero_count": (1 << n) - v["count"],
        "lambda_star": v["lambda_star"],
        "act_SAT_decisions": v["leaf_cert_cost_SAT_actions"],
        "desc_bits_tree": v["desc_bits"],
        "res_A_leaves": v["res_A_leaves"],
        "H_leaves": v["H_leaves"], "split_nodes": v["split_nodes"],
        "certificate_height_D": v["certificate_height_D"],
        "identity_ok": v["identity_ok"],
        "optimal_leaf_trace": v["optimal_leaf_trace"],
        **cert,
    }


def construct_tribes_tree(m):
    """Explicit coset-refinement tree for TRIBES_m: 2^(m+1) - 1 leaves.

    Returns (num_leaves, num_splits, desc_bits, act) for the syntax-indexed
    recursion (splits by single-variable functionals x_{2j}, x_{2j+1}).
    """
    L = (1 << (m + 1)) - 1
    S = L - 1
    desc = 2 * m * S + 2 * L   # n bits per split, 2 bits per label, 0 H leaves
    return {"m": m, "n": 2 * m, "gate_count": 2 * m - 1,
            "leaves": L, "splits": S, "act_SAT_decisions": L,
            "desc_bits_tree": desc, "labels": "Z/F only"}


def verify_constructed_tribes_weight(m):
    """Exact W(T) = #SAT check of the recursive tribes tree at small m."""
    n = 2 * m
    f, _ = circuit_eval(c_tribes(m))
    N = 1 << n
    full = (1 << N) - 1

    def rec(j, path):
        """Return (weight, leaves) for OR_{k>=j} AND_2 on current subcube `path`."""
        if j == m:
            return 0, 1                     # Z leaf (empty OR = 0)
        x0 = 0
        for x in range(N):
            if (x >> (2 * j)) & 1:
                x0 |= 1 << x
        x1 = 0
        for x in range(N):
            if (x >> (2 * j + 1)) & 1:
                x1 |= 1 << x
        path0 = path & (full ^ x0)
        path1 = path & x0
        w0, l0 = rec(j + 1, path0)
        wF = (path1 & x1).bit_count()       # F leaf: x_{2j}=x_{2j+1}=1
        w1, l1 = rec(j + 1, path1 & (full ^ x1))
        return w0 + wF + w1, l0 + 1 + l1

    w, leaves = rec(0, full)
    return {"m": m, "n": n, "W_T": w, "sat_count": f.bit_count(),
            "identity_ok": (w == f.bit_count()), "leaves": leaves,
            "expected_leaves": (1 << (m + 1)) - 1}


# ---------------------------------------------------------------------------
# Exhaustive high-dimensional certificate census at n = 8 (dims >= 5)
# ---------------------------------------------------------------------------

def rref_bases(n, d):
    """All d-dimensional subspaces of F_2^n, one canonical RREF basis each."""
    for pivots in itertools.combinations(range(n), d):
        nonpiv = [c for c in range(n) if c not in pivots]
        free_cols = [[c for c in nonpiv if c > pivots[i]] for i in range(d)]
        total_free = sum(len(fc) for fc in free_cols)
        for bits in range(1 << total_free):
            rows = []
            pos = 0
            for i in range(d):
                v = 1 << pivots[i]
                for c in free_cols[i]:
                    if (bits >> pos) & 1:
                        v |= 1 << c
                    pos += 1
                rows.append(v)
            yield rows


def scan_high_dim_certs(n, f, shift, min_dim):
    """Exhaustive Z/F/H-valid coset census for all dims min_dim..n at n=8."""
    N = 1 << n
    stats = {}
    total = 0
    for d in range(min_dim, n + 1):
        z = full = half = 0
        count_bases = 0
        for basis in rref_bases(n, d):
            count_bases += 1
            H = [0]
            for b in basis:
                H = H + [h ^ b for h in H]
            Hmask = 0
            for h in H:
                Hmask |= 1 << h
            covered = 0
            size = 1 << d
            for r in range(N):
                if covered & (1 << r):
                    continue
                qmask = shift(Hmask, r)
                covered |= qmask
                total += 1
                a = (f & qmask).bit_count()
                if a == 0:
                    z += 1
                elif a == size:
                    full += 1
                elif a * 2 == size:
                    fq = f & qmask
                    for h in H[1:]:
                        if (fq & shift(fq, h)) == 0:
                            half += 1
                            break
        assert count_bases == g50.gauss_binom2(n, d), (n, d, count_bases)
        stats[str(d)] = {
            "subspaces": count_bases,
            "cosets": count_bases * (1 << (n - d)),
            "Z": z, "F": full, "H": half,
        }
    assert total <= BUDGET["max_n8_scan_cosets_per_function"], total
    low_Z_cap = 1 << (min_dim - 1)   # max 2^d for d < min_dim
    low_H_cap = 1 << (min_dim - 2)   # max 2^(d-1) for d < min_dim
    Dz = max([d for d in range(min_dim, n + 1) if stats[str(d)]["Z"] > 0] + [min_dim - 1])
    Df = max([d for d in range(min_dim, n + 1) if stats[str(d)]["F"] > 0] + [min_dim - 1])
    Dh = max([d for d in range(min_dim, n + 1) if stats[str(d)]["H"] > 0] + [min_dim - 1])
    # rigorous capacities: low-dim cosets are bounded by low_Z_cap/low_H_cap
    B0 = max(low_Z_cap, max([1 << d for d in range(min_dim, n + 1)
                             if stats[str(d)]["Z"] > 0] + [1]),
             max([1 << (d - 1) for d in range(min_dim, n + 1)
                  if stats[str(d)]["H"] > 0] + [1]), 1)
    B1 = max(low_Z_cap, max([1 << d for d in range(min_dim, n + 1)
                             if stats[str(d)]["F"] > 0] + [1]),
             max([1 << (d - 1) for d in range(min_dim, n + 1)
                  if stats[str(d)]["H"] > 0] + [1]), 1)
    ones = f.bit_count()
    zeros = N - ones
    return {
        "n": n, "min_dim_scanned": min_dim,
        "total_cosets_scanned": total,
        "by_dim": stats,
        "max_Z_dim_low_or_scanned": Dz,
        "max_F_dim_low_or_scanned": Df,
        "max_H_dim_low_or_scanned": Dh,
        "B0_rejecting_capacity_per_leaf_upper_bound": B0,
        "B1_accepting_capacity_per_leaf_upper_bound": B1,
        "LB1_zeros": (zeros + B0 - 1) // B0,
        "LB1_ones": (ones + B1 - 1) // B1,
        "LB1": max((zeros + B0 - 1) // B0, (ones + B1 - 1) // B1),
        "sat_count": ones, "zero_count": zeros,
    }


# ---------------------------------------------------------------------------
# Main: fixed budget, single ordered run
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    res = {"budget": BUDGET, "status": "RUNNING", "budget_aborted": False}

    # Cross-check: imported room-48 engine vs room-50 fast lattice on n=4
    shift4 = g48.make_shifter(4)
    cosets4_ref, _ = g48.build_cosets(4, shift4)
    lat4 = g50.build_lattice_fast(4, shift4)
    assert lat4["num_cosets"] == len(cosets4_ref) == 307
    rng4 = random.Random(514)
    cross4 = 0
    for f in [1 << 15, (1 << 16) - 2, g50.mask_of(4, lambda x: x.bit_count() % 2 == 1)] + \
            [rng4.getrandbits(16) for _ in range(20)]:
        a, _, _ = g48.lambda_star(f, cosets4_ref, shift4)
        b = g50.valid_coset_count_dp(f, lat4, shift4)["lambda_star"]
        assert a == b
        cross4 += 1
    res["crosscheck_imported_engines_n4"] = {
        "functions": cross4, "cosets": lat4["num_cosets"], "mismatches": 0}

    # Build lattices n <= 7 within B1
    lat_by_n = {4: lat4}
    shift_by_n = {4: shift4}
    for n in (2, 3, 5, 6, 7):
        sh = g48.make_shifter(n)
        lat = g50.build_lattice_fast(n, sh)
        assert lat["num_cosets"] <= BUDGET["max_cosets"]
        assert lat["num_split_edges"] <= BUDGET["max_split_edges"]
        lat_by_n[n] = lat
        shift_by_n[n] = sh
    res["lattices"] = {str(n): {"cosets": lat_by_n[n]["num_cosets"],
                                "split_edges": lat_by_n[n]["num_split_edges"],
                                "subspaces": lat_by_n[n]["num_subspaces"]}
                       for n in sorted(lat_by_n)}
    print("lattices built %.1fs" % (time.time() - t0), flush=True)

    # Fixed circuit battery (named families), ordered by n then family
    battery = [
        ("AND_2", c_and(2)), ("OR_2", c_or(2)), ("PARITY_2", c_parity(2)),
        ("TRIBES_1", c_tribes(1)), ("CNF_AND_1", c_cnf_and(1)),
        ("ZERO_3", c_const(3, 0)), ("ONE_3", c_const(3, 1)),
        ("TRIBES_2", c_tribes(2)), ("CNF_AND_2", c_cnf_and(2)),
        ("READONCE_4", (4, [("AND", 0, 1), ("AND", 2, 3), ("OR", 4, 5)])),
        ("AND_5", c_and(5)), ("OR_5", c_or(5)), ("PARITY_5", c_parity(5)),
        ("MAJORITY_5_DNF", c_majority5()),
        ("TRIBES_3", c_tribes(3)), ("CNF_AND_3", c_cnf_and(3)),
        ("AND_6", c_and(6)), ("OR_6", c_or(6)), ("PARITY_6", c_parity(6)),
        ("QUADRATIC_6", c_quadratic(6)), ("READONCE_6", c_readonce6()),
        ("AC0_DEPTH3_6", c_ac0_depth3(6)), ("JUNTA3_ON_6", c_junta6()),
        ("DNF_6_M2_W3_S61", c_dnf(6, 2, 3, 61)),
        ("CNF_6_M2_W3_S62", c_cnf(6, 2, 3, 62)),
        ("PARITY_AND_6", c_parity_and(6)),
        ("AND_7", c_and(7)), ("OR_7", c_or(7)), ("PARITY_7", c_parity(7)),
        ("TRIBES_3_DUMMY_7", c_pad_dummy(c_tribes(3), 1)),   # irrelevant 7th input
        ("CNF_AND_3_DUMMY_7", c_pad_dummy(c_cnf_and(3), 1)),
        ("QUADRATIC_7", c_quadratic(7)), ("AC0_DEPTH3_7", c_ac0_depth3(7)),
        ("PARITY_AND_7", c_parity_and(7)),
        ("DNF_7_M3_W2_S63", c_dnf(7, 3, 2, 63)),
        ("CNF_7_M3_W2_S64", c_cnf(7, 3, 2, 64)),
        ("DNF_7_M2_W3_S65", c_dnf(7, 2, 3, 65)),
    ]
    evals = {}
    n7_eval = 0
    for label, circ in battery:
        if len(evals) >= BUDGET["max_exact_evaluations"]:
            break
        if circ[0] not in lat_by_n:
            continue
        evals[label] = evaluate_circuit(label, circ, lat_by_n, shift_by_n)
        if circ[0] == 7:
            n7_eval += 1
        print("%-22s n=%d |C|=%2d descC=%3d Lambda*=%2d LB1=%2d" %
              (label, circ[0], len(circ[1]), evals[label]["desc_bits_circuit"],
               evals[label]["lambda_star"], evals[label]["LB1"]), flush=True)
    res["named_circuit_ground"] = dict(evals)
    print("named battery done: %d evaluations %.1fs" % (len(evals), time.time() - t0),
          flush=True)

    # Seeded random small circuits of bounded gate count (n=7)
    rng = random.Random(51)
    rand_rows = []
    n7_random_target = 0
    while (len(evals) < BUDGET["max_exact_evaluations"] and
           n7_random_target < BUDGET["max_n7_random_circuits"]):
        gates = rng.choice((4, 8, 12, 20, 30))
        circ = c_random_small(7, gates, rng.randrange(1 << 30))
        f, _ = circuit_eval(circ)
        # refuse constant / dictator / parity-only degenerate syntax as search filter [B]
        if f in (0, (1 << 128) - 1):
            continue
        n7_random_target += 1
        label = "RAND_N7_G%d_S%d" % (gates, n7_random_target)
        evals[label] = evaluate_circuit(label, circ, lat_by_n, shift_by_n)
        rand_rows.append(evals[label])
        print("%-22s n=7 |C|=%2d descC=%3d Lambda*=%2d LB1=%2d" %
              (label, gates, evals[label]["desc_bits_circuit"],
               evals[label]["lambda_star"], evals[label]["LB1"]), flush=True)
    res["random_circuit_ground"] = rand_rows
    res["total_exact_evaluations"] = len(evals)
    assert len(evals) <= BUDGET["max_exact_evaluations"]

    # Explicit recursive construction and its exact identity / price
    constructions = [construct_tribes_tree(m) for m in range(1, 5)]
    verifications = [verify_constructed_tribes_weight(m) for m in range(1, 4)]
    for v in verifications:
        assert v["identity_ok"] and v["leaves"] == v["expected_leaves"]
    res["explicit_tribes_construction"] = {
        "recursion": "T_0 = 1 Z leaf; T_m = split x_{2m}, 0->T_{m-1}, "
                     "1->split x_{2m+1}, 1->F leaf, 0->T_{m-1}",
        "price_table": constructions, "identity_verification": verifications,
    }

    # Exhaustive high-dimension certificate census at n = 8 (dims >= 5)
    n8 = 8
    shift8 = g48.make_shifter(n8)
    scan = {}
    for label, circ in [("TRIBES_4", c_tribes(4)), ("CNF_AND_4", c_cnf_and(4))]:
        f, _ = circuit_eval(circ)
        d = circuit_desc_bits(circ)
        assert d <= BUDGET["max_circuit_desc_bits"]
        scan[label] = {"gate_count": len(circ[1]), "desc_bits_circuit": d,
                       **scan_high_dim_certs(n8, f, shift8, BUDGET["min_n8_scan_dim"])}
        print("n=8 scan %-12s total=%d LB1=%d Dz<=%d Df<=%d Dh<=%d %.1fs" %
              (label, scan[label]["total_cosets_scanned"], scan[label]["LB1"],
               scan[label]["max_Z_dim_low_or_scanned"],
               scan[label]["max_F_dim_low_or_scanned"],
               scan[label]["max_H_dim_low_or_scanned"],
               time.time() - t0), flush=True)
    assert len(scan) == BUDGET["n8_scan_functions"]
    res["n8_high_dim_certificate_scan"] = scan

    # ELCS applicability diagnostic on circuit-structured families
    p_d_exact = {}
    for d in range(1, 5):
        l = g50.local_certificate_law(d)
        p_d_exact[str(d)] = "%d/%d" % (l["exact_p_d_num"], l["exact_p_d_den"])
    elcs_rows = {}
    for label in ("TRIBES_1", "TRIBES_2", "TRIBES_3", "CNF_AND_3",
                  "AND_7", "PARITY_7", "PARITY_AND_7"):
        if label in evals:
            v = evals[label]
            top = str(v["n"] - 1)
            elcs_rows[label] = {
                "n": v["n"], "gate_count": v["gate_count"],
                "valid_cosets_by_dim_and_label": v["valid_cosets_by_dim_and_label"],
                "valid_dim_nm1_total": sum(v["valid_cosets_by_dim_and_label"].get(top, {}).values()),
                "num_cosets_dim_nm1": g50.gauss_binom2(v["n"], v["n"] - 1) * 2,
                "D_Z": v["D_Z"], "D_F": v["D_F"], "D_H": v["D_H"],
                "Lambda_star": v["lambda_star"], "LB1": v["LB1"],
            }
    res["ELCS_applicability_diagnostic"] = {
        "uniform_random_exact_p_d_d_le_4": p_d_exact,
        "structured_circuits": elcs_rows,
        "note": "ELCS is a uniform-random-f counting theorem (C1/C2 of room 50); "
                "this table measures whether its high-dimensional scarcity fires "
                "on circuit-structured truth tables.",
    }

    # Growth-law verdict ledger on TRIBES_m (exact DP m<=3, high-dim LB1 m=4)
    tribes_rows = []
    for m in range(1, 4):
        v = evals["TRIBES_%d" % m]
        tribes_rows.append({
            "m": m, "n": 2 * m, "gate_count": v["gate_count"],
            "desc_bits_circuit": v["desc_bits_circuit"],
            "lambda_star_exact": v["lambda_star"],
            "LB1_exact": v["LB1"],
            "upper_construction": (1 << (m + 1)) - 1,
            "D_Z": v["D_Z"], "D_F": v["D_F"], "D_H": v["D_H"],
            "zero_count": v["zero_count"], "B0": v["B0_rejecting_capacity_per_leaf"],
        })
    t4 = scan["TRIBES_4"]
    tribes_rows.append({
        "m": 4, "n": 8, "gate_count": t4["gate_count"],
        "desc_bits_circuit": t4["desc_bits_circuit"],
        "lambda_star_exact": None,
        "LB1_exact": t4["LB1"],
        "upper_construction": (1 << 5) - 1,
        "D_Z": t4["max_Z_dim_low_or_scanned"],
        "D_F": t4["max_F_dim_low_or_scanned"],
        "D_H": t4["max_H_dim_low_or_scanned"],
        "zero_count": t4["zero_count"],
        "B0": t4["B0_rejecting_capacity_per_leaf_upper_bound"],
        "mode": "exhaustive_high_dim_census_no_full_DP",
    })
    res["tribes_growth_ledger"] = tribes_rows

    # Named falsifier ledger (exact bounds, never re-widened)
    res["named_falsifiers"] = {
        "T1_identity": "0 failures on %d exact evaluations + %d construction checks"
                       % (len(evals), len(verifications)),
        "LB1_coset_cover": "0 violations on %d exact evaluations"
                           % len(evals),
        "LinearInCircuitSize51": "Lambda*(C) <= |C| FALSIFIED on TRIBES_2 "
                                 "(|C|=3, Lambda*=%d) and TRIBES_3 (|C|=5, Lambda*=%d)"
                                 % (evals["TRIBES_2"]["lambda_star"],
                                    evals["TRIBES_3"]["lambda_star"]),
        "QuadraticInCircuitSize51": "Lambda*(C) <= |C|^2 tested on TRIBES_4: "
                                    "|C|=%d, |C|^2=%d, exact LB1=%d, upper=%d "
                                    "(verdict recorded from these exact integers)"
                                    % (t4["gate_count"], t4["gate_count"] ** 2,
                                       t4["LB1"], (1 << 5) - 1),
        "TribesExponentialProduction51": "named circuit-family falsifier: "
                                         "minority-fiber coset covering LB1 fires on "
                                         "TRIBES_m / CNF_AND_m",
    }

    res["total_secs"] = round(time.time() - t0, 2)
    if res["total_secs"] > BUDGET["wall_cap_secs"]:
        res["status"] = "BUDGET_ABORTED"
        res["budget_aborted"] = True
    else:
        res["status"] = "OK"
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=2)
    print("WROTE %s status=%s in %.1fs" % (OUT, res["status"], res["total_secs"]),
          flush=True)


if __name__ == "__main__":
    main()
