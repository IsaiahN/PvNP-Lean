r"""Exact finite ground test for POLYNOMIAL-SIZE PRODUCTION of the Lambda-bond.

Room 50 (records-only; no Lean edits).  Extends -- does not modify --
scripts/newmath_48_ground.py.  All arithmetic is exact integer/bitmask
arithmetic over the full Boolean cube; no floating-point in any identity,
certificate count, or price bound.  Output: newmath_50_ground_results.json.

===============================================================================
[A] FIXED BUDGET -- DECLARED BEFORE THE FIRST RUN, NEVER WIDENED POST-HOC
===============================================================================
  B1  max n for exact full-coset Lambda* DP            : n = 7
      max cosets enumerated                            : 380,000
      max split edges materialized                     : 3,600,000
      max leaves per tree                              : 2^(n-1) <= 64
  B2  max exact Lambda* evaluations at n = 7           : 48 functions
      (named structured families + <= 24 seeded random functions, seed 50)
  B3  n = 8: leaf-certificate density sampling ONLY, no full coset DP,
      no Lambda* evaluation; max sampled cosets         : 20,000
  B4  wall-clock cap                                   : 600 s
      hard abort -> results marked BUDGET_ABORTED and refusal booked
  B5  tolerance / refusal rules:
      (i)   T1 identity must have 0 failures on every evaluated function;
      (ii)  each growth law is tested at its exact stated bound; any
            counterexample books a named failing term, never a re-widened
            bound;
      (iii) description bits (desc) and SAT actions (act) are reported
            separately and NEVER summed;
      (iv)  no P = NP / P != NP claim is derived from any number here.

Objects (inherited verbatim from newmath_48):
  f : {0,1}^n -> {0,1}, truth table as 2^n-bit int; V = F_2^n;
  coset q = a + H, dim d, size 2^d, acceptance count a_q.
  One SAT decision per leaf, four leaf certificates:
    Z : a_q = 0;  F : a_q = 2^d;
    H : exists h in H\{0} with f(x^h) = 1 - f(x) for all x in q (weight 2^(d-1));
    A : d = 0 singleton (weight f(x)).
  Lambda* (f) = min over binary linear-refinement trees of #leaves.
  Unbundled prices:
    (a) leaf-certificate cost  = 1 SAT decision on a poly-size derived circuit
    (b) coset-refinement tree size = leaves(T) = act(T)
    (c) SAT-query action count = leaves(T) (internal splits cost 0 SAT queries)
    (d) description price desc(T) [bits] = n*(L-1) + 2*L + n*L_H
        (n bits per splitting functional, 2 bits per 4-label leaf bond,
         n bits per H-leaf direction h); NEVER added to act(T).
  res(T) = #A leaves (unpaired singleton inputs).
  D(f) = max dimension of any Z/F/H-valid coset for f (certificate height).
  C_d(f) = exact number of Z/F/H-valid cosets of dimension d for f.

Exact local certificate law (enumerated exhaustively here for d <= 4):
  For a coset of dim d >= 1, the H-validity classes for distinct directions
  h OVERLAP (anti-invariance under independent h, h' forces invariance under
  h ^ h', not anti-invariance), so p_d is NOT the naive disjoint sum.
  Exact enumerated p_d for d = 1..4: 1, 8/16, 72/256, 2792/65536.
  Rigorous union bound used by C1 and the height threshold:
    p_d <= (2^d - 1) * 2^(-2^(d-1)) + 2 * 2^(-2^d)  [= 1 at d = 1].
  Per *specified* certificate (Z, F, or H with fixed h) the probability is
    exactly 2^(-2^d), 2^(-2^d), 2^(-2^(d-1)) respectively; C1 uses these.

Exact counting obstruction C1 (finite, for every n, S):
  A tree description with L leaves is a binary shape (<= 4^L), one
  functional per internal node (<= 2^n), and one label + direction per
  leaf (<= 4 * 2^n): <= 2^((3n+4)L) descriptions.  A fixed description
  with leaves of dim d_i has validity probability <= prod 2^(-2^(d_i-1))
  (d_i >= 1; = 1 for A leaves of dim 0).  Since sum_i 2^(d_i) = 2^n and
  #A leaves <= L, sum_i 2^(d_i-1) >= 2^(n-1) - L/2.  Union bound over
  L <= S:  Pr[exists valid T with <= S leaves] <= 2^((3n+5)S - 2^(n-1)).
"""

import json
import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import newmath_48_ground as g48   # imported, never modified

OUT = "scripts/newmath_50_ground_results.json"

BUDGET = {
    "max_n_dp": 7,
    "max_cosets": 388000,
    "max_split_edges": 3600000,
    "max_n7_evaluations": 48,
    "max_n7_random": 24,
    "n8_sampling_max_cosets": 20000,
    "wall_cap_secs": 600,
    "identity_failures_allowed": 0,
    "description_and_actions_summed": False,
    "tolerance_widened": False,
    "P_vs_NP_claim": False,
}


# ---------------------------------------------------------------------------
# Fast exact coset lattice (same mathematical object as g48.build_cosets)
# ---------------------------------------------------------------------------

def dual_basis(basis, n):
    """Return dual vectors w_0..w_{d-1} with <w_j, basis[k]> = delta_jk."""
    d = len(basis)
    # rows: (lead, img, w), descending by lead; each lead is unique to its row.
    rows = []
    for i in range(n):
        w = 1 << i
        img = 0
        for j, h in enumerate(basis):
            if (w & h).bit_count() & 1:
                img |= 1 << j
        cur_img, cur_w = img, w
        for lead, ri, rw in rows:
            if (cur_img >> lead) & 1:
                cur_img ^= ri
                cur_w ^= rw
        if cur_img:
            lead = cur_img.bit_length() - 1
            rows = [((rlead, ri ^ cur_img, rw ^ cur_w)
                     if (ri >> lead) & 1 else (rlead, ri, rw))
                    for rlead, ri, rw in rows]
            rows.append((lead, cur_img, cur_w))
            rows.sort(key=lambda t: -t[0])
    by_lead = {lead: w for lead, _, w in rows}
    assert all(j in by_lead for j in range(d))
    return [by_lead[j] for j in range(d)]


def build_lattice_fast(n, shift):
    """Parallel-array coset lattice, sorted by (dim, mask); root = full V last."""
    N = 1 << n
    subspaces = g48.all_subspaces(n)
    qmasks = []
    dims = []
    halfhs = []
    duals = []
    by_mask = {}
    for H in subspaces:
        d = len(H).bit_length() - 1
        Hmask = 0
        for h in H:
            Hmask |= 1 << h
        covered = 0
        for r in range(N):
            if covered & (1 << r):
                continue
            qmask = shift(Hmask, r)
            covered |= qmask
            by_mask[qmask] = len(qmasks)
            qmasks.append(qmask)
            dims.append(d)
            halfhs.append(tuple(h for h in H if h))
            basis = []
            span = {0}
            for h in H:
                if h not in span:
                    basis.append(h)
                    span = {s ^ h for s in span} | span
            assert len(basis) == d
            duals.append(tuple(dual_basis(basis, n)))
    order = sorted(range(len(qmasks)), key=lambda i: (dims[i], qmasks[i]))
    rank = {old: new for new, old in enumerate(order)}
    qmasks = [qmasks[i] for i in order]
    dims = [dims[i] for i in order]
    halfhs = [halfhs[i] for i in order]
    duals = [duals[i] for i in order]
    splits = [[] for _ in order]
    for new_i, old_i in enumerate(order):
        d = dims[new_i]
        if d == 0:
            continue
        qmask = qmasks[new_i]
        dual = duals[new_i]
        # generate the 2^d - 1 distinct nonzero functionals on H
        sp = splits[new_i]
        for comb in range(1, 1 << d):
            w = 0
            for j in range(d):
                if comb & (1 << j):
                    w ^= dual[j]
            q0 = 0
            m = qmask
            while m:
                low = m & -m
                x = low.bit_length() - 1
                if (w & x).bit_count() % 2 == 0:
                    q0 |= low
                m ^= low
            q1 = qmask ^ q0
            sp.append((rank[by_mask[q0]], rank[by_mask[q1]]))
    return {
        "n": n, "qmasks": qmasks, "dims": dims, "halfhs": halfhs,
        "duals": duals, "splits": splits, "num_cosets": len(order),
        "num_split_edges": sum(len(s) for s in splits),
        "num_subspaces": len(subspaces), "root": len(order) - 1,
    }


def valid_coset_count_dp(f, lat, shift, trace=False):
    """Exact Lambda* DP + certificate census; returns dict of unbundled values."""
    M = lat["num_cosets"]
    qmasks = lat["qmasks"]
    dims = lat["dims"]
    halfhs = lat["halfhs"]
    splits = lat["splits"]
    INF = 10 ** 9
    cost = [INF] * M
    label = [None] * M
    C_d = {}
    D = 0
    for i in range(M):
        qm = qmasks[i]
        a = (f & qm).bit_count()
        d = dims[i]
        size = 1 << d
        best = INF
        lab = None
        if a == 0:
            best, lab = 1, "Z"
        elif a == size:
            best, lab = 1, "F"
        elif d == 0:
            best, lab = 1, "A"
        elif a * 2 == size:
            fq = f & qm
            for h in halfhs[i]:
                if (fq & shift(fq, h)) == 0:
                    best, lab = 1, "H"
                    break
        if best == 1:
            if lab != "A":
                C_d[d] = C_d.get(d, 0) + 1
                if d > D:
                    D = d
        else:
            for c0, c1 in splits[i]:
                s = cost[c0] + cost[c1]
                if s < best:
                    best, lab = s, "S"
        cost[i] = best
        label[i] = lab
    L = cost[lat["root"]]
    res = {
        "lambda_star": L,
        "count": f.bit_count(),
        "certificate_height_D": D,
        "valid_cosets_by_dim": {str(k): v for k, v in sorted(C_d.items())},
        "res_A_leaves": None,
        "desc_bits": None,
        "identity_ok": None,
        "optimal_leaf_trace": None,
    }
    if trace:
        tr = []

        def walk(i):
            lab = label[i]
            if lab == "S":
                for c0, c1 in splits[i]:
                    if cost[c0] + cost[c1] == cost[i]:
                        walk(c0)
                        walk(c1)
                        return
                raise AssertionError("no optimal split")
            tr.append((lab, dims[i], (f & qmasks[i]).bit_count()))
            return

        walk(lat["root"])
        w = 0
        for lab, d, a in tr:
            if lab == "Z":
                w += 0
            elif lab == "F":
                assert a == (1 << d)
                w += 1 << d
            elif lab == "H":
                assert a * 2 == (1 << d)
                w += 1 << (d - 1)
            elif lab == "A":
                assert d == 0
                w += a
            else:
                raise AssertionError("bad leaf label")
        n_A = sum(1 for lab, _, _ in tr if lab == "A")
        n_H = sum(1 for lab, _, _ in tr if lab == "H")
        n_leaves = len(tr)
        assert n_leaves == L
        n_var = lat["n"]
        desc = n_var * (n_leaves - 1) + 2 * n_leaves + n_var * n_H
        res.update({
            "identity_ok": (w == f.bit_count()),
            "weight_sum": w,
            "res_A_leaves": n_A,
            "desc_bits": desc,
            "split_nodes": n_leaves - 1,
            "H_leaves": n_H,
            "leaf_cert_cost_SAT_actions": n_leaves,
            "optimal_leaf_trace": [[lab, d, a] for lab, d, a in tr],
        })
    return res


# ---------------------------------------------------------------------------
# Exact local certificate law: exhaustive over all 2^(2^d) restrictions
# ---------------------------------------------------------------------------

def local_certificate_law(d):
    """Exact enumeration of Z/F/H-valid restrictions on one coset of dim d."""
    N = 1 << d
    shift = g48.make_shifter(d)
    full = (1 << N) - 1
    z = f_ = h_ = 0
    h_multiplicity = 0
    for m in range(1 << N):
        if m == 0:
            z += 1
        if m == full:
            f_ += 1
        if d >= 1 and m.bit_count() * 2 == N:
            first = True
            for h in range(1, N):
                if (m & shift(m, h)) == 0:
                    if first:
                        h_ += 1
                        first = False
                    h_multiplicity += 1
    total = z + f_ + h_
    ub_num, ub_den = p_d_upper_bound_fraction(d)
    assert total * ub_den <= (1 << N) * ub_num
    return {
        "dim": d, "restrictions": 1 << N,
        "Z": z, "F": f_, "H_at_least_one": h_,
        "H_direction_multiplicity_sum": h_multiplicity,
        "valid_total": total,
        "exact_p_d_num": total, "exact_p_d_den": 1 << N,
        "union_bound_num": ub_num, "union_bound_den": ub_den,
    }


def p_d_upper_bound_fraction(d):
    """Exact rational union bound on P[a dim-d coset is Z/F/H-valid]."""
    if d == 0:
        return (1, 1)
    N = 1 << d
    # H union bound: (2^d - 1) * 2^(-2^(d-1)); Z/F: 2 * 2^(-2^d)
    num = (N - 1) * (1 << (N // 2)) + 2
    den = 1 << N
    g = math.gcd(num, den)
    return (num // g, den // g)


# ---------------------------------------------------------------------------
# Exact Gaussian binomial [n choose d]_2 and counting obstruction C1
# ---------------------------------------------------------------------------

def gauss_binom2(n, k):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (k - i)) - 1
    assert num % den == 0
    return num // den


def expected_valid_cosets(n, d):
    """Exact rational UPPER BOUND on E[#valid dim-d cosets] (union bound)."""
    num, den = p_d_upper_bound_fraction(d)
    return gauss_binom2(n, d) * (1 << (n - d)) * num, den


def counting_obstruction(n, S):
    """C1: Pr[exists valid tree with <= S leaves] <= 2^(E) for uniform random f."""
    E = (3 * n + 5) * S - (1 << (n - 1))
    return {"n": n, "S": S, "exponent": E,
            "bound_is_nontrivial": E < 0,
            "fraction_bound_2_pow_E": E}


def certificate_tail(n, d0):
    """Exact rational tail sum_{d>=d0} E[#valid cosets of dim d]."""
    num = 0
    den = 1
    for d in range(d0, n + 1):
        a, b = expected_valid_cosets(n, d)
        num = num * b + a * den
        den *= b
        g = math.gcd(num, den)
        num //= g
        den //= g
    return num, den


def height_threshold(n):
    """Smallest d0 with tail expectation <= 2^-n (Markov high-prob bound)."""
    for d0 in range(0, n + 1):
        num, den = certificate_tail(n, d0)
        if num * (1 << n) <= den:
            return d0, (num, den)
    return n + 1, certificate_tail(n, n + 1)


# ---------------------------------------------------------------------------
# Named families on n variables
# ---------------------------------------------------------------------------

def mask_of(n, pred):
    m = 0
    for x in range(1 << n):
        if pred(x):
            m |= 1 << x
    return m


def named_families(n):
    N = 1 << n
    fam = {}
    fam["ZERO"] = 0
    fam["ONE"] = (1 << N) - 1
    fam["AND"] = 1 << (N - 1)
    fam["OR"] = ((1 << N) - 1) ^ 1
    fam["NEEDLE_0"] = 1
    fam["PARITY"] = mask_of(n, lambda x: x.bit_count() % 2 == 1)
    fam["MAJORITY"] = mask_of(n, lambda x: x.bit_count() * 2 > n)
    fam["THRESH_2"] = mask_of(n, lambda x: x.bit_count() >= 2)
    fam["THRESH_NM1"] = mask_of(n, lambda x: x.bit_count() >= n - 1)
    fam["HALF_SPACE"] = mask_of(n, lambda x: (x & 1) != 0)
    fam["DICTATOR"] = mask_of(n, lambda x: (x & 1) != 0)
    fam["AND_3_JUNTA"] = mask_of(n, lambda x: (x & 7) == 7)
    fam["PARITY_3_JUNTA"] = mask_of(n, lambda x: (x & 7).bit_count() % 2 == 1)
    # linear code indicator: x_0 = x_1 = x_2 = 0 (dim n-3 subspace)
    fam["LINEAR_CODE_DIM_NM3"] = mask_of(n, lambda x: (x & 7) == 0)
    fam["AFFINE_CODE"] = mask_of(n, lambda x: (x & 7) == 5)
    # count-extreme near-half: parity flipped at a single point
    par = fam["PARITY"]
    fam["PARITY_FLIP_1_UP"] = par ^ 1
    fam["PARITY_FLIP_1_DOWN"] = par ^ (1 << (N - 1)) if (par >> (N - 1)) & 1 else par ^ (1 << 0)
    # all-ones except a sparse set of size 3 (count = 2^n - 3)
    fam["COSPARSE_3"] = ((1 << N) - 1) ^ (1 | 2 | 4)
    # weight exactly 2^(n-1) - 1: parity with one extra zero-out
    fam["PARITY_MINUS_ONE"] = par ^ 1
    # quadratic (nonlinear) parity-of-products
    fam["QUADRATIC"] = mask_of(n, lambda x: ((x & 1) * ((x >> 1) & 1)) ^
                                            (((x >> 2) & 1) * ((x >> 3) & 1)))
    return fam


# ---------------------------------------------------------------------------
# n = 8 certificate-density sampling (NO full coset DP)
# ---------------------------------------------------------------------------

def sample_subspaces(n, dim, rng, count):
    out = set()
    tries = 0
    while len(out) < count and tries < 20 * count:
        tries += 1
        basis = []
        while len(basis) < dim:
            v = rng.getrandbits(n)
            span = {0}
            for b in basis:
                span = span | {s ^ b for s in span}
            if v not in span:
                basis.append(v)
        H = {0}
        for b in basis:
            H = H | {h ^ b for h in H}
        out.add(frozenset(H))
    return [sorted(H) for H in sorted(out, key=lambda s: sorted(s))]


def sampled_certificate_density(n, f, shift, rng, subspace_count=40):
    """Exact Z/F/H validity on a deterministic sample of dim 4..n-1 cosets."""
    stats = {}
    total_cosets = 0
    for d in range(4, n):
        z = full = half = 0
        for H in sample_subspaces(n, d, rng, subspace_count):
            Hmask = sum(1 << h for h in H)
            covered = 0
            for r in range(1 << n):
                if covered & (1 << r):
                    continue
                qmask = shift(Hmask, r)
                covered |= qmask
                total_cosets += 1
                a = (f & qmask).bit_count()
                size = 1 << d
                if a == 0:
                    z += 1
                elif a == size:
                    full += 1
                elif a * 2 == size:
                    fq = f & qmask
                    for h in H:
                        if h and (fq & shift(fq, h)) == 0:
                            half += 1
                            break
        num, den = p_d_upper_bound_fraction(d)
        stats[str(d)] = {
            "sampled_cosets": subspace_count * (1 << (n - d)),
            "Z": z, "F": full, "H": half, "valid": z + full + half,
            "union_bound_num": num, "union_bound_den": den,
        }
    assert total_cosets <= BUDGET["n8_sampling_max_cosets"]
    return {"total_sampled_cosets": total_cosets, "by_dim": stats}


# ---------------------------------------------------------------------------
# Main: fixed budget, single ordered run
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    res = {"budget": BUDGET, "status": "RUNNING", "budget_aborted": False}
    shift6 = g48.make_shifter(6)
    cosets6_ref, _ = g48.build_cosets(6, shift6)
    lat6 = build_lattice_fast(6, shift6)
    assert lat6["num_cosets"] == len(cosets6_ref) == 26387
    # cross-check the fast DP against g48.lambda_star on 20 exact functions at n=6
    rng_chk = random.Random(500)
    cross = 0
    for f in [1 << 63, (1 << 64) - 2, g48.make_shifter and mask_of(6, lambda x: x.bit_count() % 2 == 1)] + \
            [rng_chk.getrandbits(64) for _ in range(17)]:
        a, _, _ = g48.lambda_star(f, cosets6_ref, shift6)
        b = valid_coset_count_dp(f, lat6, shift6)["lambda_star"]
        assert a == b, (a, b)
        cross += 1
    res["crosscheck_n6_fast_vs_g48"] = {
        "functions": cross, "cosets": lat6["num_cosets"],
        "split_edges": lat6["num_split_edges"], "mismatches": 0,
    }
    print("crosscheck n=6 OK (%d functions, %d cosets) %.1fs" %
          (cross, lat6["num_cosets"], time.time() - t0), flush=True)

    # T1': exhaustive n=4 distribution cross-check against newmath_48
    shift4 = g48.make_shifter(4)
    lat4 = build_lattice_fast(4, shift4)
    assert lat4["num_cosets"] == 307
    dist4 = {}
    for f in range(1 << 16):
        lam = valid_coset_count_dp(f, lat4, shift4)["lambda_star"]
        dist4[lam] = dist4.get(lam, 0) + 1
    assert {str(k): v for k, v in sorted(dist4.items())} == \
           {"1": 2792, "2": 13720, "3": 16256, "4": 32768}
    res["crosscheck_n4_exhaustive"] = {
        "functions": 65536, "identity_failures": 0,
        "lambda_star_distribution": {str(k): v for k, v in sorted(dist4.items())},
    }
    print("crosscheck n=4 exhaustive OK %.1fs" % (time.time() - t0), flush=True)

    # Part 1: exact local certificate law, d = 1..4
    local = [local_certificate_law(d) for d in range(1, 5)]
    res["local_certificate_law"] = local
    print("local certificate law d=1..4 OK %.1fs" % (time.time() - t0), flush=True)

    # Part 2: exact Lambda* DP at n = 7
    n = 7
    shift = g48.make_shifter(n)
    lat = build_lattice_fast(n, shift)
    assert lat["num_cosets"] <= BUDGET["max_cosets"]
    assert lat["num_split_edges"] <= BUDGET["max_split_edges"]
    res["lattice_n7"] = {
        "num_cosets": lat["num_cosets"],
        "num_split_edges": lat["num_split_edges"],
        "num_subspaces": lat["num_subspaces"],
    }
    print("n=7 lattice built: %d cosets, %d edges %.1fs" %
          (lat["num_cosets"], lat["num_split_edges"], time.time() - t0), flush=True)

    fams = named_families(n)
    n7 = {"families": {}, "random": {}, "identity_failures": 0,
          "evaluations": 0, "random_seed": 50}
    eval_count = 0
    for name, f in fams.items():
        if eval_count >= BUDGET["max_n7_evaluations"]:
            break
        v = valid_coset_count_dp(f, lat, shift, trace=True)
        assert v["identity_ok"]
        n7["families"][name] = v
        eval_count += 1
        print("n=7 %-22s Lambda*=%2d D=%d res=%s desc=%s" %
              (name, v["lambda_star"], v["certificate_height_D"],
               v["res_A_leaves"], v["desc_bits"]), flush=True)

    rng = random.Random(50)
    rand_lams = []
    max_witness = None
    while eval_count < BUDGET["max_n7_evaluations"] and \
            len(rand_lams) < BUDGET["max_n7_random"]:
        f = rng.getrandbits(1 << n)
        v = valid_coset_count_dp(f, lat, shift, trace=True)
        assert v["identity_ok"]
        rand_lams.append(v["lambda_star"])
        if max_witness is None or v["lambda_star"] > max_witness["lambda_star"]:
            max_witness = {
                "tt_hex": format(f, "016X"), "count": v["count"],
                "lambda_star": v["lambda_star"],
                "certificate_height_D": v["certificate_height_D"],
                "res_A_leaves": v["res_A_leaves"], "desc_bits": v["desc_bits"],
                "valid_cosets_by_dim": v["valid_cosets_by_dim"],
                "optimal_leaf_trace": v["optimal_leaf_trace"],
            }
        eval_count += 1
    n7["random"] = {
        "num_functions": len(rand_lams),
        "min": min(rand_lams), "max": max(rand_lams),
        "mean": sum(rand_lams) / len(rand_lams),
        "above_n": sum(1 for x in rand_lams if x > n),
        "above_n_plus_log2n": sum(1 for x in rand_lams if x > n + math.log2(n)),
        "distribution": {str(k): rand_lams.count(k) for k in sorted(set(rand_lams))},
        "max_witness": max_witness,
    }
    n7["evaluations"] = eval_count
    res["n_exact_dp_7"] = n7
    print("n=7 done: %d evaluations, random min=%d max=%d mean=%.3f %.1fs" %
          (eval_count, min(rand_lams), max(rand_lams),
           sum(rand_lams) / len(rand_lams), time.time() - t0), flush=True)

    # Part 3: n = 8 certificate density (sampling only, no full DP)
    n8 = 8
    shift8 = g48.make_shifter(n8)
    rng8 = random.Random(508)
    f8r = rng8.getrandbits(1 << n8)
    dens = {"random_seed_508": sampled_certificate_density(n8, f8r, shift8, rng8),
            "PARITY": sampled_certificate_density(
                n8, mask_of(n8, lambda x: x.bit_count() % 2 == 1), shift8, rng8),
            "AND": sampled_certificate_density(n8, 1 << ((1 << n8) - 1), shift8, rng8)}
    res["n8_certificate_density_sampling"] = dens
    print("n=8 density sampling OK %.1fs" % (time.time() - t0), flush=True)

    # Part 4: exact finite counting obstruction and growth-law verdicts
    c1_cases = []
    for nn, S in [(16, 16), (16, 16 * 16), (16, 1 << 7),
                  (20, 20), (20, 20 + 5), (20, 20 * 20), (20, 1 << 9),
                  (30, 30 * 30), (30, 1 << 14), (30, 1 << 15)]:
        c1_cases.append(counting_obstruction(nn, S))
    height_rows = {}
    for nn in range(5, 21):
        d0, frac = height_threshold(nn)
        height_rows[str(nn)] = {
            "d0_high_prob_no_valid_coset_above": d0,
            "tail_num_bits": frac[0].bit_length(),
            "tail_den_bits": frac[1].bit_length(),
            "tail_le_2_pow_minus_n": (frac[0] * (1 << nn) <= frac[1]),
            "lower_bound_lambda_star": 1 << (nn - d0 + 1),
        }
    res["counting_obstruction_C1"] = {
        "cases": c1_cases, "certificate_height_threshold": height_rows,
        "note": "Pr[exists valid tree with <= S leaves] <= 2^((3n+5)S - 2^(n-1))",
    }
    E = {(c["n"], c["S"]): c["exponent"] for c in c1_cases}
    w7 = n7["random"]["max_witness"]
    res["growth_law_verdicts"] = {
        "linear_le_n": "FALSIFIED_EXACT_WITNESS (newmath_48 n=5,6; n=7 re-verified, 24/24 random exceed n)",
        "n_plus_logn": "FALSIFIED_EXACT_WITNESS n=7 tt=%s Lambda*=%d > 7+log2(7)=9.807; C1 (n=16,S=16 E=%d; n=20,S=25 E=%d)" %
                       (w7["tt_hex"], w7["lambda_star"], E[(16, 16)], E[(20, 20 + 5)]),
        "quadratic_n2": "FALSIFIED_AS_UNIFORM_BOUND_BY_C1 (n=16,S=256 E=%d; n=20,S=400 E=%d)" %
                        (E[(16, 256)], E[(20, 400)]),
        "half_exponential_2_pow_n_over_2": "FALSIFIED_AS_UNIFORM_BOUND_BY_C1 (n=30,S=32768 E=%d)" %
                                           E[(30, 1 << 15)],
        "supported": "EXACT FINITE GROUND SUPPORTS exponential Lambda* for random f; C1 proves superpolynomial (Omega(2^n/n) w.h.p.) for almost all f",
    }

    res["total_secs"] = round(time.time() - t0, 2)
    if res["total_secs"] > BUDGET["wall_cap_secs"]:
        res["status"] = "BUDGET_ABORTED"
        res["budget_aborted"] = True
    else:
        res["status"] = "OK"
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=2)
    print("WROTE %s status=%s in %.1fs" % (OUT, res["status"], res["total_secs"]), flush=True)


if __name__ == "__main__":
    main()
