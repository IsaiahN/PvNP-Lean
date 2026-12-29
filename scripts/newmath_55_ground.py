#!/usr/bin/env python3
"""WATSON ROOM 55 exact finite ground: hitting-set / PRG derandomization of PP.

Records-only, self-contained, exact integer / rational arithmetic. No Lean file
edited, no axiom, no P=NP / P!=NP claim. The fixed budget BUDGET is declared
BEFORE the first run and never widened post-hoc ([A]). Four prices are reported
separately and never summed (Fig 12 :125-126; [C]):
  (a) hitting_set_size [strings], (b) seed_length [bits],
  (c) evaluation_actions [actions], (d) additive_precision [count units / sign].

Output:
    scripts/newmath_55_ground_results.json
"""

import json
import math
import time
from fractions import Fraction
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B55-fixed-pre-run",
    "exhaustive_hitting_set_m_values": [2, 3, 4],
    "exhaustive_max_proper_H": "2^(2^m) - 1 subsets H of {0,1}^m; constructive MajLaw/HitLaw falsifier for every proper H, full 2^m-set sweep for H = U",
    "circuit_n_values": [4, 5, 6, 7, 8],
    "max_n": 8,
    "instance_families_per_n": ["half", "plus", "minus"],
    "single_flip_positions_per_n": 4,
    "max_instances_per_n": 7,
    "q1_of_desc": "q1(d) = 8 * d + 32 (carried fixed bar, rooms 46/53/54)",
    "q2_of_desc": "q2(d) = 2 * d + 8 (tighter fixed linear bar, declared a priori, room 54)",
    "q1_coeff": 8,
    "q1_const": 32,
    "q2_coeff": 2,
    "q2_const": 8,
    "desc_C_convention": "3 + sum over gates g of (3 + 2*ceil(log2(n+g+1))) (room-46/53/54)",
    "fixed_generator_families": [
        "H_full (image = {0,1}^n, seed = n bits)",
        "H_half (image = {x : top bit = 0}, seed = n-1 bits)",
        "H_lin (seed s = ceil(log2 n)+1 bits, M[i][j] = bit j of i, image = 2^s strings)",
        "H_aff_parity (seed 2u bits, u = ceil(log2(n+1)), GF(2^u) affine design, g = parity)",
        "H_aff_quad (same design, g = parity XOR bit0*bit1)",
    ],
    "fixed_irreducible_polynomials_gf2u": {"u=3": "x^3+x+1 (0b1011)", "u=4": "x^4+x+1 (0b10011)"},
    "adversarial_set_policy": "for every generator image H, construct the exact MajLaw falsifier S_adv (|H| <= 2^(n-1)-1: S_adv subset of U\\H of size 2^(n-1)+1; 2^(n-1) <= |H| <= 2^n-1: T_adv subset of H of size 2^(n-1)); H = U is the unique survivor",
    "wall_time_cap_s": 300.0,
    "identity_failures_allowed": 0,
    "additive_precision": "< 1 at count = 2^(n-1) +/- 1; strict majority 2^n < 2*count",
    "four_separate_prices": "(a) hitting_set_size [strings]; (b) seed_length [bits]; (c) evaluation_actions [actions]; (d) additive_precision [count units] / majority sign; never summed",
    "cap_hit_policy": "no cap widening; search-derived discriminators are [B] search diagnostics, exact certificates discharge verdicts (Fig 9 :60)",
    "claim_boundary": "no P=NP claim, no P!=NP claim, finite ground is not an asymptotic or kernel receipt",
}
Q1_COEFF, Q1_CONST = BUDGET["q1_coeff"], BUDGET["q1_const"]
Q2_COEFF, Q2_CONST = BUDGET["q2_coeff"], BUDGET["q2_const"]
WALL_CAP = BUDGET["wall_time_cap_s"]
T0 = time.perf_counter()

identity_failures = []


def q1(d):
    return Q1_COEFF * d + Q1_CONST


def q2(d):
    return Q2_COEFF * d + Q2_CONST


def desc_C(n, tag):
    """Fixed circuit-description convention in bits (room-46/53/54)."""
    gates = max(1, n - 1) + (3 if tag != "half" else 0)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


def frac_str(fr):
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator}/{fr.denominator}"


# ---------------------------------------------------------------------------
# SHADOW TEST (decisive, emitted FIRST before any minting)
# ---------------------------------------------------------------------------
SHADOW_TEST = {
    "order": "run FIRST, before minting",
    "items": [
        {
            "id": "S1",
            "statement": "exists A, P^A = NP^A and PP^A != P^A (folklore AC^0-based majority oracle; distinct from BGS 1975 TQBF/PSPACE collapse oracle, which satisfies PP^A = P^A)",
            "grade": "published/folklore barrier statement, no kernel receipt; attribution disagreement reported verbatim, never averaged (circuit_angle_relativization.md §6.1-6.2)",
            "verdict": "REFUTES every relativizing derandomization: any FP^NP hitting-set / PRG construction for CircuitThreshold^A that only simulates oracle access would put CircuitThreshold^A in P^A, contradicting PP^A != P^A. Hence a derandomization bond for PEqNP_imp_PPEqP45 must be non-relativizing by necessity.",
        },
        {
            "id": "S2",
            "statement": "exists A, P^{NP^A} not subseteq PP^A (Beigel 1994, 'Perceptrons, PP, and the Polynomial Hierarchy', Comput. Complexity 4:339-349)",
            "grade": "published theorem statement, no kernel receipt",
            "verdict": "REFUTES black-box polynomial-many NP-query search-to-count and any hitting-set search that treats the P=NP decider as an oracle.",
        },
        {
            "id": "S3",
            "statement": "PP is not known to be contained in PH or P^NP; NP = P does not place PP in NP by any known argument; Arora-Barak Exercise 17.5 (PDF p.386): 'Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time.'",
            "grade": "published textbook statement, no kernel receipt",
            "verdict": "CONFIRMS the necessity of a non-relativizing upper-bound bond; the derandomization target is PP (unbounded error), not BPP (bounded error).",
        },
        {
            "id": "S4",
            "statement": "Cslib.Complexity.BPP_subset_P_of_isAverageCaseHard / P_eq_BPP_of_isAverageCaseHard (Nisan-Wigderson 1994; Arora-Barak Ch.20; pinned cslib-frontier rev) require exists L in E average-case hard for size 2^(n/c); Cslib.Complexity.BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity (Impagliazzo-Wigderson 1997 / Sudan-Trevisan-Vadhan 2001) requires worst-case E circuit lower bounds",
            "grade": "exact cslib declaration names at pinned rev; published theorem statements",
            "verdict": "SUPPORTS the hardness-to-PRG mechanism but its premise is NOT supplied by P = NP. Any derivation of E-hardness from the collapse P = NP has SUPPORT = 0 in this closure.",
        },
        {
            "id": "S5",
            "statement": "Cslib.Complexity.seedDecider / seedDecider_eq_true_iff (cslib BPP.Derandomization.SeedEnumeration; Arora-Barak Lemma 16.4; Goldreich Prop 8.15): strict majority of V over all seeds of a generator is correct when the acceptance fraction is within 1/6 of the true fraction (bounded-error gap >= 1/3); Cslib.Complexity.PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation (Chen-Tell-Williams 2023) targets density >= 1/2 with amplifiable bounded error",
            "grade": "exact cslib declaration names at pinned rev; published theorem statements",
            "verdict": "EXACT CONTRAST: BPP seed enumeration needs additive fraction error 1/6 (exponential count gap Theta(2^m)); PP at exact half has gap 2^(-m) and needs additive count precision < 1. Bounded-error targeted HSG does not transfer to unbounded-error PP.",
        },
        {
            "id": "S6",
            "statement": "standing falsifier watson_candidate_46.md §4.5: multiplicative approximation with denominator q at count f = 2^(n-1) has error f/q < 1 only when q > 2^(n-1); cslib Stockmeyer SharpP.exists_deterministic_approxCount_of_NP_subset_P gives relative factor 1+1/q(n)",
            "grade": "in-repo exact finite-ground receipt + exact cslib declaration",
            "verdict": "EXCLUDES relative-error derandomization as a route to additive precision < 1 at exact half.",
        },
    ],
    "decisive_consequence": (
        "Any hitting-set / PRG construction that uses P=NP only as an oracle (equivalently "
        "any relativizing simulation, including an FP^NP targeted hitting-set generator) is "
        "REFUTED by S1/S2. Any hardness-based NW/IW PRG has SUPPORT = 0 for its hardness "
        "premise from P=NP (S4). The exact finite ground below measures what any concrete "
        "small-image hitting set or generator can buy at additive precision < 1 on "
        "half/plus/minus instances."
    ),
}

# ---------------------------------------------------------------------------
# EXACT FINITE GROUND: uniform set U = {0,1}^m, exact MajLaw / HitLaw
# ---------------------------------------------------------------------------
def exhaustive_hitting_set_law(m):
    """For U = {0,1}^m, exhaustively check over every H subset of U:
       HitLaw:  (forall S, 2|S| > 2^m -> H intersects S)  iff |H| >= 2^(m-1)
       MajLaw:  (forall S, (2|H cap S| > |H|) iff (2|S| > 2^m)) iff H = U
    Constructive falsifiers are used for each proper H (O(2^m) work per H), plus
    a complete 2^m-set sweep for H = U and for the minimal HitLaw size H.
    """
    N = 1 << m
    half = N >> 1
    U = list(range(N))
    proper_falsifiers_checked = 0
    hit_falsifiers_checked = 0
    maj_falsifiers_checked = 0
    law_violations = []
    hit_law_examples = []
    for hmask in range(1 << N):  # bitmask over U, 2^N subsets H
        H = [x for x in U if (hmask >> x) & 1]
        h = len(H)
        # --- HitLaw constructive witness ---
        if h < half:
            comp = [x for x in U if not ((hmask >> x) & 1)]
            S_bad = comp[: half + 1]
            hit_falsifiers_checked += 1
            if len(S_bad) != half + 1 or 2 * len(S_bad) <= N:
                law_violations.append(f"HitLaw witness size error at m={m}, hmask={hmask}")
            if any(((hmask >> x) & 1) for x in S_bad):
                law_violations.append(f"HitLaw witness intersects H at m={m}, hmask={hmask}")
            if h <= 2 and len(hit_law_examples) < 2:
                hit_law_examples.append({"h": h, "missing_true_set_size": len(S_bad)})
        # --- MajLaw constructive witness ---
        if h < N:
            proper_falsifiers_checked += 1
            if h < half:
                comp = [x for x in U if not ((hmask >> x) & 1)]
                S_bad = comp[: half + 1]
                h_vote = sum(1 for x in S_bad if (hmask >> x) & 1)
                u_vote = len(S_bad)
                # TRUE instance (2*u_vote > N) but H-majority FALSE (2*h_vote <= h)
                if not (2 * u_vote > N and 2 * h_vote <= h):
                    law_violations.append(f"MajLaw low-h witness failed at m={m}, hmask={hmask}")
                else:
                    maj_falsifiers_checked += 1
            else:
                T_bad = H[:half]
                h_vote = len(T_bad)
                u_vote = len(T_bad)
                # exact-half FALSE instance (2*u_vote == N) but H-majority TRUE (2*h_vote > h)
                if not (2 * u_vote == N and 2 * h_vote > h):
                    law_violations.append(f"MajLaw high-h witness failed at m={m}, hmask={hmask}")
                else:
                    maj_falsifiers_checked += 1
        else:
            # H = U: complete sweep over every S subset of U (2^N subsets)
            for smask in range(1 << N):
                S = [x for x in U if (smask >> x) & 1]
                maj_h = 2 * len(S) > h
                maj_u = 2 * len(S) > N
                if maj_h != maj_u:
                    law_violations.append(f"H=U mismatch at m={m}, smask={smask}")
    # Complete sweep for one minimal HitLaw H of size 2^(m-1): H = {0..half-1}
    minimal_hmask = (1 << half) - 1
    hit_complete_checks = 0
    for smask in range(1 << N):
        S = [x for x in U if (smask >> x) & 1]
        if 2 * len(S) > N:
            if not any((minimal_hmask >> x) & 1 for x in S):
                law_violations.append(f"minimal HitLaw H missed a TRUE set at m={m}, smask={smask}")
            hit_complete_checks += 1
    return {
        "m": m,
        "N": N,
        "proper_H_checked": (1 << N) - 1,
        "proper_H_falsifier_witnesses": proper_falsifiers_checked,
        "maj_law_witnesses_verified": maj_falsifiers_checked,
        "hit_law_witnesses_verified": hit_falsifiers_checked,
        "H_full_complete_S_sweep": 1 << N,
        "minimal_hit_law_H_complete_TRUE_S_checks": hit_complete_checks,
        "minimal_hit_size": half,
        "unique_majority_decision_hitting_set_size": N,
        "law_violations": law_violations,
    }


# ---------------------------------------------------------------------------
# EXACT FINITE GROUND: circuit instances (room-54 convention)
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
# GF(2^u) arithmetic for the affine NW-flavoured generator
# ---------------------------------------------------------------------------
GF2U_MOD = {3: 0b1011, 4: 0b10011}  # x^3+x+1, x^4+x+1


def gf_mul(a, b, u):
    mod = GF2U_MOD[u]
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << u):
            a ^= mod
    return res


# ---------------------------------------------------------------------------
# Fixed generator families: (name, seed_length_bits, list_of_output_strings)
# ---------------------------------------------------------------------------
def generator_families(n):
    N = 1 << n
    fams = []
    # M55-E: full cube
    fams.append(("H_full", n, list(range(N))))
    # M55-B: lexicographic half cube
    fams.append(("H_half", n - 1, list(range(N >> 1))))
    # M55-C: linear subspace, s = ceil(log2 n) + 1, M[i][j] = bit j of i
    s = math.ceil(math.log2(n)) + 1
    M = [i & ((1 << s) - 1) for i in range(n)]  # output coordinate i <- parity(M[i] & seed)
    lin_img = []
    for r in range(1 << s):
        lin_img.append(sum(1 << i for i in range(n) if (M[i] & r).bit_count() & 1))
    fams.append(("H_lin", s, lin_img))
    # M55-D: affine GF(2^u) design with g_parity and g_quad
    u = math.ceil(math.log2(n + 1))
    assert u in GF2U_MOD, "u outside fixed irreducible-polynomial table"
    seed_bits = 2 * u
    def g_parity(z):
        return z.bit_count() & 1

    def g_quad(z):
        return (z.bit_count() & 1) ^ ((z & 1) & ((z >> 1) & 1))

    for gname, gfun in [
        ("H_aff_parity", g_parity),
        ("H_aff_quad", g_quad),
    ]:
        aff_img = []
        for seed in range(1 << seed_bits):
            A = seed & ((1 << u) - 1)
            B = seed >> u
            y = 0
            for c in range(n):
                if gfun(gf_mul(A, c, u) ^ B):
                    y |= 1 << c
            aff_img.append(y)
        fams.append((gname, seed_bits, aff_img))
    return fams


def gf2_rank_and_annihilator(vectors, n):
    """Exact GF(2) rank of the span of `vectors`, plus a nonzero annihilator
    lambda (as an n-bit mask) if rank < n, together with lambda.v for all vectors.
    """
    basis = {}  # pivot bit -> reduced vector
    for v in vectors:
        cur = v
        while cur:
            p = cur.bit_length() - 1
            if p in basis:
                cur ^= basis[p]
            else:
                basis[p] = cur
                break
    rank = len(basis)
    if rank == n:
        return rank, None, None
    # Find nonzero lambda orthogonal to every basis vector via nullspace of basis rows
    pivots = sorted(basis.keys())
    free = [b for b in range(n) if b not in basis]
    # Solve pivot bits in ascending order with free parameter f0 = 1:
    # basis[p] has leading bit p, so lambda_p = sum_{q<p} lambda_q * basis[p]_q.
    f0 = free[0]
    lam = 1 << f0
    for p in sorted(pivots):
        v = basis[p]
        lower = v & ((1 << p) - 1)
        if (lam & lower).bit_count() & 1:
            lam |= 1 << p
    # verify
    if any((lam & v).bit_count() & 1 for v in basis.values()):
        raise RuntimeError("annihilator verification failed")
    vals = sorted({(lam & v).bit_count() & 1 for v in vectors})
    return rank, lam, vals


def adversarial_set_from_H(image_set, n):
    """Exact MajLaw constructive falsifier for a proper image H subset of {0,1}^n."""
    N = 1 << n
    half = N >> 1
    U = set(range(N))
    h = len(image_set)
    if h == N:
        return None
    if h < half:
        comp = sorted(U - image_set)
        S = comp[: half + 1]
        kind = "TRUE_SET_MISSED_BY_H"
    else:
        S = sorted(image_set)[:half]
        kind = "EXACT_HALF_FALSE_SET_ACCEPTED_BY_H_MAJORITY"
    tt = sum(1 << x for x in S)
    return {
        "kind": kind,
        "set_size": len(S),
        "set_tt": tt,
        "exact_count": len(S),
        "exact_majority": 2 * len(S) > N,
        "explicit_list_description_bits": len(S) * n,  # [bits], separate currency
        "truth_table_description_bits": N + 1,          # [bits], separate currency
    }


def evaluate_generator(n, gen_name, seed_bits, image_seeds, inst_rows):
    N = 1 << n
    image_set = set(image_seeds)
    h = len(image_set)
    rows = []
    for inst in inst_rows:
        tt = inst["tt"]
        count = tt.bit_count()
        seed_accepts = sum(1 for y in image_seeds if (tt >> y) & 1)
        distinct_accepts = sum(1 for y in image_set if (tt >> y) & 1)
        est_count = Fraction(N * seed_accepts, len(image_seeds))
        additive_error = abs(est_count - Fraction(count))
        h_vote = 2 * seed_accepts > len(image_seeds)
        u_vote = 2 * count > N
        rows.append({
            "instance": inst["id"],
            "exact_count": count,
            "exact_majority": u_vote,
            "desc_C_bits": inst["d"],
            "seed_accepts": seed_accepts,
            "distinct_image_accepts": distinct_accepts,
            "estimated_count": frac_str(est_count),
            "additive_error_count_units": frac_str(additive_error),
            "additive_error_lt_1": additive_error < 1,
            "majority_vote_matches_exact": h_vote == u_vote,
        })
    adv = adversarial_set_from_H(image_set, n)
    rank = None
    annihilator = None
    parity_disc = None
    if gen_name in ("H_lin", "H_aff_parity"):
        # difference span = span of image_seeds XOR image_seeds[0]
        base = image_seeds[0]
        diffs = [y ^ base for y in image_seeds[1:]]
        rank, lam, vals = gf2_rank_and_annihilator(diffs, n)
        if lam is not None and len(vals) == 1:
            const = vals[0]
            # C_lambda(x) = parity(lambda . x) XOR const; exact count = 2^(n-1), FALSE
            # On the generator image parity(lambda.y) XOR const = 0 everywhere.
            exact_half_count = N >> 1
            est = Fraction(0)
            parity_disc = {
                "lambda_mask": lam,
                "const": const,
                "exact_count": exact_half_count,
                "exact_majority": False,
                "seed_accepts": 0,
                "estimated_count": "0",
                "additive_error_count_units": str(exact_half_count),
                "majority_vote_matches_exact": False,
            }
    return {
        "generator": gen_name,
        "n": n,
        "seed_length_bits": seed_bits,                 # (b) [bits]
        "seed_count_actions": len(image_seeds),        # (c) [actions]
        "hitting_set_size_strings": h,                 # (a) [strings]
        "evaluation_actions": len(image_seeds),        # (c) [actions]
        "q1_desc_C_half": q1(inst_rows[0]["d"]),
        "q2_desc_C_half": q2(inst_rows[0]["d"]),
        "actions_le_q1_half": len(image_seeds) <= q1(inst_rows[0]["d"]),
        "actions_le_q2_half": len(image_seeds) <= q2(inst_rows[0]["d"]),
        "instances": rows,
        "exact_additive_failures": sum(1 for r in rows if not r["additive_error_lt_1"]),
        "exact_majority_failures": sum(1 for r in rows if not r["majority_vote_matches_exact"]),
        "adversarial_falsifier": adv,
        "gf2_image_difference_rank": rank,
        "linear_parity_discriminator": parity_disc,
    }


# ---------------------------------------------------------------------------
# MAIN
# ---------------------------------------------------------------------------
def main():
    exhaustive = [exhaustive_hitting_set_law(m) for m in BUDGET["exhaustive_hitting_set_m_values"]]
    for row in exhaustive:
        if row["law_violations"]:
            identity_failures.append(f"exhaustive m={row['m']}: {row['law_violations'][:3]}")

    circuit_ground = []
    gen_ground = []
    for n in BUDGET["circuit_n_values"]:
        rows = []
        for inst in instances(n):
            tt = inst["tt"]
            count = tt.bit_count()
            expected = 1 << (n - 1)
            tag = inst["tag"]
            if tag == "half":
                exp_count = expected
            elif tag == "plus":
                exp_count = expected + 1
            elif tag == "minus":
                exp_count = expected - 1
            else:
                xstar = inst["xstar"]
                exp_count = expected + (1 if (xstar.bit_count() & 1) == 0 else -1)
            if count != exp_count:
                identity_failures.append(f"instance {inst['id']}: count {count} != {exp_count}")
            rows.append({
                "id": inst["id"],
                "def": inst["def"],
                "tag": tag,
                "tt": tt,
                "count": count,
                "expected_count": exp_count,
                "exact_majority": 2 * count > (1 << n),
                "d": desc_C(n, tag),
                "q1": q1(desc_C(n, tag)),
                "q2": q2(desc_C(n, tag)),
            })
        circuit_ground.append({
            "n": n,
            "N": 1 << n,
            "half_count": 1 << (n - 1),
            "instances": [{k: v for k, v in r.items() if k != "tt"} for r in rows],
        })
        for gen_name, seed_bits, image_seeds in generator_families(n):
            g = evaluate_generator(n, gen_name, seed_bits, image_seeds, rows)
            gen_ground.append(g)
            if g["adversarial_falsifier"] is None:
                # H = U: must have 0 failures on all 35 instances
                if g["exact_additive_failures"] or g["exact_majority_failures"]:
                    identity_failures.append(f"H_full n={n}: unexpected finite failure")

    elapsed = time.perf_counter() - T0
    budget_aborted = elapsed > WALL_CAP
    status = "BUDGET_ABORTED" if budget_aborted else "OK"
    if identity_failures:
        status = "IDENTITY_FAILURE"

    results = {
        "room": 55,
        "status": status,
        "budget_aborted": budget_aborted,
        "wall_time_s": round(elapsed, 6),
        "identity_failures_count": len(identity_failures),
        "identity_failures": identity_failures[:20],
        "BUDGET": BUDGET,
        "SHADOW_TEST": SHADOW_TEST,
        "exhaustive_hitting_set_law": exhaustive,
        "circuit_ground": circuit_ground,
        "generator_ground": gen_ground,
        "summary": {
            "exhaustive_m_values": BUDGET["exhaustive_hitting_set_m_values"],
            "total_proper_H_checked": sum(r["proper_H_checked"] for r in exhaustive),
            "total_maj_law_witnesses_verified": sum(r["maj_law_witnesses_verified"] for r in exhaustive),
            "circuit_instances": sum(len(c["instances"]) for c in circuit_ground),
            "generator_runs": len(gen_ground),
            "generator_instance_evaluations": sum(len(g["instances"]) for g in gen_ground),
            "generator_additive_failures_total": sum(g["exact_additive_failures"] for g in gen_ground),
            "generator_majority_failures_total": sum(g["exact_majority_failures"] for g in gen_ground),
            "adversarial_falsifiers_constructed": sum(1 for g in gen_ground if g["adversarial_falsifier"] is not None),
            "linear_parity_discriminators": sum(1 for g in gen_ground if g["linear_parity_discriminator"] is not None),
            "unique_majority_decision_hitting_set": "H = {0,1}^n, h = 2^n (MajLaw); minimal one-sided hitter has h = 2^(n-1) (HitLaw)",
            "crossing_atoms": 0,
        },
    }

    out = Path(__file__).with_name("newmath_55_ground_results.json")
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"status={status} elapsed={elapsed:.3f}s identity_failures={len(identity_failures)} "
          f"proper_H={results['summary']['total_proper_H_checked']} "
          f"instances={results['summary']['circuit_instances']} "
          f"generator_runs={results['summary']['generator_runs']}")
    return results


if __name__ == "__main__":
    main()
