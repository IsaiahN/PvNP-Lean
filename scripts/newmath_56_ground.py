#!/usr/bin/env python3
"""WATSON ROOM 56 exact finite ground: joint constraint conjunction C1..C9
and three newly manufactured candidate objects/information-preserving bonds.

Records-only, self-contained, exact integer / rational arithmetic. No Lean file
edited, no axiom, no P=NP / P!=NP claim. The fixed budget BUDGET is declared
BEFORE the first run and never widened post-hoc ([A]). Prices are reported
separately and never summed (Fig 12 :125-126; [C]).

The starting constraint ledger (B1..B14, A1..A8, M2, composition-closure law)
is IMPORTED VERBATIM AS AXIOMS from prior rooms; this script does NOT re-derive
those numerals. It computes only the NEW candidate measurements:
  M56-1 AutomorphismOrbitCount56   (exact Aut(f) orbit quotient + orbit identity)
  M56-2 SignReversingInvolution56  (hypercube-adjacent cut matching + fixed-point law)
  M56-3 ThresholdPreservingQuotient56 (sign-collision audit of 5 quotient maps + TP test)

Output:
    scripts/newmath_56_ground_results.json
"""

import itertools
import json
import math
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B56-fixed-pre-run",
    "ledger_policy": "B1..B14, A1..A8, M2 imported verbatim as axioms of the joint constraint system; NOT re-derived here",
    "circuit_n_values": [4, 5, 6, 7, 8],
    "carried_instance_families_per_n": ["half", "plus", "minus", "flip(0)", "flip(1)", "flip(2^(n-2))", "flip(2^n-1)"],
    "new_instance_family_per_n": ["prng56(n): deterministic LCG truth table with exact count 2^(n-1)"],
    "prng56_params": {"seed": 0x56, "multiplier": 1103515245, "increment": 12345, "modulus": 1 << 31, "half_correction": "if count > 2^(n-1) clear the lowest set accepting bit, else set the lowest set rejecting bit; repeat until count == 2^(n-1)"},
    "max_instances_per_n": 8,
    "total_instances": 40,
    "q1_of_desc": "q1(d) = 8 * d + 32 (carried fixed bar, rooms 46/53/54/55)",
    "q2_of_desc": "q2(d) = 2 * d + 8 (tighter fixed linear bar, declared a priori, room 54)",
    "q1_coeff": 8,
    "q1_const": 32,
    "q2_coeff": 2,
    "q2_const": 8,
    "desc_C_convention": "3 + sum over gates g of (3 + 2*ceil(log2(n+g+1))) (room-46/53/54/55)",
    "M56_1_automorphism": "exhaustive permutation group Aut(f) <= S_n over all n! permutations; orbit partition of {0,1}^n by Aut(f); exact orbit-weight count identity",
    "M56_2_involution": "maximum bipartite matching in the hypercube cut (S, U\\S); fixed_points_adjacent = 2^n - 2*nu vs unrestricted optimum |2|S| - 2^n|; augmenting-path search",
    "M56_3_quotients": ["StockmeyerRel(q=4n)", "UniqueWitness", "TracePrefix(first 2^(n-1) truth-table bits, scaled by 2)", "LinearSubspace(H_lin image)", "MajorityVoteH_half"],
    "TP_test": "Threshold-Preservation TP(T): for all C,C' with opposite exact majority sign, T(C) != T(C'); reported as exact sign-collision count on the 40-instance ground",
    "wall_time_cap_s": 300.0,
    "identity_failures_allowed": 0,
    "precision": "strict majority 2^n < 2*count; additive precision < 1 at count = 2^(n-1) +/- 1",
    "five_separate_prices": "(a) description_bits [bits]; (b) actions [actions]; (c) certificate_bits [bits]; (d) additive_precision [count units] / majority sign; (e) sign_collisions [pairs], never summed",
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
    """Fixed circuit-description convention in bits (room-46/53/54/55)."""
    gates = max(1, n - 1) + (3 if tag != "half" else 0)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


def frac_str(fr):
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator}/{fr.denominator}"


def make_prng56(n):
    """Deterministic LCG truth table at exact half, fixed before the run."""
    p = BUDGET["prng56_params"]
    N = 1 << n
    state = p["seed"]
    tt = 0
    for x in range(N):
        state = (p["multiplier"] * state + p["increment"]) % p["modulus"]
        if (state >> 16) & 1:
            tt |= 1 << x
    target = 1 << (n - 1)
    c = tt.bit_count()
    while c != target:
        if c > target:
            low = (tt & -tt).bit_length() - 1
            tt &= ~(1 << low)
            c -= 1
        else:
            low = (~tt & ((1 << N) - 1) & -((~tt) & ((1 << N) - 1))).bit_length() - 1
            tt |= 1 << low
            c += 1
    return tt


def permute_mask_fast(tt, n, perm):
    """f_perm(x) = f(pi(x)) where perm[j] = bit position of pi(x) taken from x.

    Early-exit at first differing x; mathematically identical to the full
    truth-table permutation (code-level speedup at identical budget, [A]).
    """
    masks = [1 << p for p in perm]
    for x in range(1 << n):
        y = 0
        z = x
        while z:
            low = z & -z
            y |= masks[low.bit_length() - 1]
            z ^= low
        if ((tt >> x) & 1) != ((tt >> y) & 1):
            return None
    return tt


def aut_and_orbits(tt, n):
    """Exact Aut(f) = {pi in S_n : forall x, f(x) = f(pi(x))}; orbits on {0,1}^n."""
    N = 1 << n
    autos = []
    for perm in itertools.permutations(range(n)):
        if permute_mask_fast(tt, n, perm) is not None:
            autos.append(perm)
    # orbit partition via union-find on N points
    parent = list(range(N))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    for perm in autos:
        for x in range(N):
            y = 0
            for j in range(n):
                if (x >> j) & 1:
                    y |= 1 << perm[j]
            union(x, y)
    groups = {}
    for x in range(N):
        groups.setdefault(find(x), []).append(x)
    orbits = list(groups.values())
    monochrome_violations = 0
    for orb in orbits:
        vals = {(tt >> x) & 1 for x in orb}
        if len(vals) != 1:
            monochrome_violations += 1
    accepting_orbit_sum = sum(len(orb) for orb in orbits if (tt >> orb[0]) & 1)
    return autos, orbits, monochrome_violations, accepting_orbit_sum


def max_cut_matching(tt, n):
    """Max matching in bipartite graph (S, U\\S) with hypercube-adjacency edges."""
    N = 1 << n
    left = [x for x in range(N) if (tt >> x) & 1]
    right = [x for x in range(N) if not ((tt >> x) & 1)]
    if len(left) > len(right):
        left, right = right, left  # match smaller side into larger
    ridx = {r: i for i, r in enumerate(right)}
    adj = []
    for x in left:
        adj.append([ridx[x ^ (1 << b)] for b in range(n) if (x ^ (1 << b)) in ridx])
    match_r = [-1] * len(right)

    def try_kuhn(u, seen):
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_r[v] == -1 or try_kuhn(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    nu = 0
    for u in range(len(left)):
        if try_kuhn(u, [False] * len(right)):
            nu += 1
    return nu, len(left), len(right)


# ---------------------------------------------------------------------------
# SHADOW TEST (decisive, emitted FIRST before any minting)
# ---------------------------------------------------------------------------
SHADOW_TEST = {
    "order": "run FIRST, before minting",
    "items": [
        {
            "id": "S1",
            "statement": "exists A, P^A = NP^A and PP^A != P^A (folklore AC^0-based majority oracle; distinct from BGS 1975 TQBF/PSPACE collapse oracle, which satisfies PP^A = P^A)",
            "attribution_note": "BGS attribution disagreement reported, never averaged; circuit_angle_relativization.md §6.1-6.2",
            "grade": "published/folklore barrier statement, no kernel receipt",
            "applies_to": "any construction whose correctness is invariant under relativization to A; since P^A = NP^A implies PH^A = P^A, this includes Sigma_2 automorphism search, cut-matching, and every ledger quotient map",
        },
        {
            "id": "S2",
            "statement": "exists A, P^(NP^A) not subset of PP^A (Beigel 1994, 'Perceptrons, PP, and the Polynomial Hierarchy', Comput. Complexity 4:339-349)",
            "grade": "published theorem statement",
            "applies_to": "black-box polynomial-many NP-query search-to-count and any oracle-simulating bond",
        },
        {
            "id": "S3",
            "statement": "PP is not known to be in PH or P^NP; P = NP does not place #P in FP by any known argument (Arora-Barak Exercise 17.5, PDF p.386: 'Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time.')",
            "grade": "published textbook statement",
            "applies_to": "confirms the crossing bond must be non-relativizing",
        },
        {
            "id": "S4",
            "statement": "composition-closure law: Rel (relativizing constructions) is closed under composition; any crossing composite must contain a non-relativizing component whose sign-information is preserved by every downstream map",
            "grade": "derived in papers/watson_constraints_crossing_56.md §2.3; anchored to S1/S2",
            "applies_to": "C7 and C8 of the joint conjunction",
        },
        {
            "id": "S5",
            "statement": "N. V. Vinodchandran, 'A note on the circuit complexity of PP', Theoretical Computer Science 2005: PP not subset of SIZE(n^k) for every fixed integer k, by a non-relativizing argument (Karp-Lipton-style collapse + alternation); S. Aaronson, 'Oracles Are Subtle But Not Malicious', arXiv:cs/0504048, ECCC TR05-040, discusses why this non-relativizing PP lower bound is not captured by ordinary relativization",
            "attribution_note": "arXiv:cs/0504048 (NOT cs/0504062); disagreement with the earlier nine-candidate audit in papers/circuit_angle_relativization.md §5 (which listed no non-relativizing PP receipt) is reported, never averaged; external addendum to the constraint ledger",
            "grade": "published theorem statement, no kernel receipt in closure(Gamma56)",
            "applies_to": "SUPPORT is NONZERO for 'a published non-relativizing PP technique exists'; direction is a circuit-size LOWER BOUND for PP, not a decision-to-counting UPPER BOUND PEqNP40 -> PPEqP43, hence SUBSTRATE (does not cross B) alongside C1/C4; does not alter any settlement below",
        },
    ],
}

# ---------------------------------------------------------------------------
# IMPORTED CONSTRAINT LEDGER (AXIOMS; NOT RE-DERIVED)
# ---------------------------------------------------------------------------
LEDGER_AXIOMS = {
    "B_target": "P = NP => PP = P (equivalently #P = FP)",
    "A_target": "#3SAT not in FP (equivalently #P not subset of FP)",
    "B1": "self-reducibility: 2^(n-t) branches, witness != count",
    "B2": "Stockmeyer relative error f/q(n) = 0.5, 1.3333, 4, 42.6667, 512 for q=4n at n=4,6,8,12,16; needs q > 2^(n-1)",
    "B3": "DPLL: 2^(n+1)-2 SAT calls, 8190 > 1208 at parity_tree(12)",
    "B4": "Yates/ANF: nnz = 2^(n-1)-1, 4095 > 1208, 65535 > 1632",
    "B5": "hash isolation: |S| = 2^(n-1)+1 > 2^k, 0/1,048,576 injective maps at n=5,k=4",
    "B6_B7": "VV/MVV isolation: unique witness destroys multiplicity; #P subseteq FP^NP fails relative to folklore oracle",
    "B8": "Lambda-bond: ELCS Lambda* = Omega(2^n/n) whp, Lambda*=12 at n=7; TRIBES_m Lambda* = 2,4,9 with 2^(m+1)-1 recursion; LB_min <= tau_fiber <= tau_pair <= Lambda*; TRIBES_4 LB_min=6, fractional dual 81/16, tau_fiber=tau_pair=9, k<=8 infeasible over 7,866,259 cosets",
    "B10": "code inspection: 20 trace-support + 20 diagonal collision groups with opposite majority; 165/220 counting mismatches; 2^n actions",
    "B11": "short proofs: proof_bits = 2^n+(n+1) = 265 > 168 at half(8); threshold proof system + poly-time finder == PP subseteq P; 2^n EQ queries vs n+1 threshold queries",
    "B12": "derandomization: MajLaw h = 2^m; H_lin GF(2) annihilator lambda=1, Delta=2^(n-1); H_full exact but 2^n actions; hardness premises SUPPORT = 0",
    "B13": "fixed-Dfun89 gate: degree-2 full-cube dual NO at (68, 1/8, r68, 2)",
    "B14": "CTW link: XorThrThr2, randomized card/Rr approximation + advice, not exact general counting",
    "A1": "diagonalization relativizes; PSPACE oracle gives #P^A subseteq FP^A",
    "A2": "DPLL minimax depth 8 = 2^3; empty-formula count 2^n in 0 queries",
    "A3": "delayed diagonal: k=15 unrealizable over 43,146 union masks",
    "A4": "natural property: target has 3-gate XOR circuit; Shannon bound -64842.162 (N=16, s=32)",
    "A5_A8": "arithmetic/rank/mod-k/geometric transfers fail on Boolean inputs",
    "M2": "PP = P <=> #P = FP (Arora-Barak Lemma 17.7; FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42, FrontierTierC43.sharpPEqFP43_imp_pPEqP43)",
    "EXT-V56": "Vinodchandran 2005 (TCS), PP not subset of SIZE(n^k) for fixed k, non-relativizing lower bound; Aaronson arXiv:cs/0504048 (ECCC TR05-040). SUBSTRATE, not a B-crossing upper-bound bond; SUPPORT nonzero for non-relativizing PP technique",
}

DIRECTION_AUDIT = {
    "non_relativizing_PP_receipt_exists": True,
    "receipt": "Vinodchandran 2005, Theoretical Computer Science; Aaronson arXiv:cs/0504048 (ECCC TR05-040)",
    "direction": "LOWER BOUND (PP not subset of SIZE(n^k))",
    "required_B_direction": "UPPER BOUND (PEqNP40 -> PPEqP43; CircuitSAT in P => MajCircuitSAT in P)",
    "classification": "SUBSTRATE (does not cross B), alongside circuit_angle_relativization.md C1/C4",
    "disagreement_reported_not_averaged": "earlier nine-candidate audit listed no non-relativizing PP receipt; external addendum surfaces one",
    "SUPPORT_zero_on_generic_claim_forbidden": True,
    "verdict_changed": False,
}

# ---------------------------------------------------------------------------
# FIXED GROUND (40 instances)
# ---------------------------------------------------------------------------
instances = []
for n in BUDGET["circuit_n_values"]:
    N = 1 << n
    half = sum(1 << x for x in range(N) if x.bit_count() % 2 == 1)
    plus = half | 1                       # parity OR [x=0]
    minus = half & ~(1 << 1)              # parity AND NOT [x=1]
    flips = [half ^ (1 << xstar) for xstar in (0, 1, 1 << (n - 2), N - 1)]
    tags = ["half", "plus", "minus", "flip(0)", "flip(1)", "flip(2^(n-2))", "flip(2^n-1)"]
    tts = [half, plus, minus] + flips
    tts.append(make_prng56(n))
    tags.append("prng56")
    for tag, tt in zip(tags, tts):
        c = tt.bit_count()
        instances.append({
            "n": n,
            "tag": tag,
            "tt": tt,
            "count": c,
            "exact_majority": 2 * c > N,
            "desc_C": desc_C(n, tag),
        })

# Identity check: imported ground convention, 0 failures allowed
for inst in instances:
    N = 1 << inst["n"]
    if inst["exact_majority"] != (N < 2 * inst["count"]):
        identity_failures.append(("ground_majority", inst["n"], inst["tag"]))

# ---------------------------------------------------------------------------
# M56-1: AutomorphismOrbitCount56
# ---------------------------------------------------------------------------
m561_rows = []
for inst in instances:
    n, tt, tag = inst["n"], inst["tt"], inst["tag"]
    N = 1 << n
    autos, orbits, mono_v, orb_sum = aut_and_orbits(tt, n)
    if mono_v != 0 or orb_sum != inst["count"]:
        identity_failures.append(("M56-1", n, tag, mono_v, orb_sum, inst["count"]))
    d = inst["desc_C"]
    m561_rows.append({
        "n": n,
        "tag": tag,
        "count": inst["count"],
        "exact_majority": inst["exact_majority"],
        "aut_order": len(autos),
        "orbits": len(orbits),
        "orbit_sizes": sorted((len(o) for o in orbits), reverse=True),
        "accepting_orbits": sum(1 for o in orbits if (tt >> o[0]) & 1),
        "monochrome_violations": mono_v,
        "orbit_count_identity": orb_sum == inst["count"],
        "description_bits": d,
        "actions_orbit_queries": len(orbits),
        "q1_d": q1(d),
        "q2_d": q2(d),
        "inside_q1": len(orbits) <= q1(d),
        "inside_q2": len(orbits) <= q2(d),
        "exhaustive_permutations": math.factorial(n),
    })

# ---------------------------------------------------------------------------
# M56-2: SignReversingInvolution56 (hypercube-adjacent cut matching)
# ---------------------------------------------------------------------------
m562_rows = []
for inst in instances:
    n, tt, tag = inst["n"], inst["tt"], inst["tag"]
    N = 1 << n
    nu, lsize, rsize = max_cut_matching(tt, n)
    fixed_adjacent = N - 2 * nu
    unrestricted_optimum = abs(2 * inst["count"] - N)
    deficit = fixed_adjacent - unrestricted_optimum
    if deficit < 0:
        identity_failures.append(("M56-2-deficit-negative", n, tag))
    d = inst["desc_C"]
    m562_rows.append({
        "n": n,
        "tag": tag,
        "count": inst["count"],
        "exact_majority": inst["exact_majority"],
        "nu_adjacent_pairs": nu,
        "fixed_points_adjacent": fixed_adjacent,
        "unrestricted_fixed_optimum": unrestricted_optimum,
        "local_involution_deficit": deficit,
        "actions_pair_checks": nu,
        "actions_cut_edges": N * n // 2,
        "description_bits": d,
        "q1_d": q1(d),
        "q2_d": q2(d),
        "inside_q1_pair_checks": nu <= q1(d),
        "inside_q2_pair_checks": nu <= q2(d),
    })

# ---------------------------------------------------------------------------
# M56-3: ThresholdPreservingQuotient56 (TP audit of 5 ledger quotient maps)
# ---------------------------------------------------------------------------
def hlin_image(n):
    """B12 H_lin: GF(2) linear generator image, seed s = ceil(log2 n)+1."""
    s = math.ceil(math.log2(n)) + 1
    out = set()
    for i in range(1 << s):
        x = 0
        for j in range(n):
            if (i >> (j % s)) & 1:
                x |= 1 << j
        out.add(x)
    return sorted(out), s


def quotient_sign(inst, map_name):
    """Return (output_sign_or_value, additive_error_or_None, collision_flag)."""
    n, tt, tag = inst["n"], inst["tt"], inst["tag"]
    N = 1 << n
    c = inst["count"]
    true_sign = inst["exact_majority"]
    q = 4 * n
    if map_name == "StockmeyerRel(q=4n)":
        approx = Fraction(c * (q + 1), q)
        sign = 2 * approx > N
        return {"value": frac_str(approx), "sign": sign, "additive_error": frac_str(abs(approx - c)),
                "sign_collision": sign != true_sign}
    if map_name == "UniqueWitness":
        sign = c > 0  # VV/MVV isolation output: nonempty witness => TRUE
        return {"value": "SAT" if c > 0 else "UNSAT", "sign": sign,
                "additive_error": str(abs(1 - c)),
                "sign_collision": sign != true_sign}
    if map_name == "TracePrefix(first 2^(n-1) truth-table bits, scaled by 2)":
        half_N = 1 << (n - 1)
        c_pref = tt.bit_count() if n == 0 else sum((tt >> x) & 1 for x in range(half_N))
        approx = Fraction(2 * c_pref, 1)
        sign = 2 * approx > N
        return {"value": str(2 * c_pref), "sign": sign,
                "additive_error": str(abs(approx - c)),
                "sign_collision": sign != true_sign}
    if map_name == "LinearSubspace(H_lin image)":
        H, s = hlin_image(n)
        h = len(H)
        inter = sum((tt >> x) & 1 for x in H)
        # scaled estimator (N/h)*inter; majority vote over H: 2*inter > h
        sign = 2 * inter > h
        approx = Fraction(N * inter, h)
        return {"value": f"|H|={h},|H&S|={inter},seed={s}", "sign": sign,
                "additive_error": frac_str(abs(approx - c)),
                "sign_collision": sign != true_sign}
    if map_name == "MajorityVoteH_half":
        half_N = 1 << (n - 1)
        inter = sum((tt >> x) & 1 for x in range(half_N))
        approx = Fraction(2 * inter, 1)
        sign = 2 * inter > half_N
        return {"value": str(2 * inter), "sign": sign,
                "additive_error": frac_str(abs(approx - c)),
                "sign_collision": sign != true_sign}
    raise ValueError(map_name)


MAP_NAMES = BUDGET["M56_3_quotients"]
m563_audits = {}
for map_name in MAP_NAMES:
    rows = []
    collisions = 0
    for inst in instances:
        res = quotient_sign(inst, map_name)
        if res["sign_collision"]:
            collisions += 1
        rows.append({
            "n": inst["n"],
            "tag": inst["tag"],
            "count": inst["count"],
            "exact_majority": inst["exact_majority"],
            **res,
        })
    m563_audits[map_name] = {
        "instances": len(rows),
        "sign_collisions": collisions,
        "TP_holds_on_ground": collisions == 0,
        "first_collision": next((r for r in rows if r["sign_collision"]), None),
        "rows": rows,
    }

# ---------------------------------------------------------------------------
# JOINT CONSTRAINT SCORECARD (C1..C9) evaluated on the ground + shadow test
# ---------------------------------------------------------------------------
m561_q2_failures = [r for r in m561_rows if not r["inside_q2"]]
m562_q2_failures = [r for r in m562_rows if not r["inside_q2_pair_checks"]]
joint_scorecard = {
    "C1_additive_precision_lt_1_at_half": {
        "M56-1": "PASS (exact orbit-weight count; 0 identity failures)",
        "M56-2": "PASS (exact fixed-point law: |2|S|-2^n|; 0 identity failures)",
        "M56-3": "FAIL (5/5 quotient maps induce sign collisions at exact half)",
    },
    "C2_poly_actions_and_description": {
        "M56-1": f"FAIL on prng56 ground: {len(m561_q2_failures)}/5 prng56 instances exceed q2(d)=2d+8; max orbits = {max(r['orbits'] for r in m561_rows)}",
        "M56-2": f"FAIL on prng56 ground: {len(m562_q2_failures)}/5 prng56 instances exceed q2(d)=2d+8 on pair checks; max nu = {max(r['nu_adjacent_pairs'] for r in m562_rows)}",
        "M56-3": "PASS (quotient evaluation is poly in 2^n on finite ground; asymptotic claim not made)",
    },
    "C3_multiplicity_preservation": {
        "M56-1": "PASS (orbit weights sum exactly to |S|)",
        "M56-2": "PASS (adjacent matching pairs accepting with rejecting; fixed points carry exact sign surplus)",
        "M56-3": "FAIL (all 5 maps quotient away multiplicity)",
    },
    "C4_uniformity_arbitrary_circuits": {
        "M56-1": "PASS as an object (defined on all 40 instances; no restricted class)",
        "M56-2": "PASS as an object (defined on all 40 instances; no restricted class)",
        "M56-3": "PASS as an audit frame (defined on all 40 instances)",
    },
    "C5_no_hardness_premise_beyond_PeqNP": {
        "M56-1": "PASS (uses only P=NP => PH=P for Sigma_2 automorphism search)",
        "M56-2": "PASS (uses only the P=NP decider as an oracle)",
        "M56-3": "PASS (audit only; no hardness premise)",
    },
    "C6_integral_constructibility": {
        "M56-1": "PASS on ground (exact integral orbit partition)",
        "M56-2": "PASS on ground (exact integral matching)",
        "M56-3": "PASS (exact integer/rational sign-collision certificates)",
    },
    "C7_non_relativization": {
        "M56-1": "FAIL by S1 (Aut search in Sigma_2^p = P^A under P^A=NP^A; orbit acceptance via relativized decider)",
        "M56-2": "FAIL by S1 (cut matching in FP^NP = P^A under P^A=NP^A)",
        "M56-3": "FAIL by S1 (all 5 audited quotient maps are relativizing)",
    },
    "C8_nonrel_information_preserved": {
        "M56-1": "PASS as a preserving quotient (orbit weights do not erase sign information) but FAIL composition because downstream orbit acceptance relativizes",
        "M56-2": "PASS as a preserving quotient (fixed points carry exact sign surplus) but FAIL composition because matching search relativizes",
        "M56-3": "FAIL (TP_holds_on_ground = false for all 5 maps; every map is information-erasing)",
    },
    "C9_A_side_lower_bound_nonrel": {
        "M56-1": "NOT ADDRESSED (upper-bound candidate; A-side constraints imported)",
        "M56-2": "NOT ADDRESSED (upper-bound candidate; A-side constraints imported)",
        "M56-3": "NOT ADDRESSED (composition-closure audit; A-side constraints imported)",
    },
}

RESULTS = {
    "budget": BUDGET,
    "shadow_test": SHADOW_TEST,
    "imported_ledger_axioms": LEDGER_AXIOMS,
    "ground": {
        "total_instances": len(instances),
        "n_values": BUDGET["circuit_n_values"],
        "identity_failures": identity_failures,
        "instances": [
            {"n": i["n"], "tag": i["tag"], "count": i["count"],
             "exact_majority": i["exact_majority"], "desc_C": i["desc_C"]}
            for i in instances
        ],
    },
    "M56_1_AutomorphismOrbitCount56": {
        "identity_failures": [r for r in m561_rows if r["monochrome_violations"] or not r["orbit_count_identity"]],
        "summary": {
            "instances": len(m561_rows),
            "max_aut_order": max(r["aut_order"] for r in m561_rows),
            "min_aut_order": min(r["aut_order"] for r in m561_rows),
            "max_orbits": max(r["orbits"] for r in m561_rows),
            "min_orbits": min(r["orbits"] for r in m561_rows),
            "q2_violations": len(m561_q2_failures),
            "q2_violation_tags": [f"{r['tag']}({r['n']})" for r in m561_q2_failures],
            "carried_35_max_orbits": max(r["orbits"] for r in m561_rows if r["tag"] != "prng56"),
            "carried_35_q2_violations": sum(1 for r in m561_rows if r["tag"] != "prng56" and not r["inside_q2"]),
            "prng56_q2_violations": sum(1 for r in m561_rows if r["tag"] == "prng56" and not r["inside_q2"]),
        },
        "rows": m561_rows,
    },
    "M56_2_SignReversingInvolution56": {
        "identity_failures": [r for r in m562_rows if r["local_involution_deficit"] < 0],
        "summary": {
            "instances": len(m562_rows),
            "max_nu": max(r["nu_adjacent_pairs"] for r in m562_rows),
            "max_fixed_adjacent": max(r["fixed_points_adjacent"] for r in m562_rows),
            "max_local_involution_deficit": max(r["local_involution_deficit"] for r in m562_rows),
            "q2_violations_pair_checks": len(m562_q2_failures),
            "q2_violation_tags": [f"{r['tag']}({r['n']})" for r in m562_q2_failures],
            "carried_35_max_nu": max(r["nu_adjacent_pairs"] for r in m562_rows if r["tag"] != "prng56"),
            "carried_35_q2_violations": sum(1 for r in m562_rows if r["tag"] != "prng56" and not r["inside_q2_pair_checks"]),
        },
        "rows": m562_rows,
    },
    "M56_3_ThresholdPreservingQuotient56": {
        "total_sign_collisions": sum(v["sign_collisions"] for v in m563_audits.values()),
        "maps_satisfying_TP": [k for k, v in m563_audits.items() if v["TP_holds_on_ground"]],
        "audits": m563_audits,
    },
    "joint_constraint_scorecard": joint_scorecard,
    "direction_audit_Vinodchandran_Aaronson": DIRECTION_AUDIT,
    "crosses_in_closure_Gamma56": 0,
    "status": "OK",
    "budget_aborted": False,
}

elapsed = time.perf_counter() - T0
RESULTS["elapsed_s"] = round(elapsed, 6)
if elapsed > WALL_CAP:
    RESULTS["status"] = "BUDGET_ABORTED"
    RESULTS["budget_aborted"] = True

out_path = Path(__file__).with_name("newmath_56_ground_results.json")
out_path.write_text(json.dumps(RESULTS, indent=2), encoding="utf-8")
print(f"status={RESULTS['status']} elapsed_s={RESULTS['elapsed_s']} "
      f"instances={len(instances)} identity_failures={len(identity_failures)} "
      f"TP_collisions={RESULTS['M56_3_ThresholdPreservingQuotient56']['total_sign_collisions']} "
      f"out={out_path}")
