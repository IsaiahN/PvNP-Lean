#!/usr/bin/env python3
"""WATSON ROOM 57 exact finite ground: injectivity of explicit poly(n)
SAT-decision query families on the exact count #SAT(phi) of 3-CNF formulas.

Records-only, self-contained, exact integer / Fraction arithmetic. No Lean file
edited, no axiom, no P=NP / P!=NP claim. The fixed budget BUDGET is declared
BEFORE the first run and never widened post-hoc ([A]). Prices are reported
separately and never summed (Fig 12 :125-126; [C]).

The script measures, for 8 explicitly declared query families, exact collision
pairs: unordered pairs {phi, psi} with #SAT(phi) != #SAT(psi) but identical
answer vector (D(q_1(phi)), ..., D(q_m(phi))). It emits exact collision
witnesses, restricted-class injectivity laws, identity checks, action / query-
description / count-precision / collision-price columns, and a [B] search-only
greedy diagnostic. No candidate's survival is manufactured; the ground decides
(Fig 2 :45, Fig 9 :60).

Output:
    scripts/newmath_57_ground_results.json
"""

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B57-fixed-pre-run",
    "formula_class": "3-CNF: clauses of exactly 3 literals on 3 distinct variables, no duplicate formula",
    "n_values": [3, 4, 5, 6],
    "B1_exhaustive_n3": "ALL 2^8 = 256 formulas over the 8 distinct-literal 3-clauses on 3 variables",
    "B2_exhaustive_n4_le2": "ALL formulas with <= 2 clauses over the 32 distinct-literal 3-clauses on 4 variables (1 + 32 + 496 = 529)",
    "B3_sampled_formulas_per_n": {"4": 512, "5": 512, "6": 512},
    "B3_sample_seed": 145931,
    "B3_sample_prng": "SplitMix64: state=(state+0x9e3779b97f4a7c15) mod 2^64; z=((state^(state>>30))*0xbf58476d1ce4e5b9) mod 2^64; z=((z^(z>>27))*0x94d049bb133111eb) mod 2^64; z=z^(z>>31); draw = z % range",
    "B3_max_clauses_per_sampled_formula": 24,
    "query_families": [
        "Q1 VarFixMarginal57",
        "Q2 VarPairFix57",
        "Q3 VarIdentifyQuotient57",
        "Q4 ClauseAdditionMarker57",
        "Q5 SelfProductThreshold57",
        "Q6 WeightParameterized57",
        "Q7 SyntaxClauseCount57",
        "Q8 FullTruthTablePoint57",
    ],
    "Q4_cardinality_thresholds": "popcount(x) >= t for t = 1..n",
    "Q5_self_product_params": "k in {2,3}, c in {1,2,3,4,8,16}; query answer = (count^k >= c^k) = (count >= c)",
    "Q6_binary_weight_probes": "A_n = {0, 2^n-1} union {1<<i} union {(2^n-1)^(1<<i)} for i in 0..n-1",
    "fixed_action_bars": "q1(d) = 8*d + 32 (carried bar, rooms 46/53/54/55/56); q2(d) = 2*d + 8 (tighter a-priori bar, room 54)",
    "q1_coeff": 8, "q1_const": 32,
    "q2_coeff": 2, "q2_const": 8,
    "desc_3cnf_convention": "desc(phi) = 3 + ceil(log2(n+1)) + |phi|*(3 + 3*(1 + ceil(log2(2*n+1)))) [bits]: header, opcode, and 3 signed-literal indices",
    "collision_definition": "unordered pair {phi, psi} in one population with #SAT(phi) != #SAT(psi) and identical answer vector",
    "four_separate_prices": "(a) query_count m [actions], (b) query_description_bits [bits], (c) count_precision [count units, exact integer #SAT], (d) collision_pairs [pairs], never summed",
    "identity_failures_allowed": 0,
    "wall_time_cap_s": 300.0,
    "pigeonhole_filter_cap_m": 24,
    "B4_search_diagnostic": "greedy query selection over the union of Q1,Q2,Q3,Q4,Q6 (Q8 exponential point queries EXCLUDED), max 20 steps, sample_n4 only; [B] SEARCH ONLY, never a proof obligation and never a budget re-widening",
    "B4_greedy_max_steps": 20,
    "B5_boundary_probe": "from each sample, report up to 3 formulas whose counts bracket 2^(n-1) (below/equal/above); [B] search diagnostic only, never added to the population",
    "refusals_booked_before_run": [
        "(i) a relativizing fixed/adaptive poly(n) SAT-decision query reduction is REFUTED by the folklore oracle P^A = NP^A, PP^A != P^A and Beigel 1994 P^{NP} not subset PP (NOVELTY = 0; INERTNESS-RelativizingQueryDesign57)",
        "(ii) finite-population zero collisions are SURVIVES-FINITE on that population only, never a uniform injectivity theorem for arbitrary 3-CNF",
        "(iii) syntax-indexed success on 3CNF_3 (count = 8 - |phi|) is NOT a uniform poly(n) query family; it dies on 3CNF_4",
        "(iv) 2^n point queries determine the full truth table but violate the fixed linear action bars",
        "(v) pigeonhole and Monty-Hall fractional coverage are filters/search diagnostics, never verdicts (Fig 9 :60; [B])",
        "(vi) exact integer arithmetic only; no tolerance widened after any number; no sliderule re-dial",
        "(vii) finite ground is not an asymptotic proof or a kernel receipt; no P=NP or P!=NP claim",
    ],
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


def desc_3cnf(n, k):
    """Fixed description-bits convention, declared in BUDGET."""
    lit_bits = 1 + math.ceil(math.log2(2 * n + 1))
    return 3 + math.ceil(math.log2(n + 1)) + k * (3 + 3 * lit_bits)


def ceil_log2(x):
    return 0 if x <= 1 else (x - 1).bit_length()


def fmt_frac(fr):
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator}/{fr.denominator}"


# ---------------------------------------------------------------------------
# Exact 3-CNF syntax and truth-table arithmetic
# ---------------------------------------------------------------------------
def all_3clauses(n):
    """Canonical clauses: 3 distinct literals on 3 distinct variables.
    A literal is (var, sign), sign=1 for x_v, sign=0 for not x_v.
    The clause is falsified by the unique assignment fixing those 3 vars
    to (1-sign) and leaving the other n-3 vars free.
    """
    out = []
    for vs in itertools.combinations(range(n), 3):
        for signs in itertools.product((0, 1), repeat=3):
            clause = tuple(sorted(zip(vs, signs)))
            falsifying_fixed = tuple((v, 1 - s) for v, s in clause)
            out.append((clause, falsifying_fixed))
    return sorted(out, key=lambda c: c[0])


def clause_mask(n, falsifying_fixed):
    """Bitmask over all 2^n assignments: 1 iff the clause is satisfied."""
    N = 1 << n
    fixed_mask = 0
    fixed_val = 0
    for v, b in falsifying_fixed:
        fixed_mask |= 1 << v
        if b:
            fixed_val |= 1 << v
    m = 0
    for a in range(N):
        if (a & fixed_mask) != fixed_val:
            m |= 1 << a
    return m


def clause_str(clause):
    parts = []
    for v, s in clause:
        parts.append((f"x{v}" if s else f"~x{v}"))
    return "(" + " OR ".join(parts) + ")"


def formula_str(clauses):
    return " AND ".join(clause_str(c) for c in clauses) if clauses else "TRUE"


def formula_tt(n, clauses, clause_masks):
    N = 1 << n
    tt = (1 << N) - 1
    for idx in clauses:
        tt &= clause_masks[idx]
    return tt


MASK64 = (1 << 64) - 1


def splitmix64(state):
    """Deterministic 64-bit PRNG with full avalanche (no low-bit correlation)."""
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return state, z ^ (z >> 31)


def sample_formulas(n, target, universe):
    state = (BUDGET["B3_sample_seed"] ^ (n * 0x9E3779B97F4A7C15)) & MASK64
    max_k = BUDGET["B3_max_clauses_per_sampled_formula"]
    found = set()
    guard = 0
    while len(found) < target:
        guard += 1
        if guard > 2000000:
            raise RuntimeError("sample guard exceeded")
        state, z = splitmix64(state)
        k = z % (max_k + 1)
        chosen = set()
        for _ in range(k):
            state, z = splitmix64(state)
            chosen.add(z % len(universe))
        found.add(tuple(sorted(chosen)))
    return sorted(found)


def collect_population(n, universe):
    """Fixed populations per n, declared in BUDGET."""
    pops = {}
    if n == 3:
        # B1: exhaustive over all 2^8 = 256 formulas.
        pops["exhaustive_n3"] = [
            tuple(i for i in range(len(universe)) if (mask >> i) & 1)
            for mask in range(1 << len(universe))
        ]
    if n == 4:
        # B2: exhaustive over all formulas with <= 2 clauses.
        le2 = [()]
        for i in range(len(universe)):
            le2.append((i,))
        for i, j in itertools.combinations(range(len(universe)), 2):
            le2.append((i, j))
        pops["exhaustive_n4_le2"] = le2
        pops[f"sample_n{n}"] = sample_formulas(n, BUDGET["B3_sampled_formulas_per_n"][str(n)], universe)
    if n >= 5:
        pops[f"sample_n{n}"] = sample_formulas(n, BUDGET["B3_sampled_formulas_per_n"][str(n)], universe)
    return pops


# ---------------------------------------------------------------------------
# Query families: each returns (list_of_answer_masks, query_description_bits)
# An answer mask over {0,1}^n has bit a = 1 iff the query is SAT.
# For Q3 (quotient) the query lives on a derived formula, so the mask is over
# {0,1}^n and encodes the collapsed-variable satisfiability directly.
# ---------------------------------------------------------------------------
def q_var_fix(n, tt, FULL):
    masks, dbits = [], 0
    ib = ceil_log2(n)
    for i in range(n):
        for b in (0, 1):
            sel = 0
            for a in range(1 << n):
                if ((a >> i) & 1) == b:
                    sel |= 1 << a
            masks.append(tt & sel)
            dbits += 1 + ib
    return masks, dbits


def q_var_pair_fix(n, tt, FULL):
    masks, dbits = [], 0
    ib = ceil_log2(n)
    for i, j in itertools.combinations(range(n), 2):
        for b1 in (0, 1):
            for b2 in (0, 1):
                sel = 0
                for a in range(1 << n):
                    if ((a >> i) & 1) == b1 and ((a >> j) & 1) == b2:
                        sel |= 1 << a
                masks.append(tt & sel)
                dbits += 2 + 2 * ib
    return masks, dbits


def q_var_identify(n, tt, clauses, universe, clause_masks, FULL):
    """Exact quotient D(phi[x_j <- x_i]) by explicit clause substitution."""
    masks, dbits = [], 0
    ib = ceil_log2(n)
    cbits = ceil_log2(len(clauses) + 1)
    for i, j in itertools.combinations(range(n), 2):
        # Direct substitution on syntax: replace literal on j by literal on i.
        sub_clauses = []
        for idx in clauses:
            c = universe[idx][0]
            new_c = []
            for v, s in c:
                new_c.append((i, s) if v == j else (v, s))
            new_c = tuple(sorted(set(new_c)))
            # Tautological clauses (containing both x_i and ~x_i) drop out.
            vals = {}
            taut = False
            for v, s in new_c:
                if v in vals and vals[v] != s:
                    taut = True
                    break
                vals[v] = s
            if taut:
                continue
            # Deduplicate identical literals (cannot happen with distinct vars).
            sub_clauses.append(tuple(sorted(vals.items())))
        # Evaluate the substituted formula on all 2^n assignments directly.
        sat = 0
        for a in range(1 << n):
            ok = True
            for c in sub_clauses:
                c_ok = False
                for v, s in c:
                    bit = (a >> v) & 1
                    if bit == s:
                        c_ok = True
                        break
                if not c_ok:
                    ok = False
                    break
            if ok:
                sat |= 1 << a
        # Independent cross-check: phi[x_j <- x_i](a) = phi(a with bit j := bit i).
        quant = 0
        for a in range(1 << n):
            y = (a & ~(1 << j)) | (((a >> i) & 1) << j)
            if (tt >> y) & 1:
                quant |= 1 << a
        if sat != quant:
            identity_failures.append(("Q3_substitution_vs_quantification", n, i, j))
        masks.append(sat)
        dbits += 2 * ib + cbits
    return masks, dbits


def q_clause_addition(n, tt, universe, clause_masks, FULL):
    masks, dbits = [], 0
    cbits = ceil_log2(len(universe))
    for idx in range(len(universe)):
        masks.append(tt & clause_masks[idx])
        dbits += cbits
    tb = ceil_log2(n + 1)
    for t in range(1, n + 1):
        card = 0
        for a in range(1 << n):
            if a.bit_count() >= t:
                card |= 1 << a
        masks.append(tt & card)
        dbits += tb
    return masks, dbits


def q_self_product(n, tt, count, FULL):
    """Answers are exactly (count >= c) for k in {2,3}, c in {1,2,3,4,8,16}."""
    masks, dbits = [], 0
    cs = (1, 2, 3, 4, 8, 16)
    cb = ceil_log2(max(cs) + 1)
    for k in (2, 3):
        for c in cs:
            ans = 1 if (count ** k >= c ** k) else 0
            masks.append(FULL if ans else 0)
            if ans != (1 if count >= c else 0):
                identity_failures.append(("Q5_threshold_identity", n, k, c))
            dbits += 1 + cb
    return masks, dbits


def q_weight_parameterized(n, tt, FULL):
    masks, dbits = [], 0
    kb = ceil_log2(n + 1)
    ab = n
    N = 1 << n
    for k in range(n + 1):
        sel = 0
        for a in range(N):
            if a.bit_count() == k:
                sel |= 1 << a
        masks.append(tt & sel)
        dbits += kb
    probes = [0, N - 1]
    for i in range(n):
        probes.append(1 << i)
    for i in range(n):
        probes.append((N - 1) ^ (1 << i))
    probes = sorted(set(probes))
    for a in probes:
        masks.append(tt & (1 << a))
        dbits += ab
    return masks, dbits


def q_full_truth_table(n, tt, FULL):
    masks, dbits = [], 0
    for a in range(1 << n):
        masks.append(tt & (1 << a))
        dbits += n
    return masks, dbits


# ---------------------------------------------------------------------------
# Collision measurement (exact integer arithmetic)
# ---------------------------------------------------------------------------
def measure_family(name, entries, population_formulas, vector_alphabet_size=None):
    """entries: list of (formula_tuple, count, answer_vector_tuple, m, dbits)."""
    by_vec = {}
    for e in entries:
        by_vec.setdefault(e[2], []).append(e)
    collision_pairs = 0
    witness = None
    for vec, group in by_vec.items():
        by_count = {}
        for e in group:
            by_count.setdefault(e[1], []).append(e)
        # Pairs of DIFFERENT exact counts sharing this IDENTICAL answer vector.
        counts = sorted(by_count)
        for ai in range(len(counts)):
            for bi in range(ai + 1, len(counts)):
                A, B = by_count[counts[ai]], by_count[counts[bi]]
                collision_pairs += len(A) * len(B)
                if witness is None:
                    witness = {
                        "phi_clauses": list(A[0][0]), "psi_clauses": list(B[0][0]),
                        "count_phi": A[0][1], "count_psi": B[0][1],
                        "answer_vector": list(vec),
                    }
    pop = len(entries)
    total_pairs = pop * (pop - 1) // 2
    assert 0 <= collision_pairs <= total_pairs
    m = entries[0][3]
    dbits = entries[0][4]
    descs = [e[6] for e in entries]
    q1s = [q1(d) for d in descs]
    q2s = [q2(d) for d in descs]
    distinct_counts = len({e[1] for e in entries})
    alphabet = (1 << m) if vector_alphabet_size is None else vector_alphabet_size
    pigeonhole = ("not_evaluated_alphabet_gt_cap" if alphabet > (1 << BUDGET["pigeonhole_filter_cap_m"])
                  else alphabet < distinct_counts)
    return {
        "family": name,
        "population_size": pop,
        "total_pairs": total_pairs,
        "distinct_counts": distinct_counts,
        "distinct_vectors": len(by_vec),
        "collision_pairs": collision_pairs,
        "collision_rate": fmt_frac(Fraction(collision_pairs, total_pairs)) if total_pairs else "0",
        "first_collision_witness": witness,
        "(a)_query_count_m_actions": m,
        "(b)_query_description_bits": dbits,
        "(c)_count_precision": "exact integer #SAT (0 error)",
        "(d)_collision_pairs": collision_pairs,
        "desc_min_bits": min(descs), "desc_max_bits": max(descs),
        "q1_min": min(q1s), "q1_max": max(q1s),
        "q2_min": min(q2s), "q2_max": max(q2s),
        "m_le_q1_for_all": all(m <= x for x in q1s),
        "m_le_q2_for_all": all(m <= x for x in q2s),
        "q1_violations": sum(1 for x in q1s if m > x),
        "q2_violations": sum(1 for x in q2s if m > x),
        "pigeonhole_filter_forces_collision": pigeonhole,
    }


def main():
    data = {
        "room": 57,
        "status": "OK",
        "budget_aborted": False,
        "BUDGET": BUDGET,
        "populations": {},
        "family_results": {},
        "identity_checks": {},
        "restricted_class_injectivity": {},
        "boundary_probe": {},
        "search_diagnostic_greedy": {},
    }

    # Precompute clause universes and masks for every declared n.
    univ = {}
    cmask = {}
    for n in BUDGET["n_values"]:
        univ[n] = all_3clauses(n)
        cmask[n] = [clause_mask(n, c[1]) for c in univ[n]]

    populations = {}
    for n in BUDGET["n_values"]:
        pops = collect_population(n, univ[n])
        populations[n] = pops
        for pname, flist in pops.items():
            assert len(flist) == len(set(flist))
            data["populations"][pname] = {
                "n": n,
                "formula_count": len(flist),
                "clause_universe_size": len(univ[n]),
                "sample_kind": pname,
            }

    # Evaluate all 8 families on every population; measure exact collision pairs.
    family_names = ["Q1 VarFixMarginal57", "Q2 VarPairFix57", "Q3 VarIdentifyQuotient57",
                    "Q4 ClauseAdditionMarker57", "Q5 SelfProductThreshold57",
                    "Q6 WeightParameterized57", "Q7 SyntaxClauseCount57",
                    "Q8 FullTruthTablePoint57"]

    for n in BUDGET["n_values"]:
        FULL = (1 << (1 << n)) - 1
        for pname, flist in populations[n].items():
            key = pname
            data["family_results"][key] = {}
            # Cache tt and count per formula.
            tts = [formula_tt(n, cl, cmask[n]) for cl in flist]
            counts = [tt.bit_count() for tt in tts]
            # Q7 syntax-indexed zero-query family: vector = (clause count,).
            q7_entries = [(flist[i], counts[i], (len(flist[i]),), 0, 0,
                           desc_3cnf(n, len(flist[i])), desc_3cnf(n, len(flist[i])))
                          for i in range(len(flist))]
            data["family_results"][key]["Q7 SyntaxClauseCount57"] = measure_family(
                "Q7 SyntaxClauseCount57", q7_entries, flist,
                vector_alphabet_size=1 << ceil_log2(len(univ[n]) + 1))

            # Exact identity check for Q7 on exhaustive_n3: #SAT = 8 - |phi|.
            if pname == "exhaustive_n3":
                bad = sum(1 for i in range(len(flist)) if counts[i] != 8 - len(flist[i]))
                if bad:
                    identity_failures.append(("Q7_n3_count_eq_8_minus_clauses", bad))
                data["identity_checks"]["Q7_n3_count_eq_8_minus_clauses"] = {
                    "formulas_checked": len(flist), "failures": bad,
                    "identity": "#SAT(phi) = 8 - |phi| on 3CNF_3 (each of the 8 clauses falsified by a unique assignment)",
                }

            qbuilders = {
                "Q1 VarFixMarginal57": lambda tt, cl, cnt: q_var_fix(n, tt, FULL),
                "Q2 VarPairFix57": lambda tt, cl, cnt: q_var_pair_fix(n, tt, FULL),
                "Q3 VarIdentifyQuotient57": lambda tt, cl, cnt: q_var_identify(n, tt, cl, univ[n], cmask[n], FULL),
                "Q4 ClauseAdditionMarker57": lambda tt, cl, cnt: q_clause_addition(n, tt, univ[n], cmask[n], FULL),
                "Q5 SelfProductThreshold57": lambda tt, cl, cnt: q_self_product(n, tt, cnt, FULL),
                "Q6 WeightParameterized57": lambda tt, cl, cnt: q_weight_parameterized(n, tt, FULL),
                "Q8 FullTruthTablePoint57": lambda tt, cl, cnt: q_full_truth_table(n, tt, FULL),
            }
            for fname, builder in qbuilders.items():
                entries = []
                for i, cl in enumerate(flist):
                    masks, dbits = builder(tts[i], cl, counts[i])
                    vec = tuple(1 if (masks[j] != 0) else 0 for j in range(len(masks)))
                    if fname == "Q8 FullTruthTablePoint57":
                        if sum(vec) != counts[i]:
                            identity_failures.append(("Q8_point_sum_eq_count", pname, i))
                    d = desc_3cnf(n, len(cl))
                    entries.append((cl, counts[i], vec, len(masks), dbits, d, d))
                data["family_results"][key][fname] = measure_family(fname, entries, flist)

        # Boundary probe ([B] search diagnostic only; never added to the population).
        sname = f"sample_n{n}"
        if sname in populations[n]:
            flist = populations[n][sname]
            tts = [formula_tt(n, cl, cmask[n]) for cl in flist]
            counts = [tt.bit_count() for tt in tts]
            half = 1 << (n - 1)
            picks = {}
            for tag, pred in (("below", lambda c: c < half), ("equal", lambda c: c == half),
                              ("above", lambda c: c > half)):
                cands = [(abs(c - half), i) for i, c in enumerate(counts) if pred(c)]
                if cands:
                    _, i = min(cands)
                    picks[tag] = {
                        "formula_index": i, "clauses": [clause_str(univ[n][j][0]) for j in flist[i]],
                        "count": counts[i], "majority": 2 * counts[i] > (1 << n),
                    }
            data["boundary_probe"][sname] = {"half": half, "picks": picks,
                                              "role": "[B] SEARCH DIAGNOSTIC ONLY; not added to population, not a proof obligation"}

    # Restricted-class injectivity: exhaustive 3CNF_3, and its exact failure at n=4.
    n3 = data["family_results"]["exhaustive_n3"]["Q7 SyntaxClauseCount57"]
    n4w = data["family_results"]["exhaustive_n4_le2"]["Q7 SyntaxClauseCount57"]["first_collision_witness"]
    data["restricted_class_injectivity"] = {
        "class": "3CNF_3: all 256 formulas over the 8 distinct-literal 3-clauses on 3 variables",
        "law": "#SAT(phi) = 8 - |phi|; the 0-query syntax index |phi| is injective on exact count",
        "formulas": n3["population_size"], "distinct_counts": n3["distinct_counts"],
        "collision_pairs": n3["collision_pairs"],
        "fails_at_n4_exact_witness": n4w,
        "scope": "restricted-class finite theorem only; NOT a uniform poly(n) query family",
    }

    # [B] Search-only greedy diagnostic on sample_n4, over poly(n) query families.
    n = 4
    sname = "sample_n4"
    flist = populations[n][sname]
    FULL = (1 << (1 << n)) - 1
    tts = [formula_tt(n, cl, cmask[n]) for cl in flist]
    counts = [tt.bit_count() for tt in tts]
    # Build per-query answer column over all formulas.
    cols = []
    for i, cl in enumerate(flist):
        row = []
        for label, builder in (
            ("Q1", lambda tt, cl, cnt: q_var_fix(n, tt, FULL)),
            ("Q2", lambda tt, cl, cnt: q_var_pair_fix(n, tt, FULL)),
            ("Q3", lambda tt, cl, cnt: q_var_identify(n, tt, cl, univ[n], cmask[n], FULL)),
            ("Q4", lambda tt, cl, cnt: q_clause_addition(n, tt, univ[n], cmask[n], FULL)),
            ("Q6", lambda tt, cl, cnt: q_weight_parameterized(n, tt, FULL)),
        ):
            masks, _ = builder(tts[i], cl, counts[i])
            row.append((label, [1 if m else 0 for m in masks]))
        if i == 0:
            for label, vals in row:
                for j in range(len(vals)):
                    cols.append((f"{label}:{j}", []))
        offset = 0
        for label, vals in row:
            for j in range(len(vals)):
                cols[offset + j][1].append(vals[j])
            offset += len(vals)
    assert all(len(vals) == len(flist) for _, vals in cols)

    def collision_of(indices):
        by_vec = {}
        for i in range(len(flist)):
            vec = tuple(cols[j][1][i] for j in indices)
            by_vec.setdefault(vec, set()).add(counts[i])
        return sum(len(cset) * (len(cset) - 1) // 2 for cset in by_vec.values())

    selected = []
    trace = [{"step": 0, "selected": [], "count_class_collisions": collision_of(selected)}]
    for step in range(1, BUDGET["B4_greedy_max_steps"] + 1):
        best = None
        for j in range(len(cols)):
            if j in selected:
                continue
            val = collision_of(selected + [j])
            if best is None or val < best[0] or (val == best[0] and j < best[1]):
                best = (val, j)
        selected.append(best[1])
        trace.append({"step": step, "added_query": cols[best[1]][0],
                      "selected_count": len(selected), "count_class_collisions": best[0]})
    data["search_diagnostic_greedy"] = {
        "population": sname, "candidate_pool_size": len(cols),
        "metric": "sum over answer vectors of C(number of distinct exact counts in that vector group, 2) [count-class collisions]; NOT the formula-pair count (d)",
        "excluded": "Q8 FullTruthTablePoint57 (2^n exponential queries excluded from search pool)",
        "max_steps": BUDGET["B4_greedy_max_steps"],
        "trace": trace,
        "role": "[B] SEARCH ONLY: not a proof obligation, not a minted family, never re-widens BUDGET (Fig 9 :60)",
    }

    data["identity_failures"] = identity_failures
    elapsed = time.perf_counter() - T0
    data["wall_time_s"] = round(elapsed, 6)
    data["budget_aborted"] = elapsed > WALL_CAP
    if data["budget_aborted"]:
        data["status"] = "BUDGET_ABORTED"
    if identity_failures:
        data["status"] = "IDENTITY_FAILURE"
    if data["budget_aborted"]:
        raise RuntimeError("BUDGET_ABORTED: wall cap exceeded")
    if identity_failures:
        raise RuntimeError(f"IDENTITY_FAILURE: {identity_failures[:5]}")

    out = Path(__file__).with_name("newmath_57_ground_results.json")
    out.write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(f"status={data['status']} wall={data['wall_time_s']}s identity_failures=0 "
          f"populations={len(data['populations'])} families={len(family_names)} out={out}")


if __name__ == "__main__":
    main()
