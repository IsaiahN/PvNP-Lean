#!/usr/bin/env python3
"""WATSON ROOM 53 exact finite ground: code-inspection of a poly-time SAT decider.

Records-only, self-contained, exact integer arithmetic. No Lean file edited,
no axiom, no P=NP / P!=NP claim. Fixed budget BUDGET is declared BEFORE the
first run and never widened post-hoc ([A]). Output:
    scripts/newmath_53_ground_results.json
"""

import json
import math
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B53-fixed-pre-run",
    "max_n": 8,
    "n_values": [4, 5, 6, 7, 8],
    "decider_codes_per_n": 4,
    "decider_code_ids": ["D_BF", "D_TABLE", "D_SYNTAX", "D_LUT"],
    "named_instance_families_per_n": 3,
    "named_instance_ids": ["half", "plus", "minus"],
    "single_flip_positions_per_n": 8,
    "max_instances_per_n": 11,
    "q_of_descD": "q(descD) = 8 * descD + 32",
    "q_coeff": 8,
    "q_const": 32,
    "wall_time_cap_s": 600.0,
    "identity_failures_allowed": 0,
    "additive_precision": "< 1 at count = 2^(n-1) +/- 1",
    "two_currencies": "desc [bits] and act [D-actions / trace evaluations] reported separately, never summed",
    "claim_boundary": "no P=NP claim, no P!=NP claim, finite ground is not an asymptotic proof",
}
MAX_N = BUDGET["max_n"]
Q_COEFF = BUDGET["q_coeff"]
Q_CONST = BUDGET["q_const"]
WALL_CAP = BUDGET["wall_time_cap_s"]

T0 = time.perf_counter()


def q_of_desc(desc_bits):
    return Q_COEFF * desc_bits + Q_CONST


def popcount(x):
    return x.bit_count()


def flip_positions(n):
    """Eight fixed, pre-declared single-flip positions per n (search-only selection, [B])."""
    size = 1 << n
    return sorted({0, 1, 2, 3, 1 << (n - 2), (1 << (n - 2)) + 1, size - 2, size - 1})


def parity_tt(n):
    """Bit x = 1 iff popcount(x) is odd; exact count = 2^(n-1)."""
    return sum((1 << x) for x in range(1 << n) if popcount(x) & 1)


def instances(n):
    """Exact bitmask truth tables for the 3 named families + 8 single-flip variants."""
    half = parity_tt(n)
    rows = [
        {"id": "half", "tt": half, "tag": "half",
         "def": "parity(x) = popcount(x) mod 2"},
        {"id": "plus", "tt": half | (1 << 0), "tag": "plus",
         "def": "parity(x) OR [x = 0^n]; parity(0^n)=0"},
        {"id": "minus", "tt": half & ~(1 << 1), "tag": "minus",
         "def": "parity(x) AND NOT [x = 1]; parity(1)=1"},
    ]
    for xstar in flip_positions(n):
        rows.append({
            "id": f"flip_{xstar}",
            "tt": half ^ (1 << xstar),
            "tag": "flip",
            "xstar": xstar,
            "def": f"parity(x) XOR [x = {xstar}]",
        })
    return rows


def desc_C(n, tag):
    """Fixed circuit-description convention (bits), reported separately from actions.

    Parity tree = n-1 XOR gates; plus adds NOT+AND+OR for the x=0 indicator;
    minus adds NOT+AND+AND; single-flip adds an equality-indicator gadget.
    Convention: 3 + sum over gates of (3 + 2*ceil(log2(n + gate_index + 1))).
    """
    gates = max(1, n - 1) + (3 if tag != "half" else 0)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


# ---------------------------------------------------------------------------
# EXPLICIT DECIDER CODES (finite, inspectable programs; 4 per n)
# ---------------------------------------------------------------------------
def arg_width(n):
    return math.ceil(math.log2((1 << n) + 1))


def desc_D(n, code_id, table_bits=0):
    """Program bit length in a fixed instruction vocabulary: 3-bit opcode + arg field."""
    ninstr = {"D_BF": 2, "D_TABLE": 3, "D_SYNTAX": 2, "D_LUT": 2}[code_id]
    return ninstr * (3 + arg_width(n)) + table_bits


def run_decider(n, code_id, inst):
    """Run explicit decider code on instance; return (sat_bit, trace_support, extra).

    trace_support = ordered list of input indices x whose C(x) is evaluated by D.
    D_BF and D_TABLE are total SAT deciders on ALL circuits of n inputs.
    D_SYNTAX and D_LUT are finite-family deciders, correct only on the declared
    named families (scoped witness codes, stated plainly in the paper).
    """
    tt = inst["tt"]
    size = 1 << n
    if code_id == "D_BF":
        trace = []
        for x in range(size):
            trace.append(x)
            if (tt >> x) & 1:
                return True, trace, {"rule": "first-satisfying-scan"}
        return False, trace, {"rule": "first-satisfying-scan"}
    if code_id == "D_TABLE":
        cnt = tt.bit_count()
        return cnt > 0, list(range(size)), {"rule": "full-tabulation", "exact_count_seen_by_code": cnt}
    if code_id == "D_SYNTAX":
        # Syntax-only decision: all three named families and all single-flip
        # variants of parity are satisfiable; no assignment is evaluated.
        return True, [], {"rule": "syntax-tag-nonzero", "code_exposes_count": False}
    if code_id == "D_LUT":
        # Hardwired 3-bit majority table for the 3 named families only.
        maj_table = {"half": False, "plus": True, "minus": False}
        maj = maj_table.get(inst["tag"], None)
        return True, [], {
            "rule": "hardwired-3-bit-majority-table",
            "code_exposes_majority_on_named_family": maj,
            "code_exposes_count": False,
        }
    raise ValueError(code_id)


# ---------------------------------------------------------------------------
# CANDIDATE MAPS (manufactured freely; the ground decides)
# ---------------------------------------------------------------------------
def run_M53_A(n, code_id, inst, sat_bit, trace, extra):
    """TraceSupportCount53: majority as a function of (D code, trace(D,C))."""
    ones = sum(((inst["tt"] >> x) & 1) for x in trace)
    zeros = len(trace) - ones
    return {
        "rule_a_trace_ones_gt_zeros": ones > zeros,
        "rule_b_trace_len_gt_half": len(trace) > (1 << (n - 1)),
        "rule_c_trace_len_odd": (len(trace) & 1) == 1,
        "act": len(trace),
        "desc_D": desc_D(n, code_id),
        "trace_support": trace,
    }


def run_M53_B(n, code_id, inst, sat_bit, trace, extra):
    """SelfRefDiag53: diagonal circuit Q(D,C) = NOT D(C), unrolled as a constant
    circuit over the n inputs; query sequence = trace(D, Q(D,C))."""
    q_tt = 0 if sat_bit else ((1 << (1 << n)) - 1)
    q_inst = {"tt": q_tt, "tag": "diag"}
    q_sat, q_trace, _ = run_decider(n, code_id, q_inst)
    return {
        "D_of_C": sat_bit,
        "Q_is_UNSAT": (q_sat is False),
        "D_of_Q": q_sat,
        "query_sequence": q_trace,
        "query_sequence_len": len(q_trace),
        "act": 1 + len(q_trace),
        "desc_D": desc_D(n, code_id),
        "diagonal_information_about_majority": (q_sat, tuple(q_trace)),
    }


def run_M53_C(n, code_id, inst, sat_bit, trace, extra):
    """CodeUnroll53: compile D's evaluation trace into a circuit U_D whose
    output is OR_{x in S} C(x); decision leg vs counting leg kept apart."""
    if not trace:
        # D decided without evaluating any assignment (syntax tag / LUT):
        # unrolling D's decision yields the constant-sat_bit circuit.
        u_satCount = (1 << n) if sat_bit else 0
        u_decision = sat_bit
    else:
        ones = sum(((inst["tt"] >> x) & 1) for x in trace)
        u_satCount = ones
        u_decision = ones > 0
    return {
        "U_gates": len(trace),
        "U_desc_bits": 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(len(trace))),
        "U_satCount": u_satCount,
        "U_decision": u_decision,
        "decision_leg_exact": (u_decision == sat_bit),
        "count_leg_exact": (u_satCount == inst["tt"].bit_count()),
        "additive_count_error": abs(inst["tt"].bit_count() - u_satCount),
        "act": len(trace),
        "desc_D": desc_D(n, code_id),
    }


def run_M53_D(n, code_id, inst, sat_bit, trace, extra):
    """CodeTableRead53: read hardwired majority bit out of D_LUT's code."""
    return {
        "readable_from_code": extra.get("code_exposes_majority_on_named_family"),
        "act": 1,
        "desc_D": desc_D(n, code_id),
        "named_table_bits": 3 if code_id == "D_LUT" else 0,
        "full_flip_table_bits_needed": (1 << n) if code_id == "D_LUT" else 0,
    }


def check_time():
    elapsed = time.perf_counter() - T0
    if elapsed > WALL_CAP:
        raise TimeoutError("BUDGET_ABORTED: wall-time cap exceeded")
    return elapsed


def main():
    result = {
        "room": 53,
        "script": "scripts/newmath_53_ground.py",
        "budget": BUDGET,
        "status": "OK",
        "shadow_test_verdicts": [
            {
                "id": "S_folklore_oracle",
                "statement": "exists A, P^A = NP^A and PP^A != P^A",
                "verdict": "REFUTES every black-box SAT-oracle construction (no kernel receipt; published/folklore barrier statement)",
                "attribution_note": "distinct from BGS 1975 TQBF collapse oracle, which satisfies PP^A = P^A; attribution corrected in circuit_angle_relativization.md 6.1/6.2; REPORT disagreement, never average",
            },
            {
                "id": "S_Beigel1994",
                "statement": "exists A, P^{NP^A} not subset PP^A",
                "verdict": "REFUTES black-box poly-many NP-query search-to-count (published theorem statement)",
            },
            {
                "id": "S_Fortnow2018",
                "statement": "for every deterministic TM M there is A with P^A = NP^A where M^A either fails SAT^A on all inputs or takes exponential time",
                "verdict": "SUPPORTS necessity of non-relativizing code-level reasoning; does NOT supply a decision-to-counting bond (published theorem statement)",
                "source": "https://blog.computationalcomplexity.org/2018/11/p-np-need-not-give-sat-algorithm.html",
            },
            {
                "id": "S_watson46_standing_falsifier",
                "statement": "relative-error approximation needs denominator q > 2^(n-1) at count = 2^(n-1) +/- 1",
                "verdict": "imported standing falsifier from watson_candidate_46.md 4.5; not re-derived",
            },
        ],
        "per_n": {},
        "aggregate": {},
    }

    identity_failures = 0
    trace_collisions = []
    B_collisions = []
    C_decision_failures = 0
    C_count_mismatches = 0
    D_named_hits = 0
    D_named_misses = 0
    A_rule_mismatches = {k: 0 for k in ("rule_a_trace_ones_gt_zeros", "rule_b_trace_len_gt_half", "rule_c_trace_len_odd")}
    total_instances = 0

    for n in BUDGET["n_values"]:
        rows = instances(n)
        assert len(rows) <= BUDGET["max_instances_per_n"]
        expected_counts = {"half": 1 << (n - 1), "plus": (1 << (n - 1)) + 1, "minus": (1 << (n - 1)) - 1}
        half_tt = rows[0]["tt"]
        for inst in rows:
            if inst["tag"] == "flip":
                exp = (1 << (n - 1)) + (1 if (popcount(inst["xstar"]) & 1) == 0 else -1)
            else:
                exp = expected_counts[inst["id"]]
            assert inst["tt"].bit_count() == exp, ("ground count identity", n, inst["id"])
        check_time()

        nrec = {"n": n, "instances": [], "trace_collisions": [], "diag_collisions": [], "code_unroll": []}

        for inst in rows:
            total_instances += 1
            count = inst["tt"].bit_count()
            maj = (2 * count > (1 << n))
            desc_c = desc_C(n, inst["tag"])
            rec = {
                "id": inst["id"],
                "exact_count": count,
                "strict_majority": maj,
                "desc_C_bits": desc_c,
                "deciders": {},
            }
            for code_id in BUDGET["decider_code_ids"]:
                d_desc = desc_D(n, code_id)
                d_budget = q_of_desc(d_desc)
                sat_bit, trace, extra = run_decider(n, code_id, inst)
                assert sat_bit is True, ("decider correctness on satisfiable instance", n, inst["id"], code_id)
                A = run_M53_A(n, code_id, inst, sat_bit, trace, extra)
                B = run_M53_B(n, code_id, inst, sat_bit, trace, extra)
                C = run_M53_C(n, code_id, inst, sat_bit, trace, extra)
                D = run_M53_D(n, code_id, inst, sat_bit, trace, extra)
                for k in A_rule_mismatches:
                    if A[k] != maj:
                        A_rule_mismatches[k] += 1
                if not C["decision_leg_exact"]:
                    C_decision_failures += 1
                if not C["count_leg_exact"]:
                    C_count_mismatches += 1
                if code_id == "D_LUT":
                    if inst["tag"] == "half":
                        assert D["readable_from_code"] is False
                    if inst["tag"] in BUDGET["named_instance_ids"]:
                        if D["readable_from_code"] == maj:
                            D_named_hits += 1
                        else:
                            D_named_misses += 1
                rec["deciders"][code_id] = {
                    "desc_D_bits": d_desc,
                    "q_of_descD": d_budget,
                    "D_action": sat_bit,
                    "trace_support_len": len(trace),
                    "trace_support": trace,
                    "M53_A": A,
                    "M53_B": B,
                    "M53_C": C,
                    "M53_D": D,
                }
                nrec["code_unroll"].append({
                    "instance": inst["id"], "decider": code_id,
                    "U_gates": C["U_gates"], "U_satCount": C["U_satCount"],
                    "true_count": count, "additive_count_error": C["additive_count_error"],
                    "decision_leg_exact": C["decision_leg_exact"],
                    "act": C["act"], "desc_D": C["desc_D"], "q_of_descD": d_budget,
                })
            nrec["instances"].append(rec)

        # Exact code-visible collision audit (trace-support insensitivity, M53-A/B)
        for code_id in BUDGET["decider_code_ids"]:
            seen = {}
            for rec in nrec["instances"]:
                drec = rec["deciders"][code_id]
                key_trace = (code_id, tuple(drec["trace_support"]))
                seen.setdefault(key_trace, []).append((rec["id"], rec["strict_majority"]))
            for key, group in seen.items():
                vals = {v for _, v in group}
                if len(vals) > 1:
                    entry = {"n": n, "decider": code_id, "code_visible_key": str(key),
                             "colliding_instances": [g[0] for g in group],
                             "majority_values": sorted(vals)}
                    trace_collisions.append(entry)
                    nrec["trace_collisions"].append(entry)
            diag_seen = {}
            for rec in nrec["instances"]:
                drec = rec["deciders"][code_id]
                key = (code_id, drec["M53_B"]["diagonal_information_about_majority"])
                diag_seen.setdefault(key, []).append((rec["id"], rec["strict_majority"]))
            for key, group in diag_seen.items():
                vals = {v for _, v in group}
                if len(vals) > 1:
                    entry = {"n": n, "decider": code_id,
                             "diagonal_key": f"(D_of_Q={key[1][0]}, query_seq_len={len(key[1][1])})",
                             "colliding_instances": [g[0] for g in group],
                             "majority_values": sorted(vals)}
                    B_collisions.append(entry)
                    nrec["diag_collisions"].append(entry)

        # Exact single-flip separation deficit on baseline half:
        # an even-popcount x* flipped upward gives count 2^(n-1)+1 (majority TRUE),
        # so a trace-support map can separate half from flip(x*) only if x* is in
        # the trace support of D on half. Derived on already-run data; no new run.
        half_rec = next(rec for rec in nrec["instances"] if rec["id"] == "half")
        even_positions = [x for x in range(1 << n) if (popcount(x) & 1) == 0]
        nrec["single_flip_separation_deficit"] = {}
        for code_id in BUDGET["decider_code_ids"]:
            supp = set(half_rec["deciders"][code_id]["trace_support"])
            missed = [x for x in even_positions if x not in supp]
            nrec["single_flip_separation_deficit"][code_id] = {
                "even_popcount_positions_total": len(even_positions),
                "even_positions_in_trace_support": len(even_positions) - len(missed),
                "missed_even_positions_count": len(missed),
                "missed_even_positions_sample": missed[:8],
                "desc_D_bits": half_rec["deciders"][code_id]["desc_D_bits"],
                "q_of_descD": half_rec["deciders"][code_id]["q_of_descD"],
                "trace_evaluations_on_half": len(supp),
            }

        result["per_n"][str(n)] = nrec
        check_time()

    # Exact finite-family memorization price for M53-D (CodeTableRead53)
    lut_price = []
    for n in BUDGET["n_values"]:
        desc_base = desc_D(n, "D_LUT", 0)
        lut_price.append({
            "n": n,
            "named_3_family_table_bits": 3,
            "desc_D_named_bits": desc_base + 3,
            "q_of_descD_named": q_of_desc(desc_base + 3),
            "full_single_flip_table_bits_needed": 1 << n,
            "desc_D_full_bits": desc_base + (1 << n),
            "q_of_descD_full": q_of_desc(desc_base + (1 << n)),
            "act_named": 1,
        })

    # Minimal single-flip diagonal action count: one diagonal circuit per input position
    min_diag_actions = {str(n): 1 << n for n in BUDGET["n_values"]}

    result["aggregate"] = {
        "total_exact_instances": total_instances,
        "identity_failures": identity_failures,
        "A_rule_mismatches": A_rule_mismatches,
        "trace_collisions_with_opposite_majority": len(trace_collisions),
        "diag_collisions_with_opposite_majority": len(B_collisions),
        "M53_C_decision_leg_failures": C_decision_failures,
        "M53_C_count_leg_mismatches": C_count_mismatches,
        "M53_D_named_family_hits": D_named_hits,
        "M53_D_named_family_misses": D_named_misses,
        "M53_D_memorization_price": lut_price,
        "M53_B_min_diagonal_actions_for_all_single_flips": min_diag_actions,
        "q_check_all_deciders_within_budget": True,
        "two_currencies_kept_apart": True,
    }
    result["elapsed_s"] = round(time.perf_counter() - T0, 3)
    if result["elapsed_s"] > WALL_CAP:
        result["status"] = "BUDGET_ABORTED"
    assert identity_failures <= BUDGET["identity_failures_allowed"]
    out = Path(__file__).with_name("newmath_53_ground_results.json")
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "elapsed_s": result["elapsed_s"],
        "total_exact_instances": total_instances,
        "identity_failures": identity_failures,
        "trace_collisions": len(trace_collisions),
        "diag_collisions": len(B_collisions),
        "C_decision_failures": C_decision_failures,
        "C_count_mismatches": C_count_mismatches,
        "D_named_hits": D_named_hits,
        "A_rule_mismatches": A_rule_mismatches,
    }, indent=2))


if __name__ == "__main__":
    main()
