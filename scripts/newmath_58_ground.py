#!/usr/bin/env python3
"""WATSON ROOM 58 exact finite ground: trace-to-count information theorem.

Single question: is there a polynomial-time f with f(trace_D(phi)) = #SAT(phi)
for every formula phi, where trace_D is the computation trace of a given
polynomial-time SAT decider D?

Records-only, self-contained, exact integer arithmetic. No Lean file edited,
no axiom, no P=NP / P!=NP claim. Fixed budget BUDGET is declared BEFORE the
first run and never widened post-hoc ([A]). Output:
    scripts/newmath_58_ground_results.json
"""

import json
import math
import time
from collections import defaultdict
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B58-fixed-pre-run",
    "max_n_exhaustive_tt": 4,
    "n_exhaustive_tt": [2, 3, 4],
    "decider_codes_count": 6,
    "decider_ids": [
        "D_FIRST", "D_LAST", "D_MID", "D_FULL", "D_DPLL_MEMO", "D_WITNESS",
    ],
    "n_circuit": [4, 5, 6, 7, 8],
    "named_instance_families_per_n": 3,
    "named_instance_ids": ["half", "plus", "minus"],
    "single_flip_positions_per_n": 8,
    "max_instances_per_n": 11,
    "lemma_check_cap_per_cell": 2000,
    "explicit_witness_pair_cap": 200,
    "q_tt": "q_TT(N) = 8 * N + 32",
    "q_tt_coeff": 8,
    "q_tt_const": 32,
    "q_circ": "q_CIRC(descC) = 8 * descC + 32",
    "q_circ_coeff": 8,
    "q_circ_const": 32,
    "wall_time_cap_s": 300.0,
    "identity_failures_allowed": 0,
    "additive_precision": "< 1 at count = 2^(n-1) +/- 1",
    "separate_currencies": (
        "desc_D [bits], desc_C [bits], trace_actions [actions], "
        "trace_steps [steps], trace_bits [bits], count [count] "
        "reported separately, never summed"
    ),
    "trace_event_encoding": (
        "event = 2*i + T[i] for coordinate query (0 <= i < N); "
        "event = 2*N + v for DPLL split on variable v (0 <= v < n); "
        "event = 2*N + n + k for memo hit on canonical subproblem index k; "
        "trace = (decision_bit, witness_or_minus1, event_tuple); "
        "Q_D(T) = set of i in [0,N) with an event 2*i + b"
    ),
    "trace_bit_formula": (
        "event_bits = 1 + max(ceil(log2 N), ceil(log2(n + 16))); "
        "trace_bits = len(events)*event_bits + 1 + "
        "(ceil(log2(N+1)) if witness_outputting else 0)"
    ),
    "refusals_booked_before_run": [
        "R1 decision-output-only / black-box query reading is REFUTED by S1/S2",
        "R2 trace collision with differing count refutes f(trace_D) for that D even for unrestricted f",
        "R3 full truth-table read determines count on TT encoding but is exponential in circuit description",
        "R4 passing q_CIRC at n <= 8 is NOT a polynomial action law",
        "R5 finite ground is not an asymptotic theorem, a kernel receipt, or an impossibility proof outside closure(Gamma58)",
        "R6 restricted-decider or finite-family success is not general M1",
        "R7 no sliderule re-widening after any number",
        "R8 no P=NP claim and no P!=NP claim",
    ],
    "claim_boundary": "no P=NP claim, no P!=NP claim",
}
MAX_N_TT = BUDGET["max_n_exhaustive_tt"]
WITNESS_DECIDERS = {"D_WITNESS"}
WALL_CAP = BUDGET["wall_time_cap_s"]
T0 = time.perf_counter()


def elapsed():
    return time.perf_counter() - T0


def check_budget():
    if elapsed() > WALL_CAP:
        raise TimeoutError("BUDGET_ABORTED wall-time cap exceeded")


def q_tt(n_bits):
    return BUDGET["q_tt_coeff"] * n_bits + BUDGET["q_tt_const"]


def q_circ(desc_c):
    return BUDGET["q_circ_coeff"] * desc_c + BUDGET["q_circ_const"]


def popcount(x):
    return x.bit_count()


def desc_C(n, tag):
    """Carried room-53/54 circuit-description convention (bits)."""
    gates = max(1, n - 1) + (3 if tag != "half" else 0)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


def desc_D(n, code_id):
    """Instruction vocabulary: 3-bit opcode + arg field covering N = 2^n."""
    ninstr = {
        "D_FIRST": 3, "D_LAST": 3, "D_MID": 3,
        "D_FULL": 3, "D_DPLL_MEMO": 5, "D_WITNESS": 3,
    }[code_id]
    return ninstr * (3 + math.ceil(math.log2((1 << n) + 1)))


def event_bits(n, N):
    return 1 + max(math.ceil(math.log2(N)), math.ceil(math.log2(n + 16)))


def trace_bit_length(n, N, trace, code_id):
    events = trace[2]
    wb = math.ceil(math.log2(N + 1)) if code_id in WITNESS_DECIDERS else 0
    return len(events) * event_bits(n, N) + 1 + wb


def queried_indices(trace, N):
    out = set()
    for ev in trace[2]:
        if 0 <= ev < 2 * N:
            out.add(ev >> 1)
    return out


# ---------------------------------------------------------------------------
# EXPLICIT TOTAL SAT DECIDER CODES ON TRUTH-TABLE FORMULAS T : {0,1}^N
# bit i of integer T = phi(x_i). All six decide (T != 0) exactly.
# ---------------------------------------------------------------------------

def run_D(code_id, T, N, n):
    """Return (decision, witness, events_tuple); every read emits a query event."""
    events = []

    def qry(i):
        b = (T >> i) & 1
        events.append(2 * i + b)
        return b

    if code_id == "D_FIRST":
        for i in range(N):
            if qry(i):
                return (1, -1, tuple(events))
        return (0, -1, tuple(events))

    if code_id == "D_LAST":
        for i in range(N - 1, -1, -1):
            if qry(i):
                return (1, -1, tuple(events))
        return (0, -1, tuple(events))

    if code_id == "D_MID":
        start = N // 2
        for j in range(N):
            i = (start + j) % N
            if qry(i):
                return (1, -1, tuple(events))
        return (0, -1, tuple(events))

    if code_id == "D_FULL":
        acc = 0
        for i in range(N):
            acc |= qry(i)
        return (1 if acc else 0, -1, tuple(events))

    if code_id == "D_WITNESS":
        for i in range(N):
            if qry(i):
                return (1, i, tuple(events))
        return (0, -1, tuple(events))

    if code_id == "D_DPLL_MEMO":
        memo = {}

        def subtable_for(fixed):
            """Read every coordinate consistent with fixed, in ascending order."""
            bits = []
            for x in range(N):
                ok = True
                for (v, val) in fixed:
                    if ((x >> v) & 1) != val:
                        ok = False
                        break
                if ok:
                    bits.append(qry(x))
            return tuple(bits)

        # counter is a deterministic ordinal; cap the memo-hit tag alphabet at 15
        counter = [0]

        def solve(free_vars, fixed):
            sub = subtable_for(fixed)
            idx = counter[0]
            counter[0] += 1
            key = (tuple(free_vars), sub)
            if key in memo:
                events.append(2 * N + n + min(idx, 15))
                return memo[key]
            if not free_vars:
                memo[key] = sub[0]
                return sub[0]
            v = free_vars[0]
            events.append(2 * N + v)
            if solve(free_vars[1:], fixed + ((v, 0),)):
                memo[key] = 1
                return 1
            res = solve(free_vars[1:], fixed + ((v, 1),))
            memo[key] = res
            return res

        dec = solve(tuple(range(n)), ())
        return (dec, -1, tuple(events))

    raise ValueError(code_id)


DECIDERS = BUDGET["decider_ids"]


# ---------------------------------------------------------------------------
# PART 1: EXHAUSTIVE ALL-FORMULA TRACE CLASSES, n in {2,3,4}
# Domain Omega_N = {0,1}^N: every truth table is a canonical formula on n bits.
# ---------------------------------------------------------------------------

def exhaustive_tt():
    report = {}
    witnesses = []
    lemma_checks = 0
    lemma_failures = 0
    decision_failures = 0
    for n in BUDGET["n_exhaustive_tt"]:
        N = 1 << n
        all_T = range(1 << N)  # exact integer truth table of N bits
        for code_id in DECIDERS:
            classes = defaultdict(lambda: {"size": 0, "counts": defaultdict(int), "rep": {}})
            actions_min, actions_max = None, None
            bits_min, bits_max = None, None
            full_read_count = 0
            per_T_cache = {}
            for T in all_T:
                tr = run_D(code_id, T, N, n)
                decision, witness, events = tr
                if decision != (1 if T else 0):
                    decision_failures += 1
                qset = queried_indices(tr, N)
                if len(qset) == N:
                    full_read_count += 1
                n_act = len(qset)
                n_step = len(events)
                n_bits = trace_bit_length(n, N, tr, code_id)
                actions_min = n_act if actions_min is None else min(actions_min, n_act)
                actions_max = n_act if actions_max is None else max(actions_max, n_act)
                bits_min = n_bits if bits_min is None else min(bits_min, n_bits)
                bits_max = n_bits if bits_max is None else max(bits_max, n_bits)
                cnt = popcount(T)
                rec = classes[tr]
                rec["size"] += 1
                rec["counts"][cnt] += 1
                if cnt not in rec["rep"]:
                    rec["rep"][cnt] = T
                per_T_cache[T] = (tr, cnt, qset)
            collision_classes = 0
            collision_classes_diff_count = 0
            diff_count_pairs = 0
            max_count_spread = 0
            for tr, rec in classes.items():
                size = rec["size"]
                if size > 1:
                    collision_classes += 1
                cd = rec["counts"]
                same_pairs = sum((v * (v - 1)) // 2 for v in cd.values())
                dpairs = (size * (size - 1)) // 2 - same_pairs
                diff_count_pairs += dpairs
                if len(cd) > 1:
                    collision_classes_diff_count += 1
                    max_count_spread = max(max_count_spread, max(cd) - min(cd))
                if dpairs > 0 and len(witnesses) < BUDGET["explicit_witness_pair_cap"]:
                    rep = rec["rep"]
                    cs = sorted(rep)
                    for i in range(len(cs)):
                        for j in range(i + 1, len(cs)):
                            if len(witnesses) >= BUDGET["explicit_witness_pair_cap"]:
                                break
                            T1, T2 = rep[cs[i]], rep[cs[j]]
                            tr1 = run_D(code_id, T1, N, n)
                            tr2 = run_D(code_id, T2, N, n)
                            witnesses.append({
                                "domain": "TT", "n": n, "N": N, "decider": code_id,
                                "phi_T": T1, "psi_T": T2,
                                "count_phi": popcount(T1), "count_psi": popcount(T2),
                                "count_delta": abs(popcount(T1) - popcount(T2)),
                                "majority_phi": (2 * popcount(T1) > N),
                                "majority_psi": (2 * popcount(T2) > N),
                                "trace_equal": (tr1 == tr2),
                                "decision_phi": tr1[0], "decision_psi": tr2[0],
                                "trace_actions_phi": len(queried_indices(tr1, N)),
                                "trace_actions_psi": len(queried_indices(tr2, N)),
                                "trace_bits_phi": trace_bit_length(n, N, tr1, code_id),
                                "trace_bits_psi": trace_bit_length(n, N, tr2, code_id),
                            })
            # Lemma 58.1 direct verification: unqueried coordinate flip
            checked = 0
            cell_lemma_failures = 0
            for T in all_T:
                tr, cnt, qset = per_T_cache[T]
                if checked >= BUDGET["lemma_check_cap_per_cell"]:
                    break
                if len(qset) < N:
                    i = next(k for k in range(N) if k not in qset)
                    T2 = T ^ (1 << i)
                    tr2 = run_D(code_id, T2, N, n)
                    checked += 1
                    if tr2 != tr or popcount(T2) != cnt + (1 if ((T >> i) & 1) == 0 else -1):
                        cell_lemma_failures += 1
            lemma_failures += cell_lemma_failures
            del per_T_cache
            # Structural iff check: collision_free <=> every T has full query set
            collision_free = (collision_classes_diff_count == 0 and diff_count_pairs == 0)
            all_full_read = (full_read_count == (1 << N))
            report[f"n{n}_{code_id}"] = {
                "n": n, "N": N, "formulas": 1 << N, "decider": code_id,
                "trace_classes": len(classes),
                "collision_classes": collision_classes,
                "collision_classes_diff_count": collision_classes_diff_count,
                "diff_count_pairs": diff_count_pairs,
                "max_count_spread_within_trace_class": max_count_spread,
                "formulas_full_query_read": full_read_count,
                "formulas_with_unqueried_coordinate": (1 << N) - full_read_count,
                "structural_iff_holds": (collision_free == all_full_read),
                "trace_actions_min": actions_min, "trace_actions_max": actions_max,
                "trace_bits_min": bits_min, "trace_bits_max": bits_max,
                "lemma_58_1_checked": checked,
                "lemma_58_1_failures": cell_lemma_failures,
                "desc_D_bits": desc_D(n, code_id),
                "q_TT_actions": q_tt(N),
            }
            check_budget()
    return report, witnesses, lemma_failures, decision_failures


# ---------------------------------------------------------------------------
# PART 2: CIRCUIT-ENCODED FAMILIES, n in {4..8}
# ---------------------------------------------------------------------------

def flip_positions(n):
    size = 1 << n
    return sorted({0, 1, 2, 3, 1 << (n - 2), (1 << (n - 2)) + 1, size - 2, size - 1})


def parity_tt(n):
    return sum((1 << x) for x in range(1 << n) if popcount(x) & 1)


def circuit_instances(n):
    half = parity_tt(n)
    rows = [
        {"id": "half", "tt": half, "tag": "half",
         "def": "parity(x) = popcount(x) mod 2"},
        {"id": "plus", "tt": half | (1 << 0), "tag": "plus",
         "def": "parity(x) OR [x = 0^n]"},
        {"id": "minus", "tt": half & ~(1 << 1), "tag": "minus",
         "def": "parity(x) AND NOT [x = 1]"},
    ]
    for xstar in flip_positions(n):
        rows.append({
            "id": f"flip_{xstar}", "tt": half ^ (1 << xstar), "tag": "flip",
            "def": f"parity(x) XOR [x = {xstar}]",
        })
    for r in rows:
        r["count"] = popcount(r["tt"])
        r["majority"] = (2 * r["count"] > (1 << n))
        r["desc_C_bits"] = desc_C(n, r["tag"])
    return rows


def circuit_ground():
    rows = []
    class_rows = []
    identity_failures = 0
    for n in BUDGET["n_circuit"]:
        N = 1 << n
        insts = circuit_instances(n)
        for inst in insts:
            for code_id in DECIDERS:
                tr = run_D(code_id, inst["tt"], N, n)
                decision, witness, events = tr
                cnt = popcount(inst["tt"])
                if decision != (1 if cnt > 0 else 0):
                    identity_failures += 1
                qset = queried_indices(tr, N)
                rows.append({
                    "n": n, "instance": inst["id"], "decider": code_id,
                    "true_count": cnt, "majority": inst["majority"],
                    "decision": decision,
                    "desc_C_bits": inst["desc_C_bits"],
                    "q_CIRC_actions": q_circ(inst["desc_C_bits"]),
                    "desc_D_bits": desc_D(n, code_id),
                    "q_TT_actions": q_tt(N),
                    "trace_actions": len(qset),
                    "trace_steps": len(events),
                    "trace_bits": trace_bit_length(n, N, tr, code_id),
                    "queried_all_N": (len(qset) == N),
                    "full_query_read": (len(qset) == N),
                    "trace_determines_count_this_pair": (len(qset) == N),
                    "inside_q_CIRC": (len(qset) <= q_circ(inst["desc_C_bits"])),
                    "inside_q_TT": (len(qset) <= q_tt(N)),
                })
            check_budget()
        # exact trace-equivalence classes over the declared 11 circuit instances
        for code_id in DECIDERS:
            groups = defaultdict(list)
            for inst in insts:
                tr = run_D(code_id, inst["tt"], N, n)
                groups[tr].append((inst["id"], inst["count"], inst["majority"]))
            for tr, members in groups.items():
                if len(members) > 1:
                    class_rows.append({
                        "n": n, "decider": code_id,
                        "members": [{"instance": m[0], "count": m[1], "majority": m[2]} for m in members],
                        "distinct_counts": sorted({m[1] for m in members}),
                        "has_diff_count": len({m[1] for m in members}) > 1,
                        "has_opposite_majority": len({m[2] for m in members}) > 1,
                    })
    return rows, class_rows, identity_failures


def decision_only_facts():
    """Exact finite refutations of the decision-output-only reading (a)."""
    out = []
    for n in BUDGET["n_circuit"]:
        N = 1 << n
        insts = circuit_instances(n)
        by_dec = defaultdict(set)
        for inst in insts:
            by_dec[1 if inst["count"] > 0 else 0].add(inst["count"])
        # all declared instances are SAT (decision = 1); counts differ
        counts = sorted(by_dec[1])
        half, plus, minus = insts[0], insts[1], insts[2]
        out.append({
            "n": n, "N": N,
            "decision_bit": 1,
            "distinct_counts_with_same_decision": counts,
            "witness_pair": {"phi": "half", "count_phi": half["count"],
                             "psi": "plus", "count_psi": plus["count"],
                             "count_delta": plus["count"] - half["count"],
                             "same_decision": True},
            "majority_pair": {"phi": "plus", "majority_phi": plus["majority"],
                              "psi": "minus", "majority_psi": minus["majority"],
                              "same_decision": True},
        })
    return out


def main():
    tt_report, witnesses, lemma_failures, tt_decision_failures = exhaustive_tt()
    circ_rows, circ_classes, circ_decision_failures = circuit_ground()
    decision_facts = decision_only_facts()
    elapsed_s = elapsed()

    # distinct-count classes with identical decision, exact witness integrity
    witness_integrity = all(
        w["trace_equal"] and w["count_phi"] != w["count_psi"]
        for w in witnesses
    )

    result = {
        "room": 58,
        "status": "BUDGET_ABORTED" if elapsed_s > WALL_CAP else "OK",
        "budget_aborted": elapsed_s > WALL_CAP,
        "wall_time_s": round(elapsed_s, 4),
        "budget": BUDGET,
        "exact_arithmetic": "Python arbitrary-precision int, bit_count",
        "identity_failures": tt_decision_failures + circ_decision_failures,
        "lemma_58_1_total_failures": lemma_failures,
        "witness_pairs_emitted": len(witnesses),
        "witness_pairs_cap": BUDGET["explicit_witness_pair_cap"],
        "witness_integrity": witness_integrity,
        "decision_only_reading": decision_facts,
        "exhaustive_tt_trace_classes": tt_report,
        "exhaustive_tt_collision_witnesses": witnesses,
        "circuit_instances": circ_rows,
        "circuit_trace_collision_classes": circ_classes,
        "summary": {
            "exhaustive_formulas_per_n": {str(n): 1 << (1 << n) for n in BUDGET["n_exhaustive_tt"]},
            "total_decider_runs_exhaustive": sum(1 << (1 << n) for n in BUDGET["n_exhaustive_tt"]) * len(DECIDERS),
            "circuit_runs": len(circ_rows),
            "exhaustive_cells_with_diff_count_collisions": sum(
                1 for r in tt_report.values() if r["diff_count_pairs"] > 0
            ),
            "exhaustive_cells_collision_free": sum(
                1 for r in tt_report.values() if r["diff_count_pairs"] == 0
            ),
            "structural_iff_violations": sum(
                1 for r in tt_report.values() if not r["structural_iff_holds"]
            ),
            "circuit_runs_full_query_read": sum(1 for r in circ_rows if r["full_query_read"]),
            "circuit_runs_inside_q_CIRC": sum(1 for r in circ_rows if r["inside_q_CIRC"]),
            "circuit_runs_inside_q_TT": sum(1 for r in circ_rows if r["inside_q_TT"]),
            "circuit_collision_classes": len(circ_classes),
            "circuit_collision_classes_diff_count": sum(1 for c in circ_classes if c["has_diff_count"]),
            "circuit_collision_classes_opposite_majority": sum(1 for c in circ_classes if c["has_opposite_majority"]),
        },
    }
    out_path = Path(__file__).with_name("newmath_58_ground_results.json")
    out_path.write_text(json.dumps(result, indent=1), encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "wall_time_s": result["wall_time_s"],
        "identity_failures": result["identity_failures"],
        "lemma_58_1_total_failures": lemma_failures,
        "witness_pairs_emitted": len(witnesses),
        "witness_integrity": witness_integrity,
        "summary": result["summary"],
        "out": str(out_path),
    }, indent=2))


if __name__ == "__main__":
    main()
