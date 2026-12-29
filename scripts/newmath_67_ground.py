#!/usr/bin/env python3
"""WATSON ROOM 67 exact finite ground: PROMOTE / improve-and-compose SelfRefDiag53.

Records-only, self-contained, exact integer arithmetic. No .lean file edited,
no axiom, no P=NP / P!=NP claim. Fixed budget BUDGET is declared BEFORE the
first run and never widened post-hoc ([A]). Output:
    scripts/newmath_67_ground_results.json

Five promoted/composed generators built from SelfRefDiag53 plus held atoms,
plus one non-diagonal control isolating the coset-pairing gain:
  G67-1 NestedDiag67         : Q_{j+1} = NOT D(Q_j), depth <= 3
  G67-2 DiagCoset67          : diagonal + coset pairing pi_h(x) = x XOR h
  G67-3 DiagAdaptive67       : diagonal + adaptive query-state feedback
  G67-4 DiagThresholdShift67 : diagonal + half-cube threshold shift (x_0 = 0/1)
  G67-5 DiagCoverQuotient67  : diagonal + exact-cover quotient (4 top-bit blocks)
  C67-0 CosetInvolutionControl : oriented coset pair-readout WITHOUT diagonal
"""

import json
import math
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B67-fixed-pre-run",
    "max_n": 8,
    "n_values": [4, 5, 6, 7, 8],
    "decider_codes_per_n": 4,
    "decider_code_ids": ["D_BF", "D_TABLE", "D_SYNTAX", "D_LUT"],
    "named_parity_families": ["half", "plus", "minus"],
    "named_threshold_families": ["thr_minus", "thr_half", "thr_plus"],
    "single_flip_positions_per_n": 8,
    "max_instances_per_n": 14,
    "max_composition_depth": 3,
    "max_coset_generators": 3,
    "coset_generators_rule": "H(n) = [1, 2, 1 << (n-2)]",
    "max_quotient_blocks": 4,
    "quotient_rule": "4 blocks indexed by top two bits; lower n-2 bits free",
    "q_of_descD": "q(descD) = 8 * descD + 32",
    "q_coeff": 8,
    "q_const": 32,
    "action_cap": "16 * q(descD) [actions] per generator run (fixed polynomial action law)",
    "action_cap_multiplier": 16,
    "wall_time_cap_s": 600.0,
    "identity_failures_allowed": 0,
    "precision_target": "additive < 1 on #SAT(phi)",
    "readout_rules": "declared per generator below; search-only selection ([B]), never a proof obligation",
    "refusals_booked_before_run": [
        "(i) black-box oracle search-to-count is not code inspection (S1/S2);",
        "(ii) multiplicative approximation is not additive precision < 1;",
        "(iii) finite-family memorization is not a uniform construction;",
        "(iv) full truth-table tabulation / exponential trace support is not a polynomial action law;",
        "(v) finite ground is not an asymptotic proof or a kernel receipt;",
        "(vi) re-running SelfRefDiag53 alone is a rename, not traction (INERTNESS, NOVELTY=0);",
        "(vii) no sliderule re-widening of precision, action cap, or sample size after any number.",
    ],
    "two_currencies": "desc [bits: decider code, circuit description, trace events] and act "
                      "[D-actions / trace evaluations / direct C-evaluations] reported separately, never summed",
    "claim_boundary": "no P=NP claim, no P!=NP claim, finite ground is not an asymptotic proof",
}
MAX_N = BUDGET["max_n"]
Q_COEFF = BUDGET["q_coeff"]
Q_CONST = BUDGET["q_const"]
ACTION_MULT = BUDGET["action_cap_multiplier"]
WALL_CAP = BUDGET["wall_time_cap_s"]
DEPTH = BUDGET["max_composition_depth"]

T0 = time.perf_counter()


def q_of_desc(desc_bits):
    return Q_COEFF * desc_bits + Q_CONST


def arg_width(n):
    return math.ceil(math.log2((1 << n) + 1))


def idx_width(n):
    return math.ceil(math.log2(1 << n))


def popcount(x):
    return x.bit_count()


def mask_all(n):
    return (1 << (1 << n)) - 1


def flip_positions(n):
    """Eight fixed, pre-declared single-flip positions per n (search-only, [B])."""
    size = 1 << n
    return sorted({0, 1, 2, 3, 1 << (n - 2), (1 << (n - 2)) + 1, size - 2, size - 1})


def parity_tt(n):
    return sum((1 << x) for x in range(1 << n) if popcount(x) & 1)


def instances(n):
    """Exact bitmask truth tables: 3 named parity + 8 single flips + 3 named threshold."""
    N = 1 << n
    half = parity_tt(n)
    low_half = ((1 << (N // 2)) - 1)  # x < 2^(n-1), i.e. high bit = 0
    rows = [
        {"id": "half", "tt": half, "tag": "half", "def": "parity(x) = popcount(x) mod 2"},
        {"id": "plus", "tt": half | (1 << 0), "tag": "plus",
         "def": "parity(x) OR [x = 0^n]"},
        {"id": "minus", "tt": half & ~(1 << 1), "tag": "minus",
         "def": "parity(x) AND NOT [x = 1]"},
        {"id": "thr_half", "tt": low_half, "tag": "thr_half",
         "def": "[x < 2^(n-1)] (high input bit = 0), single comparison"},
        {"id": "thr_plus", "tt": low_half | (1 << (N - 1)), "tag": "thr_plus",
         "def": "[x < 2^(n-1)] OR [x = 1^n]"},
        {"id": "thr_minus", "tt": low_half & ~(1 << (N // 2 - 1)), "tag": "thr_minus",
         "def": "[x < 2^(n-1)] AND NOT [x = 2^(n-1)-1]"},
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
    """Room-53 fixed circuit-description convention (bits)."""
    gates = max(1, n - 1) + (3 if tag in ("half", "plus", "minus", "flip") else 1)
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


def desc_D(n, code_id, table_bits=0):
    ninstr = {"D_BF": 2, "D_TABLE": 3, "D_SYNTAX": 2, "D_LUT": 2}[code_id]
    return ninstr * (3 + arg_width(n)) + table_bits


def run_decider(n, code_id, inst):
    """Room-53 explicit decider codes, imported verbatim in behavior.

    Returns (sat_bit, trace_support, extra). D_BF and D_TABLE are total SAT
    deciders; D_SYNTAX and D_LUT are finite-family witness codes correct on
    the declared satisfiable instances.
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
        return True, [], {"rule": "syntax-tag-nonzero", "code_exposes_count": False}
    if code_id == "D_LUT":
        maj_table = {"half": False, "plus": True, "minus": False}
        return True, [], {
            "rule": "hardwired-3-bit-majority-table",
            "code_exposes_majority_on_named_family": maj_table.get(inst["tag"]),
            "code_exposes_count": False,
        }
    raise ValueError(code_id)


def call_D(n, code_id, inst):
    """One D invocation plus its (index, bit)-event trace, priced separately."""
    sat, trace, extra = run_decider(n, code_id, inst)
    tt = inst["tt"]
    events = [(x, (tt >> x) & 1) for x in trace]
    return {
        "sat": sat,
        "trace": trace,
        "events": events,
        "ones": sum(b for _, b in events),
        "actions": 1 + len(trace),
        "trace_bits": len(trace) * (1 + idx_width(n)),
        "extra": extra,
    }


def const_inst(n, sat_bit):
    return {"id": "const", "tag": "const", "tt": mask_all(n) if sat_bit else 0}


def clamp_count(val, N):
    return max(0, min(N, int(val)))


def mask_from_trace(trace):
    m = 0
    for x in trace:
        m ^= (1 << x)
    return m


# ---------------------------------------------------------------------------
# GENERATOR BANK (all declared before first run)
# ---------------------------------------------------------------------------
def gen_nested_diag(n, code_id, inst):
    """G67-1 NestedDiag67: Q_{j+1} = NOT D(Q_j), depth DEPTH <= 3."""
    N = 1 << n
    curr = inst
    answers, lens, ones, actions, trace_bits = [], [], [], 0, 0
    for _ in range(DEPTH + 1):
        r = call_D(n, code_id, curr)
        answers.append(r["sat"])
        lens.append(len(r["trace"]))
        ones.append(r["ones"])
        actions += r["actions"]
        trace_bits += r["trace_bits"]
        curr = const_inst(n, not r["sat"])
    desc_extra = (DEPTH + 1) * (3 + 2 * arg_width(n))
    t = sum(answers)
    key = (tuple(answers), tuple(lens), tuple(ones))
    return {
        "key": key,
        "rules": {
            "ND_vote": clamp_count(N // 2 + (1 if 2 * t > DEPTH + 1 else -1), N),
            "ND_last_bit": clamp_count(N // 2 + (1 if answers[-1] else -1), N),
            "ND_trace_ones_last": clamp_count(ones[-1], N),
        },
        "actions": actions,
        "trace_bits": trace_bits,
        "desc_extra_bits": desc_extra,
        "calls": DEPTH + 1,
        "key_repr": f"answers={answers}, lens={lens}, ones={ones}",
    }


def gen_diag_coset(n, code_id, inst):
    """G67-2 DiagCoset67: diagonal + coset pairing pi_h(x) = x XOR h."""
    N = 1 << n
    H = BUDGET["coset_generators_rule"]
    hs = [1, 2, 1 << (n - 2)]
    assert len(hs) <= BUDGET["max_coset_generators"]
    tt = inst["tt"]
    a_list, b_list, lens, ones = [], [], [], []
    actions, trace_bits = 0, 0
    for h in hs:
        tt_h = 0
        for x in range(N):
            if (tt >> (x ^ h)) & 1:
                tt_h |= (1 << x)
        inst_h = {"id": inst["id"] + f"@h{h}", "tag": inst["tag"], "tt": tt_h}
        a = call_D(n, code_id, inst_h)
        b = call_D(n, code_id, const_inst(n, not a["sat"]))
        a_list.append(a["sat"])
        b_list.append(b["sat"])
        lens.append((len(a["trace"]), len(b["trace"])))
        ones.append(a["ones"])
        actions += a["actions"] + b["actions"]
        trace_bits += a["trace_bits"] + b["trace_bits"]
    desc_extra = len(hs) * ((3 + 2 * arg_width(n)) + idx_width(n))
    s = sum(1 if b else -1 for b in b_list)
    key = (tuple(a_list), tuple(b_list), tuple(lens), tuple(ones))
    return {
        "key": key,
        "rules": {
            "DC_diag_sum": clamp_count(N // 2 + s, N),
            "DC_diag_vote": clamp_count(N // 2 + (1 if 2 * sum(b_list) > len(hs) else -1), N),
            "DC_trace_ones_h0": clamp_count(ones[0], N),
        },
        "actions": actions,
        "trace_bits": trace_bits,
        "desc_extra_bits": desc_extra,
        "calls": 2 * len(hs),
        "key_repr": f"a={a_list}, b={b_list}, lens={lens}, ones={ones}",
    }


def gen_diag_adaptive(n, code_id, inst):
    """G67-3 DiagAdaptive67: diagonal + adaptive query-state feedback."""
    N = 1 << n
    tt_state = inst["tt"]
    state_mask = 0
    answers, lens, ones = [], [], []
    actions, trace_bits = 0, 0
    for _ in range(DEPTH):
        r = call_D(n, code_id, {"id": "adaptive_state", "tag": "adaptive", "tt": tt_state})
        b = call_D(n, code_id, const_inst(n, not r["sat"]))
        answers.append((r["sat"], b["sat"]))
        lens.append((len(r["trace"]), len(b["trace"])))
        ones.append(r["ones"])
        actions += r["actions"] + b["actions"]
        trace_bits += r["trace_bits"] + b["trace_bits"]
        state_mask ^= mask_from_trace(b["trace"])
        tt_state ^= state_mask
    desc_extra = DEPTH * (3 + 2 * arg_width(n)) + (DEPTH + 1) * idx_width(n)
    key = (tuple(answers), tuple(lens), tuple(ones), state_mask)
    return {
        "key": key,
        "rules": {
            "AD_diag_last": clamp_count(N // 2 + (1 if answers[-1][1] else -1), N),
            "AD_trace_increment": clamp_count(N // 2 + (ones[-1] - ones[0]), N),
            "AD_trace_ones_last": clamp_count(ones[-1], N),
        },
        "actions": actions,
        "trace_bits": trace_bits,
        "desc_extra_bits": desc_extra,
        "calls": 2 * DEPTH,
        "key_repr": f"answers={answers}, lens={lens}, ones={ones}, state_mask={state_mask}",
    }


def gen_diag_threshold_shift(n, code_id, inst):
    """G67-4 DiagThresholdShift67: split on x_0 = 0 / 1, diagonalize each half."""
    N = 1 << n
    tt = inst["tt"]
    a_list, b_list, lens, ones = [], [], [], []
    actions, trace_bits = 0, 0
    for bit in (0, 1):
        tt_b = 0
        for x in range(N):
            if (x & 1) == bit and ((tt >> x) & 1):
                tt_b |= (1 << x)
        a = call_D(n, code_id, {"id": inst["id"] + f"|x0={bit}", "tag": "restrict", "tt": tt_b})
        b = call_D(n, code_id, const_inst(n, not a["sat"]))
        a_list.append(a["sat"])
        b_list.append(b["sat"])
        lens.append((len(a["trace"]), len(b["trace"])))
        ones.append(a["ones"])
        actions += a["actions"] + b["actions"]
        trace_bits += a["trace_bits"] + b["trace_bits"]
    desc_extra = 2 * (3 + 2 * arg_width(n)) + idx_width(n)
    s = sum(1 if b else -1 for b in b_list)
    key = (tuple(a_list), tuple(b_list), tuple(lens), tuple(ones))
    return {
        "key": key,
        "rules": {
            "TS_sum_half": clamp_count((N // 4) * sum(a_list) + s, N),
            "TS_sum_trace": clamp_count(ones[0] + ones[1], N),
            "TS_diag_increment": clamp_count(N // 2 + s, N),
        },
        "actions": actions,
        "trace_bits": trace_bits,
        "desc_extra_bits": desc_extra,
        "calls": 4,
        "key_repr": f"a={a_list}, b={b_list}, lens={lens}, ones={ones}",
    }


def gen_diag_cover_quotient(n, code_id, inst):
    """G67-5 DiagCoverQuotient67: exact cover by 4 top-bit blocks + diagonal."""
    N = 1 << n
    tt = inst["tt"]
    a_list, b_list, lens, ones = [], [], [], []
    actions, trace_bits = 0, 0
    block_len = 1 << (n - 2)
    for j in range(BUDGET["max_quotient_blocks"]):
        block_mask = ((1 << block_len) - 1) << (j * block_len)
        tt_j = tt & block_mask
        a = call_D(n, code_id, {"id": inst["id"] + f"@B{j}", "tag": "block", "tt": tt_j})
        b = call_D(n, code_id, const_inst(n, not a["sat"]))
        a_list.append(a["sat"])
        b_list.append(b["sat"])
        lens.append((len(a["trace"]), len(b["trace"])))
        ones.append(a["ones"])
        actions += a["actions"] + b["actions"]
        trace_bits += a["trace_bits"] + b["trace_bits"]
    desc_extra = BUDGET["max_quotient_blocks"] * (3 + 2 * arg_width(n)) + 2
    s = sum(1 if b else -1 for b in b_list)
    key = (tuple(a_list), tuple(b_list), tuple(lens), tuple(ones))
    return {
        "key": key,
        "rules": {
            "CQ_block_sum": clamp_count((N // 4) * sum(a_list) + s, N),
            "CQ_trace_sum": clamp_count(sum(ones), N),
            "CQ_diag_increment": clamp_count(N // 2 + s, N),
        },
        "actions": actions,
        "trace_bits": trace_bits,
        "desc_extra_bits": desc_extra,
        "calls": 2 * BUDGET["max_quotient_blocks"],
        "key_repr": f"a={a_list}, b={b_list}, lens={lens}, ones={ones}",
    }


def control_coset_involution(n, code_id, inst):
    """C67-0 CosetInvolutionControl: oriented pair-readout on h=1, NO diagonal.

    Evaluates C on one representative of each of the N/2 coset pairs {x, x^1}
    (x even), so #SAT = N/2 + Omega/2 exactly. Uses direct C-evaluations, NOT
    D's code/trace; isolates the factor-2 gain attributable to coset pairing.
    """
    N = 1 << n
    tt = inst["tt"]
    omega = 0
    evals = 0
    for x in range(0, N, 2):
        b0 = (tt >> x) & 1
        b1 = (tt >> (x ^ 1)) & 1
        omega += (2 * b0 - 1) + (2 * b1 - 1)
        evals += 2
    return {
        "key": ("direct_C_pair_readout",),
        "rules": {"CC_oriented_pair": clamp_count(N // 2 + omega // 2, N)},
        "actions": evals,
        "trace_bits": evals * (1 + idx_width(n)),
        "desc_extra_bits": idx_width(n),
        "calls": 0,
        "key_repr": "direct-C oriented coset pair readout (no D access)",
    }


GENERATORS = [
    ("G67-1", "NestedDiag67", gen_nested_diag),
    ("G67-2", "DiagCoset67", gen_diag_coset),
    ("G67-3", "DiagAdaptive67", gen_diag_adaptive),
    ("G67-4", "DiagThresholdShift67", gen_diag_threshold_shift),
    ("G67-5", "DiagCoverQuotient67", gen_diag_cover_quotient),
    ("C67-0", "CosetInvolutionControl", control_coset_involution),
]


def check_time():
    elapsed = time.perf_counter() - T0
    if elapsed > WALL_CAP:
        raise TimeoutError("BUDGET_ABORTED: wall-time cap exceeded")
    return elapsed


def main():
    result = {
        "room": 67,
        "script": "scripts/newmath_67_ground.py",
        "budget": BUDGET,
        "status": "OK",
        "shadow_test_verdicts": [
            {
                "id": "S1_folklore_oracle",
                "statement": "exists A, P^A = NP^A and PP^A != P^A",
                "verdict": "REFUTES every relativized count-extraction leg; distinct from BGS 1975 "
                           "TQBF collapse oracle satisfying PP^A = P^A; REPORT disagreement, never average",
            },
            {
                "id": "S2_Beigel1994",
                "statement": "exists A, P^{NP^A} not subset PP^A",
                "verdict": "REFUTES black-box poly-many NP-query search-to-count; published theorem statement",
            },
            {
                "id": "S3_Lemma56_1",
                "statement": "Rel is closed under composition; any crossing composite contains a "
                             "non-relativizing sign-preserving component",
                "verdict": "IMPORTED from papers/watson_constraints_crossing_56.md Lemma 56.1-56.3; "
                           "coset/adaptive/threshold/cover quotients are relativizing downstream maps",
            },
            {
                "id": "S4_Theorem58_2",
                "statement": "trace-to-count reader on Omega_N exists iff all N coordinates queried; "
                             "price >= N actions, >= N(1+ceil(log2 N)) trace bits",
                "verdict": "IMPORTED from papers/watson_trace_to_count_58.md Theorem 58.2/Cor 58.3; "
                           "binds every trace-value readout on circuit encoding",
            },
        ],
        "per_generator": {},
        "aggregate": {},
    }

    identity_failures = 0
    action_cap_violations = 0
    total_exact_instances = 0
    total_generator_runs = 0
    aggregate = {}

    for gid, gname, gfn in GENERATORS:
        grec = {
            "id": gid,
            "name": gname,
            "rules": None,
            "per_n": {},
            "collision_groups_total": 0,
            "sufficiency_total": 0,
            "failures_total": 0,
            "min_additive_error": None,
            "max_additive_error": 0,
            "first_failing_n": None,
            "first_failure": None,
            "first_collision": None,
            "max_actions": 0,
            "max_trace_bits": 0,
            "max_desc_extra_bits": 0,
            "majority_hits": None,
            "precision_hits": None,
            "precision_hits_D_TABLE_only": None,
            "distinct_predictions_per_n_code": {},
        }
        # rules are discovered from the first evaluated run below
        for n in BUDGET["n_values"]:
            N = 1 << n
            rows = instances(n)
            assert len(rows) <= BUDGET["max_instances_per_n"]
            expected = {"half": N // 2, "plus": N // 2 + 1, "minus": N // 2 - 1,
                        "thr_half": N // 2, "thr_plus": N // 2 + 1, "thr_minus": N // 2 - 1}
            for inst in rows:
                if inst["tag"] == "flip":
                    exp = (N // 2) + (1 if (popcount(inst["xstar"]) & 1) == 0 else -1)
                else:
                    exp = expected[inst["id"]]
                if inst["tt"].bit_count() != exp:
                    identity_failures += 1
                assert inst["tt"].bit_count() == exp, ("ground count identity", n, inst["id"])
            total_exact_instances += 1
            check_time()

            nrec = {"n": n, "N": N, "runs": [], "collision_groups": [], "sufficiency": {}}
            by_code = {cid: {} for cid in BUDGET["decider_code_ids"]}
            rule_names = None

            for inst in rows:
                count = inst["tt"].bit_count()
                maj = 2 * count > N
                desc_c = desc_C(n, inst["tag"])
                for code_id in BUDGET["decider_code_ids"]:
                    total_generator_runs += 1
                    d_desc = desc_D(n, code_id)
                    d_budget = q_of_desc(d_desc)
                    cap = ACTION_MULT * d_budget
                    out = gfn(n, code_id, inst)
                    if rule_names is None:
                        rule_names = sorted(out["rules"].keys())
                        grec["rules"] = rule_names
                    if grec["majority_hits"] is None:
                        grec["majority_hits"] = {r: 0 for r in rule_names}
                        grec["precision_hits_D_TABLE_only"] = {r: 0 for r in rule_names}
                    if nrec["sufficiency"] == {}:
                        nrec["sufficiency"] = {r: {"exact_hits": 0, "failures": 0,
                                                   "min_err": None, "max_err": 0}
                                               for r in rule_names}
                    assert sorted(out["rules"].keys()) == rule_names
                    if out["actions"] > cap:
                        action_cap_violations += 1
                    assert out["actions"] <= cap, ("ACTION_CAP", gid, n, code_id, inst["id"],
                                                    out["actions"], cap)
                    grec["max_actions"] = max(grec["max_actions"], out["actions"])
                    grec["max_trace_bits"] = max(grec["max_trace_bits"], out["trace_bits"])
                    grec["max_desc_extra_bits"] = max(grec["max_desc_extra_bits"], out["desc_extra_bits"])
                    errors = {r: abs(count - c_hat) for r, c_hat in out["rules"].items()}
                    for r, c_hat in out["rules"].items():
                        if (2 * c_hat > N) == maj:
                            grec["majority_hits"][r] += 1
                        if errors[r] < 1 and code_id == "D_TABLE":
                            grec["precision_hits_D_TABLE_only"][r] += 1
                    for r, err in errors.items():
                        s = nrec["sufficiency"][r]
                        if err < 1:
                            s["exact_hits"] += 1
                            grec["sufficiency_total"] += 1
                        else:
                            s["failures"] += 1
                            grec["failures_total"] += 1
                            if grec["first_failing_n"] is None:
                                grec["first_failing_n"] = n
                                grec["first_failure"] = {
                                    "n": n, "decider": code_id, "instance": inst["id"],
                                    "rule": r, "true_count": count, "predicted_count": out["rules"][r],
                                    "additive_error": err, "actions": out["actions"],
                                    "trace_bits": out["trace_bits"],
                                    "desc_D_bits": d_desc, "desc_C_bits": desc_c,
                                    "desc_extra_bits": out["desc_extra_bits"],
                                    "q_of_descD": d_budget, "action_cap": cap,
                                    "key": out["key_repr"],
                                }
                        s["min_err"] = err if s["min_err"] is None else min(s["min_err"], err)
                        s["max_err"] = max(s["max_err"], err)
                        grec["max_additive_error"] = max(grec["max_additive_error"], err)
                        if grec["min_additive_error"] is None:
                            grec["min_additive_error"] = err
                        else:
                            grec["min_additive_error"] = min(grec["min_additive_error"], err)
                    rec = {
                        "instance": inst["id"], "decider": code_id,
                        "exact_count": count, "majority": maj,
                        "desc_C_bits": desc_c, "desc_D_bits": d_desc, "q_of_descD": d_budget,
                        "action_cap": cap, "actions": out["actions"],
                        "trace_bits": out["trace_bits"], "desc_extra_bits": out["desc_extra_bits"],
                        "calls": out["calls"], "predicted": out["rules"], "errors": errors,
                        "key": out["key_repr"],
                    }
                    nrec["runs"].append(rec)
                    by_code[code_id][inst["id"]] = (count, maj, out["key"], rec)
                    check_time()

            # Exact code-visible collision audit: same (code_id, key), differing count
            for code_id, group_map in by_code.items():
                seen = {}
                for inst in rows:
                    count, maj, key, rec = group_map[inst["id"]]
                    seen.setdefault(key, []).append((inst["id"], count, maj, rec))
                for key, group in seen.items():
                    cnts = {c for _, c, _, _ in group}
                    if len(cnts) > 1:
                        g0, g1 = group[0], group[1]
                        entry = {
                            "n": n, "decider": code_id,
                            "key": str(key), "instances": [g[0] for g in group],
                            "counts": sorted(cnts),
                            "opposite_majority": len({g[2] for g in group}) > 1,
                            "first_pair": [g0[0], g1[0]],
                            "first_pair_counts": [g0[1], g1[1]],
                            "first_pair_actions": [g0[3]["actions"], g1[3]["actions"]],
                            "first_pair_predictions": [g0[3]["predicted"], g1[3]["predicted"]],
                        }
                        nrec["collision_groups"].append(entry)
                        grec["collision_groups_total"] += 1
                        if grec["first_collision"] is None:
                            grec["first_collision"] = entry

            grec["per_n"][str(n)] = nrec

        aggregate[gid] = {
            "name": gname,
            "rules": grec["rules"],
            "collision_groups_total": grec["collision_groups_total"],
            "sufficiency_total": grec["sufficiency_total"],
            "failures_total": grec["failures_total"],
            "first_failing_n": grec["first_failing_n"],
            "first_failure": grec["first_failure"],
            "first_collision": grec["first_collision"],
            "min_additive_error": grec["min_additive_error"],
            "max_additive_error": grec["max_additive_error"],
            "max_actions": grec["max_actions"],
            "max_trace_bits": grec["max_trace_bits"],
            "max_desc_extra_bits": grec["max_desc_extra_bits"],
            "majority_hits_of_280": grec["majority_hits"],
            "precision_hits_of_280": {
                r: sum(grec["per_n"][str(n)]["sufficiency"][r]["exact_hits"]
                       for n in BUDGET["n_values"])
                for r in grec["rules"]
            },
            "precision_hits_D_TABLE_only": grec["precision_hits_D_TABLE_only"],
            "distinct_predictions_per_n_code": {
                r: {
                    str(n): {
                        cid: sorted({x["predicted"][r]
                                     for x in grec["per_n"][str(n)]["runs"]
                                     if x["decider"] == cid})
                        for cid in BUDGET["decider_code_ids"]
                    }
                    for n in BUDGET["n_values"]
                }
                for r in grec["rules"]
            },
            "collision_groups_with_opposite_majority": sum(
                1 for n in BUDGET["n_values"]
                for c in grec["per_n"][str(n)]["collision_groups"] if c["opposite_majority"]
            ),
            "per_n_summary": {
                str(n): {
                    "collision_groups": len(grec["per_n"][str(n)]["collision_groups"]),
                    "sufficiency": grec["per_n"][str(n)]["sufficiency"],
                }
                for n in BUDGET["n_values"]
            },
        }
        result["per_generator"][gid] = grec
        check_time()

    result["aggregate"] = {
        "total_exact_instance_families": total_exact_instances,
        "total_generator_runs": total_generator_runs,
        "identity_failures": identity_failures,
        "action_cap_violations": action_cap_violations,
        "generators": aggregate,
        "q_check_all_runs_within_action_cap": action_cap_violations == 0,
        "two_currencies_kept_apart": True,
        "promoted_crossings": 0,
    }
    result["elapsed_s"] = round(time.perf_counter() - T0, 3)
    if result["elapsed_s"] > WALL_CAP:
        result["status"] = "BUDGET_ABORTED"
    assert identity_failures <= BUDGET["identity_failures_allowed"]
    assert action_cap_violations == 0
    out = Path(__file__).with_name("newmath_67_ground_results.json")
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "elapsed_s": result["elapsed_s"],
        "total_generator_runs": total_generator_runs,
        "identity_failures": identity_failures,
        "action_cap_violations": action_cap_violations,
        "summary": {
            gid: {
                "collisions": aggregate[gid]["collision_groups_total"],
                "suff": aggregate[gid]["sufficiency_total"],
                "fail": aggregate[gid]["failures_total"],
                "first_failing_n": aggregate[gid]["first_failing_n"],
                "max_actions": aggregate[gid]["max_actions"],
            }
            for gid in aggregate
        },
    }, indent=2))


if __name__ == "__main__":
    main()
