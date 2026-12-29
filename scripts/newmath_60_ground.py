#!/usr/bin/env python3
"""WATSON ROOM 60 exact finite ground: proof-carrying exact count / C_=P audit.

Records-only, self-contained, exact integer arithmetic. No Lean file edited,
no axiom, no P=NP / P!=NP claim. The fixed budget BUDGET is declared BEFORE
the first run and never widened post-hoc ([A]). Certificate bits, verifier
evaluation actions, query actions, leaves and desc_C are reported separately
and never summed (Fig 12 :125-126).

Output:
    scripts/newmath_60_ground_results.json
"""

import itertools
import json
import math
import time
from collections import defaultdict
from pathlib import Path

# ---------------------------------------------------------------------------
# FIXED BUDGET, DECLARED BEFORE THE FIRST RUN ([A]); NEVER RE-WIDENED
# ---------------------------------------------------------------------------
BUDGET = {
    "budget_id": "B60-fixed-pre-run",
    "n_values": [3, 4, 5, 6],
    "max_n": 6,
    "instance_families_per_n": [
        "half", "plus", "minus",
        "card_eq(n,k) for all k in 0..n",
        "flip(x*) for x* in {0, 1, 2^(n-2), 2^n-1}",
    ],
    "max_instances_per_n": "n + 8",
    "cnf_encoding": "canonical blocking CNF: one clause of length n per assignment z with tt[z]=0, blocking exactly z",
    "dedup_by_truth_table": "keep first name per distinct truth table at fixed n; record removed alias names as an audit diagnostic so equal-count collisions are never confused with same-formula aliases",
    "certificate_systems": {
        "TT": "N = 2^n bit claimed truth table tau; V accepts iff tau == tt(phi) and popcount(tau) == k",
        "DT": "ordered x_0<...<x_{n-1} constant-leaf decision tree, self-delimiting preorder (internal=1 bit '1', leaf='0'+value bit); bits = 3*L-1 for L leaves",
        "CountOnly": "canonical tau_k = lowest k bits set (N bits), shared by every phi with #SAT(phi)=k; V accepts iff tau == tau_k and popcount(tt(phi)) == k",
    },
    "verifier_action_model": "each system's verifier evaluates phi on all N = 2^n assignments (sum of leaf subcube sizes = N for DT); verifier_eval_actions = N [actions]",
    "exhaustive_tt_certificate_audit_max_n": 4,
    "exhaustive_tt_audit_counts": "2^(2^n) candidate tau per instance for n in {3,4}; for n in {5,6}, uniqueness by the exact condition tau == tt(phi) plus N single-bit-flip falsifier audits per instance",
    "q1_of_desc": "q1(d) = 8*d + 32 (carried fixed bar, rooms 46/53/54/55)",
    "q2_of_desc": "q2(d) = 2*d + 8 (tighter fixed bar, room 54)",
    "q1_coeff": 8,
    "q1_const": 32,
    "q2_coeff": 2,
    "q2_const": 8,
    "desc_C_convention": "3 + sum over g in 0..G-1 of (3 + 2*ceil(log2(n+g+1))), G = num_clauses + n (room-54 gate-description convention)",
    "collision_witness_cap": 20,
    "wall_time_cap_s": 300.0,
    "identity_failures_allowed": 0,
    "precision": "strict majority 2^n < 2*count at count = 2^(n-1) +/- 1; additive precision < 1",
    "separate_currencies": "desc_C [bits], certificate_bits [bits], verifier_eval_actions [actions], eq_queries [actions], threshold_queries [actions], leaves [leaves], count [count]; never summed",
    "refusals_booked_before_run": [
        "R1: finite ground is not an asymptotic theorem, not a kernel receipt, and not an impossibility proof outside this declared closure",
        "R2: EQ non-monotonicity: equality queries eliminate one candidate each; binary search requires the monotone threshold predicate #SAT(phi) >= k (PP-complete)",
        "R3: certificate_bits and verifier_eval_actions are different currencies and are never summed",
        "R4: equal-count collision of count-only certificates refutes phi-independence, not the existence of a sound phi-specific proof system",
        "R5: passing q1/q2 at n <= 6 is NOT a polynomial certificate-length law",
        "R6: no P=NP claim, no P!=NP claim, no PP subseteq NP claim, no PP subseteq P^{C_=P} claim",
        "R7: no sliderule re-widening after any number ([A])",
    ],
    "claim_boundary": "no P=NP claim, no P!=NP claim, formal condition on declared closure(Gamma60) only",
}
Q1_COEFF, Q1_CONST = BUDGET["q1_coeff"], BUDGET["q1_const"]
Q2_COEFF, Q2_CONST = BUDGET["q2_coeff"], BUDGET["q2_const"]
WALL_CAP = BUDGET["wall_time_cap_s"]
WITNESS_CAP = BUDGET["collision_witness_cap"]

T0 = time.perf_counter()


def q1(d):
    return Q1_COEFF * d + Q1_CONST


def q2(d):
    return Q2_COEFF * d + Q2_CONST


def desc_C(n, num_clauses):
    gates = num_clauses + n
    return 3 + sum(3 + 2 * math.ceil(math.log2(n + g + 1)) for g in range(gates))


# ---------------------------------------------------------------------------
# SHADOW TEST (decisive, emitted FIRST before any minting)
# ---------------------------------------------------------------------------
SHADOW_TEST = {
    "order": "run FIRST, before minting",
    "items": [
        {
            "id": "S1",
            "statement": "exists A, P^A = NP^A and PP^A != P^A (folklore oracle; distinct from BGS 1975 TQBF/PSPACE collapse oracle which satisfies PP^A = P^A; attribution disagreement reported, never averaged)",
            "verdict": "REFUTES every relativizing derivation of PP subseteq NP or PP subseteq P from P = NP; does NOT by itself decide C_=P^A subseteq NP^A for this specific A",
            "grade": "published/folklore barrier statement, no kernel receipt",
        },
        {
            "id": "S2",
            "statement": "Beigel 1994: exists A, P^{NP^A} not subseteq PP^A (Comput. Complexity 4:339-349)",
            "verdict": "REFUTES black-box polynomial-many NP-query search-to-count; gives no theorem PP subseteq P^{C_=P}",
            "grade": "published theorem statement, no kernel receipt",
        },
        {
            "id": "S3",
            "statement": "Rothe 1998/1999 (arXiv:cs/9809001, Thm 3.1): exists A such that C_=P^A contains a BPP^{xor P^A}-immune set, hence C_=P^A not subseteq PH^A and in particular C_=P^A not subseteq NP^A",
            "verdict": "REFUTES the universal relativized statement C_=P^A subseteq NP^A; establishes that C_=P subseteq NP is a non-relativizing open target, NOT a circular restatement of PP subseteq NP",
            "grade": "published theorem statement, no kernel receipt",
        },
        {
            "id": "S4",
            "statement": "cslib-frontier pinned rev: SharpSATExact_ceqPComplete, CeqP_subset_PP, coNP_subset_CeqP, NP_subset_coCeqP, coCeqP_subset_PP; Fortnow 1997 Classifications 4.5/4.8/4.10/4.11/4.13 and Theorem 4.14 P^PP = P^GapP; Complexity Zoo C=P = coNQP",
            "verdict": "SUPPORTS EQ is C_=P-complete, C_=P subseteq PP, and C_=P subseteq NP implies NP = coNP; explicit NO-MATCH for PP subseteq P^{C_=P} and for EQ in NP implying PP subseteq NP",
            "grade": "exact cslib declarations and published theorem statements, no kernel receipt",
        },
    ],
    "conditional_disjunction_on_folklore_oracle": (
        "If C_=P^A subseteq NP^A = P^A held on the S1 folklore oracle AND PP subseteq P^{C_=P} were "
        "a relativizing theorem, then PP^A subseteq P^{C_=P^A} = P^A, contradicting PP^A != P^A. "
        "No relativizing theorem PP subseteq P^{C_=P} surfaced in opened sources (NO-MATCH); "
        "S3 settles the non-relativization of C_=P subseteq NP on a different oracle."
    ),
}

# ---------------------------------------------------------------------------
# Exact truth tables, canonical CNFs, and instance bank
# ---------------------------------------------------------------------------

def popcount(x):
    return x.bit_count()


def parity_tt(n):
    N = 1 << n
    return sum((1 << x) for x in range(N) if popcount(x) % 2 == 1)


def tt_to_cnf(tt, n):
    """Canonical blocking CNF; clause (i, req) is satisfied iff x_i == req."""
    N = 1 << n
    clauses = []
    for z in range(N):
        if not ((tt >> z) & 1):
            clauses.append(tuple((i, 1 - ((z >> i) & 1)) for i in range(n)))
    return clauses


def eval_cnf(clauses, x):
    for cl in clauses:
        if not any(((x >> i) & 1) == req for i, req in cl):
            return 0
    return 1


def instance_bank(n):
    N = 1 << n
    p = parity_tt(n)
    out = []

    seen = {}
    aliases = []

    def add(name, tt):
        if tt in seen:
            aliases.append({"n": n, "kept": seen[tt], "alias_removed": name, "tt": str(tt)})
            return
        seen[tt] = name
        clauses = tt_to_cnf(tt, n)
        out.append({
            "name": name,
            "n": n,
            "N": N,
            "tt": tt,
            "count": popcount(tt),
            "clauses": clauses,
            "num_clauses": len(clauses),
            "desc_C": desc_C(n, len(clauses)),
        })

    add("half", p)
    add("plus", p | 1)                 # parity OR [x=0]
    add("minus", p & ~(1 << 1))        # parity AND NOT [x=1]
    for k in range(n + 1):
        tt = sum((1 << x) for x in range(N) if popcount(x) == k)
        add(f"card_eq({n},{k})", tt)
    for xstar in [0, 1, 1 << (n - 2), N - 1]:
        add(f"flip({xstar})", p ^ (1 << xstar))
    return out, aliases


# ---------------------------------------------------------------------------
# Certificate verifiers and exact minimal DT certificate via DP
# ---------------------------------------------------------------------------

def tt_verifier(tt, count, k, tau, N):
    """Returns True iff tau is a sound complete TT certificate for (phi,k)."""
    return tau == tt and popcount(tau) == k and count == k


def count_only_verifier(tt, count, k, tau, N):
    """Returns True iff tau is the canonical count certificate tau_k and count == k."""
    return tau == ((1 << k) - 1) and count == k and popcount(tau) == k


def dt_min_leaves_and_tree(tt, n):
    """Exact minimal constant-leaf ordered decision tree (x_0<...<x_{n-1})."""
    memo = {}

    def restricted_values(prefix, depth):
        # prefix already holds the fixed high-order bits at positions n-1..n-depth.
        free = n - depth
        return [(tt >> (prefix | tail)) & 1 for tail in range(1 << free)]

    def dp(prefix, depth):
        if (prefix, depth) in memo:
            return memo[(prefix, depth)]
        vals = restricted_values(prefix, depth)
        if all(v == vals[0] for v in vals):
            res = (1, ("L", vals[0]))
        else:
            d = depth
            left_leaves, left_tree = dp(prefix, d + 1)
            right_leaves, right_tree = dp(prefix | (1 << (n - 1 - d)), d + 1)
            res = (left_leaves + right_leaves, ("I", left_tree, right_tree))
        memo[(prefix, depth)] = res
        return res

    return dp(0, 0)


def dt_encode(tree):
    """Self-delimiting preorder bits: internal='1', leaf='0'+value bit."""
    out = []

    def go(t):
        if t[0] == "L":
            out.append(0)
            out.append(t[1])
        else:
            out.append(1)
            go(t[1])
            go(t[2])

    go(tree)
    return "".join(str(b) for b in out)


def dt_leaf_count(tree):
    return 1 if tree[0] == "L" else dt_leaf_count(tree[1]) + dt_leaf_count(tree[2])


def dt_tree_matches_tt(tree, tt, n):
    """Exact check: every leaf label equals tt on its entire subcube."""
    ok = True

    def go(t, depth, prefix):
        nonlocal ok
        if t[0] == "L":
            free = n - depth
            for tail in range(1 << free):
                if ((tt >> (prefix | tail)) & 1) != t[1]:
                    ok = False
        else:
            d = depth
            go(t[1], d + 1, prefix)
            go(t[2], d + 1, prefix | (1 << (n - 1 - d)))

    go(tree, 0, 0)
    return ok


def eq_worst_case_queries(N):
    """Adaptive equality queries over N+1 candidate counts: each NO removes 1."""
    return N


def eq_ascending_queries(k):
    """Canonical ascending equality search: k+1 queries to confirm count k."""
    return k + 1


def threshold_binary_search_queries(n):
    """Monotone predicate k <= #SAT(phi) on 0..2^n: n+1 queries."""
    return n + 1


# ---------------------------------------------------------------------------
# MAIN RUN
# ---------------------------------------------------------------------------

def main():
    identity_failures = 0
    instances = []
    removed_aliases = []
    rows = []
    audited_tt_candidates = 0
    audited_tt_false_accepts = 0
    audited_tt_accepted = 0
    audited_flip_falsifiers = 0
    audited_flip_false_accepts = 0
    q1_violations = {"TT": [], "DT": [], "CountOnly": []}
    q2_violations = {"TT": [], "DT": [], "CountOnly": []}

    for n in BUDGET["n_values"]:
        N = 1 << n
        bank_n, aliases_n = instance_bank(n)
        removed_aliases.extend(aliases_n)
        for inst in bank_n:
            tt = inst["tt"]
            count = inst["count"]
            clauses = inst["clauses"]
            k = count
            d = inst["desc_C"]
            tau_k = (1 << k) - 1

            # Identity: canonical CNF evaluates exactly to tt on all N inputs.
            for x in range(N):
                if eval_cnf(clauses, x) != ((tt >> x) & 1):
                    identity_failures += 1

            # TT certificate: exhaustive over all 2^N tau for n <= 4.
            if n <= BUDGET["exhaustive_tt_certificate_audit_max_n"]:
                for tau in range(1 << N):
                    audited_tt_candidates += 1
                    if tt_verifier(tt, count, k, tau, N):
                        audited_tt_accepted += 1
                        if tau != tt:
                            audited_tt_false_accepts += 1
                tt_min_bits = N
                tt_unique_exhaustive = True
            else:
                # Exact uniqueness by the verifier condition tau == tt, plus
                # fixed single-bit-flip falsifier audits at declared budget.
                for x in range(N):
                    tau = tt ^ (1 << x)
                    audited_flip_falsifiers += 1
                    if tt_verifier(tt, count, k, tau, N):
                        audited_flip_false_accepts += 1
                tt_min_bits = N
                tt_unique_exhaustive = False

            # DT certificate: exact minimal leaves via DP.
            min_leaves, tree = dt_min_leaves_and_tree(tt, n)
            dt_bits = 3 * min_leaves - 1
            dt_encoding = dt_encode(tree)
            if (len(dt_encoding) != dt_bits or dt_leaf_count(tree) != min_leaves
                    or not dt_tree_matches_tt(tree, tt, n)):
                identity_failures += 1
            if tt_verifier(tt, count, k, tt, N) is not True:
                identity_failures += 1
            if count_only_verifier(tt, count, k, tau_k, N) is not True:
                identity_failures += 1
            if count_only_verifier(tt, count, k, tau_k ^ (1 << 0), N):
                identity_failures += 1

            bar_row = {
                "TT_bits": tt_min_bits,
                "DT_bits": dt_bits,
                "CountOnly_bits": N,
                "q1_d": q1(d),
                "q2_d": q2(d),
            }
            for sys_name in ("TT", "DT", "CountOnly"):
                if bar_row[f"{sys_name}_bits"] > q1(d):
                    q1_violations[sys_name].append(f"{inst['name']}@{n}")
                if bar_row[f"{sys_name}_bits"] > q2(d):
                    q2_violations[sys_name].append(f"{inst['name']}@{n}")

            row = {
                "name": inst["name"],
                "n": n,
                "N": N,
                "num_clauses": len(clauses),
                "desc_C_bits": d,
                "count": k,
                "majority_strict": 2 * k > N,
                "TT_certificate_bits": tt_min_bits,
                "TT_encoding": f"{n}:{tt}",
                "TT_unique_exhaustive": tt_unique_exhaustive,
                "DT_min_leaves": min_leaves,
                "DT_certificate_bits": dt_bits,
                "DT_encoding": dt_encoding,
                "CountOnly_certificate_bits": N,
                "CountOnly_canonical_tau": tau_k,
                "verifier_eval_actions": N,
                "eq_worst_case_queries_actions": eq_worst_case_queries(N),
                "eq_ascending_queries_actions": eq_ascending_queries(k),
                "threshold_binary_search_queries_actions": threshold_binary_search_queries(n),
                **bar_row,
            }
            rows.append(row)
            instances.append(inst)

    # -----------------------------------------------------------------------
    # Equal-count pair collision / compression analysis
    # -----------------------------------------------------------------------
    by_count = defaultdict(list)
    for r in rows:
        by_count[(r["n"], r["count"])].append(r)

    equal_count_pairs = 0
    tt_collisions = 0
    dt_collisions = 0
    count_only_collisions = 0
    witnesses = []
    for (n_k, k), group in by_count.items():
        for a, b in itertools.combinations(group, 2):
            equal_count_pairs += 1
            # TT certificate is the exact truth table encoding.
            tt_same = a["TT_encoding"] == b["TT_encoding"]
            dt_same = a["DT_encoding"] == b["DT_encoding"]
            co_same = a["CountOnly_canonical_tau"] == b["CountOnly_canonical_tau"]
            if tt_same:
                tt_collisions += 1
            if dt_same:
                dt_collisions += 1
            if co_same:
                count_only_collisions += 1
            if len(witnesses) < WITNESS_CAP:
                witnesses.append({
                    "n": a["n"],
                    "a": a["name"],
                    "b": b["name"],
                    "count": k,
                    "TT_bits_a": a["TT_certificate_bits"],
                    "TT_bits_b": b["TT_certificate_bits"],
                    "DT_bits_a": a["DT_certificate_bits"],
                    "DT_bits_b": b["DT_certificate_bits"],
                    "CountOnly_tau_shared": co_same,
                    "CountOnly_bits": a["CountOnly_certificate_bits"],
                })

    # Independent identity check: distinct instance names at fixed n have distinct truth tables.
    per_n_tt = defaultdict(dict)
    for inst in instances:
        prev = per_n_tt[inst["n"]].get(inst["tt"])
        if prev is not None and prev != inst["name"] and inst["name"] != prev:
            identity_failures += 1
        per_n_tt[inst["n"]][inst["tt"]] = inst["name"]
    distinct_tt_certs = sum(len(per_n_tt[n]) for n in BUDGET["n_values"])
    distinct_dt_certs = len({(r["n"], r["DT_encoding"]) for r in rows})
    distinct_count_only_certs = len(by_count)
    M = len(rows)
    K = distinct_count_only_certs

    by_n_summary = []
    for n in BUDGET["n_values"]:
        sub = [r for r in rows if r["n"] == n]
        by_n_summary.append({
            "n": n,
            "N": 1 << n,
            "instances": len(sub),
            "distinct_counts": len({r["count"] for r in sub}),
            "TT_bits_uniform": 1 << n,
            "DT_bits_min": min(r["DT_certificate_bits"] for r in sub),
            "DT_bits_max": max(r["DT_certificate_bits"] for r in sub),
            "half_plus_minus_DT_bits": [r["DT_certificate_bits"] for r in sub if r["name"] in ("half", "plus", "minus")],
            "card_eq_DT_bits": [r["DT_certificate_bits"] for r in sub if r["name"].startswith("card_eq")],
            "verifier_eval_actions_uniform": 1 << n,
            "eq_worst_case_queries": 1 << n,
            "threshold_queries": n + 1,
        })

    elapsed = time.perf_counter() - T0
    status = "OK" if (elapsed <= WALL_CAP and identity_failures == 0
                      and audited_tt_false_accepts == 0 and audited_flip_false_accepts == 0) else "FAILED"

    result = {
        "room": 60,
        "status": status,
        "budget_aborted": elapsed > WALL_CAP,
        "wall_time_s": round(elapsed, 6),
        "budget": BUDGET,
        "shadow_test": SHADOW_TEST,
        "identity_failures": identity_failures,
        "removed_alias_names_same_truth_table": removed_aliases,
        "audited_tt_candidates_exhaustive": audited_tt_candidates,
        "audited_tt_accepted_exhaustive": audited_tt_accepted,
        "audited_tt_false_accepts": audited_tt_false_accepts,
        "audited_flip_falsifiers": audited_flip_falsifiers,
        "audited_flip_false_accepts": audited_flip_false_accepts,
        "by_n_summary": by_n_summary,
        "rows": rows,
        "collision_analysis": {
            "M_instances": M,
            "distinct_tt_certificates": distinct_tt_certs,
            "distinct_dt_certificates": distinct_dt_certs,
            "distinct_count_only_certificates": K,
            "inventory_compression_M_to_K": f"{M} -> {K}",
            "inventory_compression_ratio": round(M / K, 6),
            "equal_count_unordered_pairs": equal_count_pairs,
            "tt_certificate_collisions_among_equal_count_pairs": tt_collisions,
            "dt_certificate_collisions_among_equal_count_pairs": dt_collisions,
            "count_only_certificate_collisions_among_equal_count_pairs": count_only_collisions,
            "max_equal_count_class_size": max(len(g) for g in by_count.values()),
            "pairing_scope": "same input length n and same exact count k; distinct n are never paired",
            "witness_cap": WITNESS_CAP,
            "witnesses": witnesses,
            "interpretation": (
                "Count-only canonical tau_k collides for every equal-count pair; TT and canonical "
                "minimal DT certificates encode phi and therefore never collide on distinct truth "
                "tables. Phi-independent count certificates cannot be sound for #SAT(phi)=k without "
                "the 2^n-action truth-table verification; no per-instance certificate-bit saving "
                "follows from equal-count collision."
            ),
        },
        "bar_violations": {
            "q1": q1_violations,
            "q2": q2_violations,
            "first_q2_violation_by_system": {
                s: (q2_violations[s][0] if q2_violations[s] else None) for s in ("TT", "DT", "CountOnly")
            },
        },
        "eq_vs_threshold_reconciliation_room54": {
            "eq_worst_case_queries": "2^n = N (each NO removes one of N+1 candidate counts; no order information)",
            "eq_ascending_queries": "k+1 (matches room 54 M54-D: 9/10/8 at n=4, 17/18/16 at n=5, 129/130/128 at n=8)",
            "threshold_binary_search_queries": "n+1 (monotone PP predicate k <= #SAT(phi))",
            "separate_currency": "queries [actions], never added to certificate_bits [bits] or verifier_eval_actions [actions]",
        },
    }

    out = Path(__file__).with_name("newmath_60_ground_results.json")
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"status={status} elapsed={result['wall_time_s']}s M={M} K={K} "
          f"equal_count_pairs={equal_count_pairs} tt_false_accepts={audited_tt_false_accepts} "
          f"identity_failures={identity_failures} q2_first={result['bar_violations']['first_q2_violation_by_system']}")


if __name__ == "__main__":
    main()
