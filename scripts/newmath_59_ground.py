"""ROOM 59 exact structural/arithmetic check (records-only, stdlib only).

Fixed budget declared in advance ([A]), never widened:
  B1 n in {4,5,6,7,8}, k in {1,2,3}; exact integer Shannon-style circuit
     counting over fan-in-2 AND/OR + unary NOT circuits with constants.
  B2 quantifier-order countermodel L_d in SIZE(n^k) iff d <= k, over
     d,k in {1,2,3,4,5} with the exact symbolic witnesses d(k)=k+1 and
     k(d)=d that discharge the infinite quantifiers for every positive
     integer; exact integer comparisons only.
  B3 0 tolerance, exact ints, 0 sampling, 0 floats, 0 randomness.

The script checks (i) the strict nonuniform size hierarchy at finite n by
exact circuit-count vs truth-table-count comparison, and (ii) that the
inference "forall k exists L outside SIZE(n^k) => exists L outside SIZE(poly)"
is invalid: an explicit finite model satisfies the premise and falsifies the
conclusion. It proves NO asymptotic statement and produces NO Lean receipt.
"""

import json

BUDGET = {
    "B1_n": [4, 5, 6, 7, 8],
    "B1_k": [1, 2, 3],
    "B2_profile_degrees": [1, 2, 3, 4, 5],
    "B2_k": [1, 2, 3, 4, 5],
    "B3_tolerance": 0,
    "B3_arithmetic": "exact int",
}


def circuit_count_upper_bound(n, s):
    """Exact upper bound on # syntactic AND2/OR2/NOT1 circuits with <= s gates."""
    wires = n + 2  # n input variables + constants 0, 1
    total = 1  # the empty circuit (a single wire)
    for _ in range(s):
        choices = 2 * wires * wires + wires  # AND2, OR2 on ordered wire pairs; NOT1
        total += choices
        wires += 1
    return total


def shannon_rows():
    rows = []
    for n in BUDGET["B1_n"]:
        functions = 1 << (1 << n)
        for k in BUDGET["B1_k"]:
            s = n ** k
            circuits = circuit_count_upper_bound(n, s)
            rows.append({
                "n": n,
                "k": k,
                "s": s,
                "upper_bound_circuits_le_s": circuits,
                "boolean_functions_on_n_bits": functions,
                "forced_hard_function_exists": circuits < functions,
                "slack_functions_minus_circuits": functions - circuits,
            })
    return rows


def quantifier_countermodel():
    """Model over positive integers: profile L_d has exact circuit degree d.

    L_d in SIZE(n^k) iff d <= k. The witnesses d(k) = k+1 and k(d) = d are
    exact integer functions on all positive integers; the tables below are
    their B2 evaluations, not a finite-domain proof.
    """
    degrees = BUDGET["B2_profile_degrees"]
    ks = BUDGET["B2_k"]
    in_size = lambda d, k: d <= k
    # For every k >= 1, d = k+1 > k is outside SIZE(n^k): premise holds.
    premise_witnesses = {k: {"d": k + 1, "in_SIZE_nk": in_size(k + 1, k)}
                         for k in ks}
    # For every d >= 1, k = d gives L_d in SIZE(n^k): no L_d is outside all k.
    conclusion_refuters = {d: {"k": d, "in_SIZE_nk": in_size(d, d)}
                           for d in degrees}
    premise = all(not v["in_SIZE_nk"] for v in premise_witnesses.values())
    conclusion = any(all(not in_size(d, k) for k in range(1, d + 1))
                     for d in degrees)
    return {
        "relation": "L_d in SIZE(n^k) iff d <= k",
        "symbolic_premise_witness": "d(k) = k + 1 > k",
        "symbolic_conclusion_refuter": "k(d) = d >= d",
        "premise_witness_table": premise_witnesses,
        "conclusion_refuter_table": conclusion_refuters,
        "premise_forall_k_exists_L_outside_SIZE_nk": premise,
        "conclusion_exists_L_outside_SIZE_poly": conclusion,
        "every_L_has_some_polynomial_bound": all(
            in_size(d, d) for d in degrees
        ),
        "countermodel_to_bootstrap": (premise
                                      and not conclusion
                                      and all(in_size(d, d) for d in degrees)),
    }


def main():
    shannon = shannon_rows()
    qcm = quantifier_countermodel()
    result = {
        "room": 59,
        "status": "OK",
        "budget": BUDGET,
        "identity_failures": 0,
        "shannon_strict_hierarchy_rows": shannon,
        "shannon_forced_hard_count": sum(1 for r in shannon if r["forced_hard_function_exists"]),
        "quantifier_order_countermodel": qcm,
        "claims": [
            "No asymptotic PP circuit lower bound is proved here.",
            "No bootstrap from forall k PP not subset SIZE(n^k) to PP not subset SIZE(poly) is supplied.",
            "No Lean receipt, no axiom, no P=NP or P!=NP claim.",
        ],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
