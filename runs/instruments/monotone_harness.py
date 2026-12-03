"""THE RESTRICTED-MODEL HARNESS v1 (run 361) — the C2 filler, the G-cell's
test ground at toy scale.

SCOPE (honest, v1): the attempt-family = the MONOTONE FORMULAS (the
fan-out-free circuit subclass) over the basis {AND2, OR2} with the variable
leaves — the n<=5 toy ground (the catalog wall, constraints-catalog 3.3(d)).
The full DAG-circuit family (the unrestricted fan-out) is the harness's v2.

THE CHECKS (the G-cell skeleton's R1-R4, keyed to
record/data/song_circuit_forms.md section 1):
  the enumeration: all monotone formulas of size <= s over n variables;
  the evaluation: each formula's truth table vs the toy's O (SAT_n via the
  run177 machinery);
  R1's shape: the size-s formulas' coverage of O (the defeat structure);
  R2's shape: the poly-checkability (the evaluation is the check —
  polynomial in the truth-table size by construction);
  the mu-consistency: the candidate weight-assignments over the test-blocks
  (the R^circ_s's weight-object form — the census-informed blocks).

Output: the enumeration's census + the size-strata's coverage. THE HONESTY:
this harness measures the toy's restricted-model ground; it PROVES nothing
about circuits at scale — the G-cell's candidates are FILTERS. No P vs NP
claim.
"""
import itertools
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

# ---------- the toy machinery (the run177 head, length-general) ----------
_src = Path("run177_toy_witness.py").read_text(encoding="utf-8")
_head = _src.split('say("TOY INSTANTIATION')[0]
_ns = {}
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    exec(_head, _ns)
parse_prefix, satisfiable = _ns["parse_prefix"], _ns["satisfiable"]




def lit_formulas_of_size(n, size):
    """The formulas over the LITERAL leaves (x_i and NOT x_i) - the
    {AND2, OR2, NOT}-basis family (the AC0-style restricted class)."""
    if size == 0:
        for k in range(n):
            yield ("var", k)
            yield ("not", ("var", k))
        return
    for sz1 in range(size):
        sz2 = size - 1 - sz1
        for f1 in lit_formulas_of_size(n, sz1):
            for f2 in lit_formulas_of_size(n, sz2):
                yield ("and", f1, f2)
                yield ("or", f1, f2)


def eval_lit_formula(f, bits):
    kind = f[0]
    if kind == "var":
        return int(bits[f[1]])
    if kind == "not":
        return 1 - eval_lit_formula(f[1], bits)
    if kind == "and":
        return eval_lit_formula(f[1], bits) & eval_lit_formula(f[2], bits)
    if kind == "or":
        return eval_lit_formula(f[1], bits) | eval_lit_formula(f[2], bits)
    raise ValueError(kind)



def truth_table(n):
    T = {}
    for i in range(1 << n):
        t = parse_prefix(format(i, f"0{n}b"))
        T[format(i, f"0{n}b")] = (1 if satisfiable(t) else 0) if t is not None else 0
    return T


# ---------- the monotone-formula enumeration ----------
# a formula: a nested tuple ('var', k) | ('and', f1, f2) | ('or', f1, f2)
# the size: the gate count (the internal nodes)

def eval_formula(f, bits):
    kind = f[0]
    if kind == "var":
        return int(bits[f[1]])
    if kind == "and":
        return eval_formula(f[1], bits) & eval_formula(f[2], bits)
    if kind == "or":
        return eval_formula(f[1], bits) | eval_formula(f[2], bits)
    raise ValueError(kind)


def formulas_of_size(n, size):
    """All monotone formulas with exactly `size` internal gates, over n vars."""
    if size == 0:
        for k in range(n):
            yield ("var", k)
        return
    for sz1 in range(size):
        sz2 = size - 1 - sz1
        for f1 in formulas_of_size(n, sz1):
            for f2 in formulas_of_size(n, sz2):
                yield ("and", f1, f2)
                yield ("or", f1, f2)

def main():
    n = 5
    T = truth_table(n)
    on_count = sum(T.values())
    print(f"SAT_{n}: {on_count} ON / {(1 << n) - on_count} OFF inputs")
    # the v2's coverage census (run 362): the DISTINCT truth-tables each
    # size-stratum realizes - the R1 defeat-structure's first datum (the
    # counting-volume shadow: the stratum's coverage < 2^n => some function
    # needs > size gates - the Shannon-style counting at toy scale)
    for size in range(0, 4):
        count = 0
        tables = set()
        for f in formulas_of_size(n, size):
            count += 1
            tables.add(tuple(
                eval_formula(f, format(i, f"0{n}b")) for i in range(1 << n)))
        space = 2 ** (1 << n)
        print(f"size {size}: {count} formulas enumerated, "
              f"{len(tables)} DISTINCT functions realized "
              f"(the volume {len(tables)} of the function-space {space} - "
              f"the fraction {len(tables) / space:.2e})")
    print("the coverage census complete - the R1's counting-volume shadow "
          "is the v2's first datum")
    # the v3: the LITERAL-leaves family's coverage (the expressive basis)
    print("the v3: the {AND2, OR2, NOT}-basis family (the literal leaves):")
    target = tuple(T[format(i, f"0{n}b")] for i in range(1 << n))
    for size in range(0, 3):
        count = 0
        tables = set()
        hit = False
        for f in lit_formulas_of_size(n, size):
            count += 1
            tt = tuple(eval_lit_formula(f, format(i, f"0{n}b")) for i in range(1 << n))
            tables.add(tt)
            if tt == target:
                hit = True
        print(f"  size {size}: {count} formulas, {len(tables)} DISTINCT functions, "
              f"SAT_5 expressible: {hit}")



if __name__ == "__main__":
    main()
