"""THE TAU_LIT(n) CENSUS (run 366): the target's literal-formula complexity
per toy window — the R1 ceiling's scaling datum.

For each n in {3, 4, 5}: the first size-stratum (the {AND2, OR2, NOT} basis,
the literal leaves) containing a formula that computes SAT_n exactly. The
R^circ_s's mu's defeat ceiling = tau_lit(n) (the run-364b finding: the mu's
defeat is vacuous for s < tau_lit, non-vacuous from s = tau_lit). The
scaling: tau_lit(n) vs n — the toy's own complexity ladder, the R1's
ceiling's law-candidate. No P vs NP claim.
"""
import sys

sys.stdout.reconfigure(encoding="utf-8")
src = open("monotone_harness.py", encoding="utf-8").read()
src = src.replace('sys.stdout.reconfigure(encoding="utf-8")', "")
_ns = {}
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    exec(src, _ns)


def tau_lit(n, cap=8):
    """The first size-stratum containing SAT_n exactly (the early-exit)."""
    T = _ns["truth_table"](n)
    target = tuple(T[format(i, f"0{n}b")] for i in range(1 << n))
    for size in range(0, cap):
        count = 0
        for f in _ns["lit_formulas_of_size"](n, size):
            count += 1
            if tuple(_ns["eval_lit_formula"](f, format(i, f"0{n}b"))
                     for i in range(1 << n)) == target:
                return size, count
    return None, None


for n in (3, 4, 5):
    tau, count = tau_lit(n)
    print(f"n={n}: tau_lit = {tau} (the hit-stratum's formula count: {count})")
print("the tau_lit(n) ladder = the R1 ceiling's scaling datum")
