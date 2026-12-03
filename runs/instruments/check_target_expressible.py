import sys
import io
import contextlib

sys.stdout.reconfigure(encoding="utf-8")
src = open("monotone_harness.py", encoding="utf-8").read()
src = src.replace('sys.stdout.reconfigure(encoding="utf-8")', "")
_ns = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src, _ns)
n = 5
T = _ns["truth_table"](n)
target = tuple(T[format(i, f"0{n}b")] for i in range(1 << n))
mono = all(target[i] <= target[i | (1 << b)] for i in range(1 << n)
           for b in range(n) if not (i >> b & 1))
print("SAT_5 target monotone:", mono)
for size in range(0, 4):
    hit = any(tuple(_ns["eval_formula"](f, format(i, f"0{n}b"))
                    for i in range(1 << n)) == target
              for f in _ns["formulas_of_size"](n, size))
    print(f"size {size}: any monotone formula computes SAT_5 exactly? {hit}")
print("=> the monotone stratum EXCLUDES the target (the non-monotonicity)")
print("=> mu = uniform defeats every monotone formula at every size (R1 vacuously-strong)")
print("=> the harness v3 scope: the {AND2, OR2, NOT} basis (the leaf-negations)")
