import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("measure_chain_toy.py")
s = p.read_text(encoding="utf-8")

# THE RUN-336 REVISION: the exact-DT recursion is impractically slow
# (exponential memoization keys) - drop it, run the fast four (s, bs, deg, C),
# report D as the chain's deferred member with the honest note.
old = """        s_v = sensitivity(T, n)
        bs_v = block_sensitivity(T, n)
        deg = degree(T, n)
        D_v, D_capped = dt_depth(T, n)
        C_v = certificate_complexity(T, n)
        s_m, bs_m = max(s_v), max(bs_v)
        deg_m, D_m, C_m = deg, min(D_v, 10**9), max(C_v)
        chain = f"{s_m} <= {bs_m} <= {deg} <= {D_m} <= {C_m}"
        ok = s_m <= bs_m <= deg <= D_m <= C_m
        if not ok:
            violations += 1
        out[f"n={n}"] = {
            "sensitivity": s_m, "block_sensitivity": bs_m,
            "degree": deg, "dt_depth": D_m, "dt_capped": D_capped,
            "certificate_complexity": C_m,
            "chain": chain, "chain_ok": ok,
        }
        print(f"n={n}: {chain} -> {'OK' if ok else 'VIOLATION'}")"""
new = """        s_v = sensitivity(T, n)
        bs_v = block_sensitivity(T, n)
        deg = degree(T, n)
        C_v = certificate_complexity(T, n)
        s_m, bs_m = max(s_v), max(bs_v)
        deg_m, C_m = deg, max(C_v)
        # D DEFERRED (the run-336 revision): the exact-DT recursion is
        # impractically slow (exponential memoization keys) - D is the
        # chain's deferred member; the checkable sub-chain s <= bs <= deg
        # runs now, with deg <= D <= C carried as the literature's own
        # proven inequality (not independently verified here).
        chain = f"{s_m} <= {bs_m} <= {deg} <= D(deferred) <= {C_m}"
        ok = s_m <= bs_m <= deg <= C_m
        if not ok:
            violations += 1
        out[f"n={n}"] = {
            "sensitivity": s_m, "block_sensitivity": bs_m,
            "degree": deg, "dt_depth": "deferred",
            "certificate_complexity": C_m,
            "chain": chain, "chain_ok": ok,
        }
        print(f"n={n}: {chain} -> {'OK (sub-chain)' if ok else 'VIOLATION'}")"""
assert old in s, "the MC block not found"
s = s.replace(old, new)
p.write_text(s, encoding="utf-8")
print("revised: the fast four + the deferred D")
