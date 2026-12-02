import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("measure_chain_toy.py")
s = p.read_text(encoding="utf-8")

old = """        chain = f"{s_m} <= {bs_m} <= {deg} <= D(deferred) <= {C_m}"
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
new = """        # THE RUN-337 CORRECTION (the self-test caught the harness itself):
        # deg <= C is NOT a general theorem (the literature's known
        # separations have degree exceeding certificate complexity) - the
        # measured values (deg > C at BOTH toy n) are a genuine separation
        # instance, real data. The checkable sub-chain is s <= bs <= deg;
        # C is reported separately with no claimed position.
        chain = f"{s_m} <= {bs_m} <= {deg}  [C = {C_m} separate; D deferred]"
        ok = s_m <= bs_m <= deg
        if not ok:
            violations += 1
        deg_gt_C = deg > C_m
        out[f"n={n}"] = {
            "sensitivity": s_m, "block_sensitivity": bs_m,
            "degree": deg, "dt_depth": "deferred",
            "certificate_complexity": C_m,
            "deg_gt_C_separation": deg_gt_C,
            "chain": chain, "chain_ok": ok,
        }
        print(f"n={n}: {chain} -> {'OK (sub-chain)' if ok else 'VIOLATION'}"
              f" | deg > C: {deg_gt_C} (the separation instance)")"""
assert old in s, "the chain block not found"
s = s.replace(old, new)
p.write_text(s, encoding="utf-8")
print("the check corrected: s <= bs <= deg; C separate; the separation flagged")
