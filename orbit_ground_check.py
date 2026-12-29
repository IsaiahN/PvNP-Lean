"""Exact orbit-reduced F2 ground check at the smallest outside-budget size.

For a sample map sigma: Fin s -> Fin n with multiplicity profile
(m_v positions of multiplicity v), the stabilizer of sigma partitions
inputs by (a_v) = #ones among positions of multiplicity v, and
monomial orbits by (b_v) = #chosen positions of multiplicity v.
Since the ANF of a stabilizer-invariant function is stabilizer-invariant,
the exact degree-<=D feasibility system on the whole 2^n cube reduces to:

  sum_{b: sum b_v <= D} (prod_v C(a_v, b_v) mod 2) * coeff_b = [weight(a) >= j]

over window-good orbit classes (a_v).  Inconsistency gives a finite
dual certificate (NO); consistency gives the exact in-budget gate (YES).
"""
import math
from functools import lru_cache
from itertools import combinations

@lru_cache(None)
def Cmod2(n, k):
    if k < 0 or k > n:
        return 0
    return 1 if (k & ~n) == 0 else 0   # Lucas: C(n,k) odd iff k subset of n

def dfun89(n, eps):
    def go(m, e):
        if m < 10:
            return m
        return 3 * go(m // 10, e / 4.0) + math.ceil(math.sqrt(m * (math.log(1.0 / e) + 30.0)))
    return go(n, eps)

def partitions_of(total, max_part=None):
    if max_part is None:
        max_part = total
    if total == 0:
        yield ()
        return
    for p in range(min(total, max_part), 0, -1):
        for rest in partitions_of(total - p, p):
            yield (p,) + rest

def coin_types(s, n):
    """All multiplicity profiles of sigma: Fin s -> Fin n, up to permutation.
    Returns list of (m_v dict v->count of positions with multiplicity v)."""
    out = []
    for part in partitions_of(s):
        m = {0: n - len(part)}
        for v in part:
            m[v] = m.get(v, 0) + 1
        out.append((part, m))
    return out

def solve(a_rows, b_vars, labels, D):
    """F2 Gaussian elimination; returns True if consistent."""
    ncol = len(b_vars)
    lhs_mask = (1 << ncol) - 1
    piv = {}
    for a, y in zip(a_rows, labels):
        row = 0
        for j, b in enumerate(b_vars):
            if all(Cmod2(av, bv) for av, bv in zip(a, b)):
                row |= 1 << j
        r = row | (y << ncol)
        while True:
            lhs = r & lhs_mask
            if lhs == 0:
                if r >> ncol:
                    return False
                break
            p = lhs.bit_length() - 1
            if p in piv:
                r ^= piv[p]
            else:
                piv[p] = r
                break
    return True

def run_case(n, eps):
    s = (n + 9) // 10
    tau = eps / 2.0
    D = dfun89(n, eps)
    d = math.sqrt(10.0 * math.log(1.0 / tau) / n)
    print(f"n={n} eps={eps} tau={tau} s={s} Dfun89={D} windowDev(tau)={d:.6f}")

    # orbit variables b=(b_v) with sum b_v <= D
    results = []
    for part, m in coin_types(s, n):
        vs = sorted(m.keys())
        pos_vs = [v for v in vs if v > 0]
        a_ranges = [range(m[v] + 1) for v in vs]
        import itertools
        a_rows_all = list(itertools.product(*a_ranges))
        # variables: b_v <= min(m[v], D), total degree <= D
        b_ranges = [range(min(m[v], D) + 1) for v in vs]
        b_vars = [b for b in itertools.product(*b_ranges) if sum(b) <= D]
        for j in range(1, n + 1):
            good_rows, labels = [], []
            for a in a_rows_all:
                weight = sum(a)
                sw = sum(a[i] * vs[i] for i in range(len(vs)))
                if abs(sw / s - weight / n) < d:
                    good_rows.append(a)
                    labels.append(1 if weight >= j else 0)
            if not good_rows:
                continue
            ok = solve(good_rows, b_vars, labels, D)
            results.append((part, j, ok, len(good_rows), len(b_vars)))
    yes = sum(1 for r in results if r[2])
    no = sum(1 for r in results if not r[2])
    print(f"coin-type x threshold systems: {len(results)}  YES={yes}  NO={no}")
    for r in results:
        if not r[2]:
            print(f"  NO: part={r[0]} j={r[1]} rows={r[3]} vars={r[4]}")
            break
    return results

if __name__ == "__main__":
    import sys
    cases = [(64, 1/8), (65, 1/8), (66, 1/8), (64, 0.2499), (65, 0.2499)]
    if len(sys.argv) == 3:
        cases = [(int(sys.argv[1]), float(sys.argv[2]))]
    for n, eps in cases:
        run_case(n, eps)
        print()
