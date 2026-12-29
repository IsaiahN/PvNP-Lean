#!/usr/bin/env python3
"""
mint_25 numeric check -- the ENGINE MissingLemma_AlmanWilliamsLowDegList(eps).

Checks the numeric content of the Alman-Williams 2015 low-degree list
approximation as CTW STOC2026 Lemma 5.1 uses it:

  - good-column degree feasibility: sqrt(B) = n^{1-eps/4} <= n^{1-eps/6}
    where B = boundBSeq = n^{2-eps/2};
  - the exact-transform degree 2h ~ n^{5/2-eps} >> n^{1-eps/6};
  - the paper's list size / per-r error exponents (eps/100, eps/500);
  - the >= 1-errProb fraction bookkeeping (product over the 3 targets).

No proof content; arithmetic only.
"""
import math

def rpow(n, e):
    return math.exp(e * math.log(n)) if n > 0 else 0.0

def check(eps, n):
    B   = rpow(n, 2 - eps/2)      # good-column non-constant-gate bound
    D   = rpow(n, 1 - eps/6)      # allowed degree
    sqrtB = math.sqrt(B)          # AW degree for a threshold of B bits (O(sqrt B))
    D_exact = rpow(n, 5/2 - eps)  # exact-transform degree 2h ~ sizeBoundSeq
    return B, D, sqrtB, D_exact

print("== good-column degree feasibility: sqrt(B) <= n^(1-eps/6) ==")
for eps in (0.25, 0.5, 0.75):
    for n in (100, 1000, 10**6):
        B, D, sqrtB, Dex = check(eps, n)
        ok = sqrtB <= D * (1 + 1e-9)
        print(f"  eps={eps} n={n:>8}: B=n^{2-eps/2}={B:12.3e}  sqrtB={sqrtB:12.3e}  "
              f"D={D:12.3e}  sqrtB<=D? {ok}   exact 2h={Dex:12.3e}  D<=2h? {D<=Dex*(1+1e-9)}")

print()
print("== exponent comparison: 1-eps/4 < 1-eps/6 iff eps/4 > eps/6 (always, eps>0) ==")
for eps in (0.25, 0.5, 0.75):
    print(f"  eps={eps}: 1-eps/4={1-eps/4:.4f}  <  1-eps/6={1-eps/6:.4f}  -> {1-eps/4 < 1-eps/6}")

print()
print("== paper list size / error exponents (CTW Lemma 5.1) ==")
eps = 0.5
for n in (1000, 10**6):
    Rr_exp = rpow(n, eps/100)     # log2 Rr = n^{eps/100}
    err_exp = rpow(n, eps/500)    # per-r error 2^{-n^{eps/500}}
    Aa_exp = 10 * math.log(n, 2) * math.log(n, 2)  # n^{10 log n}: log2 = 10 (log2 n)^2
    print(f"  n={n:>8}: log2 Rr = n^{{eps/100}} = {Rr_exp:10.3e}   "
          f"per-r err 2^-n^{{eps/500}}, n^{{eps/500}}={err_exp:10.3e}   log2 Aa = n^{{10 log n}} exp {Aa_exp:10.3e}")

print()
print("== fraction bookkeeping: product over 3 targets ==")
for e in (1e-3, 1e-6, 1e-12):
    prod = (1 - e) ** 3
    print(f"  single-target err e={e:g}: product frac (1-e)^3={prod:.12f}  >= 1-3e={1-3*e:.12f}? {prod >= 1-3*e - 1e-15}")
print("  -> errProb_engine := 3*errProb_key still -> 0 (3 * o(1) = o(1)).")

print()
print("== as-stated (no good-column) refutation sanity: majority approx degree sqrt(h) ==")
for eps in (0.25, 0.5, 0.75):
    n = 1000
    h = rpow(n, 5/2 - eps) / 2
    sqrt_h = math.sqrt(h)
    D = rpow(n, 1 - eps/6)
    print(f"  eps={eps}: sqrt(h)={sqrt_h:10.3e}  D={D:10.3e}  sqrt_h>D (refutable)? {sqrt_h > D}")
print()
print("VERDICT: good-column degree feasible (sqrtB<=D); exact-transform degree too big;")
print("         the good-column restriction is what makes the AW degree fit. No proof content.")
