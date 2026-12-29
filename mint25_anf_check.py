#!/usr/bin/env python3
"""
mint_25 (pivot): is mint_23's corrected engine MissingLemma_AlmanWilliams1hotSUM
TRUE or refutable?

The engine asks: a list {P_r} of degree-D F2 polys (D <= m^{1/2}) such that, on
EVERY subcube (column), >= 1-errProb of r match the target on the WHOLE subcube.
Target (mint_23's `oneHotSumBits`): the (m+1) bits of the integer sum N = sum x_i.

The strongest test is the full cube (I = univ, a subcube): there the target must
be matched exactly on ALL 2^m inputs by a single degree-D poly.  The exact degree
of a function = max |S| with nonzero ANF coefficient.  For a symmetric function
f(N) the ANF coefficients are  a_s = sum_{j=0}^{s} C(s,j) f(j)  (mod 2), so
deg = max{ s : a_s = 1 }.

We compute the exact ANF degree of (a) each sum-bit  b_k(N) = floor(N/2^k) mod 2,
and (b) each one-hot coordinate [N = j], over the full cube, and compare to
floor(sqrt(m)).
"""
from math import comb, isqrt

def anf_deg_symmetric(f, m):
    """f : value on count 0..m -> 0/1. Returns exact ANF degree over m bits."""
    deg = 0
    for s in range(0, m + 1):
        a = 0
        for j in range(0, s + 1):
            a ^= (comb(s, j) % 2) & (f(j) & 1)
        if a & 1:
            deg = s
    return deg

def bit_of_sum(k):
    return lambda N: (N >> k) & 1

def onehot_of_sum(j0):
    return lambda N: 1 if N == j0 else 0

print("== exact ANF degree of sum-bit b_k(N) over the full cube (m bits) ==")
print("   (engine allows D <= floor(sqrt(m)))")
for m in range(2, 21):
    dmax = isqrt(m)
    degs = [anf_deg_symmetric(bit_of_sum(k), m) for k in range(0, m + 1)]
    worst = max(degs)
    ok = worst <= dmax
    print(f"  m={m:2d}  sqrt(m)={dmax:2d}  max_k deg b_k = {worst:2d}   degs={degs}   all<=sqrt(m)? {ok}")

print()
print("== exact ANF degree of one-hot coordinate [N=j] over the full cube ==")
for m in range(2, 13):
    dmax = isqrt(m)
    degs = [anf_deg_symmetric(onehot_of_sum(j), m) for j in range(0, m + 1)]
    worst = max(degs)
    print(f"  m={m:2d}  sqrt(m)={dmax:2d}  max_j deg [N=j] = {worst:2d}   all<=sqrt(m)? {worst <= dmax}")

print()
print("== which bit is the culprit?  b_k degree vs k, m=16 ==")
m = 16
for k in range(0, m + 1):
    print(f"  k={k:2d}  deg b_k = {anf_deg_symmetric(bit_of_sum(k), m):2d}")
print()
print("VERDICT: if any required output bit has exact ANF degree > floor(sqrt(m)),")
print("         the WHOLE-subcube match is impossible for the allowed degree, and")
print("         mint_23's MissingLemma_AlmanWilliams1hotSUM is ALSO refutable")
print("         (same whole-subcube-vs-pointwise modelling gap).")
