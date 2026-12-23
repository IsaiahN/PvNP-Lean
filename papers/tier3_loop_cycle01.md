# Tier-3 relocation loop — cycle 01 (build-out)

Date: 2026-12-23. HEAD ~7a445210. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 01 answer consumed

WATSON room `papers/watson_tier3_degree_relocated.md` (commit 7a445210) verdict:
the relocated problem (estimate a high-degree symmetric threshold of the middle
output distribution) HAS a bounded, layer-propagating object — the K-cumulant /
order-r moment truncation (Tether Fig 12 :103-104) — and it re-hits the wall at
a quantified floor:

    accuracy floor:  r >= n^{c(d-1)/2} / delta
    cost ceiling:    r * log n <= n^{1-Omega(1)}
    RESIDUAL = empty  for c(d-1) >= 2   (depth 3)
    bounded           at depth d=2      (dial_14: r = n/log^2 n, bias o(1))

Mechanism (world, read): Edgeworth is divergent (Sellentin-Jaffe-Heavens
2017); Berry-Esseen floor C*rho/(sigma^3 sqrt n) needs independent summands and
lattice laws force the 1/sqrt n floor; the death families (random-subset Maj,
nested thresholds) are the maximal-dependence case where cumulants do not
truncate. Repo cross-checks already banked: dial_13 (random-subset Maj defeats
all methods), dial_14 (non-Gaussian limit law 2Phi(Z0)-1, variance = 1/3 exact),
dial_08 (delta_r = Theta(1/r), amplification E_d = Theta(min(1, n^{c(d-1)/2}/r))).

## Build-out: next concrete candidate (tail-only estimator)

Structural observation the WATSON record makes available: the top gate consumes
only the CDF value P[S >= theta] (a TAIL), not the density of S. The floor above
is a DENSITY-reconstruction floor (local CLT). A tail probability can be computed
from a coarser object than the full moment sequence:

  (a) Cramer / large deviations: I(a) = sup_k { k*a - lambda(k) }, where
      lambda(k) = log E[e^{k S}] = log E[ prod_i e^{k alpha_i g_i} ].
      Tail P[S >= theta] ~ exp(-n * I(theta/n)) reconstructed from lambda at a
      bounded set of k-values (the mgf, not the full moment sequence).
  (b) Littlewood-Offord / anti-concentration: bounds on P[S in a window] from
      the concentration of the gate-output multiset (this is the route
      Kane-Williams STOC2016 / STACS2017 use for depth-3 TC0).
  (c) truncated mgf of order r: lambda_r(k) = sum_{j<=r} kappa_j k^j / j!.

CANDIDATE STATEMENT to test: there is a bounded-order tail object (a) or (b)
that estimates P[S >= theta] to error o(1) at cost sub-exponential even when the
density floor r >= n^{c(d-1)/2}/delta is unaffordable. If true, depth-3 tail
estimation survives where density reconstruction does not; if false, the floor is
fundamental for the tail too (a genuine-absence / import statement, stop (b)).

## Cycle 01 disposition

- build-out: tail-only candidate (a)/(b)/(c) -> dial_50 ground test.
- relocated residual for WATSON-2: is the r >= n^{c(d-1)/2}/delta floor
  fundamental for threshold-circuit TAILS, or beatable by a non-moment object?
- NOTE: dial_49 (K-cumulant density reconstruction, exact error-vs-K tables) is
  a parallel leg of the same cycle 01 answer; consume with dial_50 when it lands.
