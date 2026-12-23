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
## Cycle 01 density leg (dial_49, commit 3ac55b59) — RE-HITS THE WALL, exact

dial_49 built the K-cumulant object exactly (mu_k via Stirling-2nd-kind from
dial_48 gate-product sums; validated 0.0 vs brute n<=16) and measured
reconstruction error vs K on 10 death families (n=80). Verdict: NO n-independent
K drives error->0. Two-sided EXACT dichotomy (every family defeats >=1 route):

- LP route (sharp Chebyshev-Markov bound on P[S>=theta]): half-width at fixed K
  is Theta(1) because support is {0..m}, m=n, so the LP is exact only at K=m=Theta(n).
  Fails on spread/Gaussian-like families (ident/thrshift/exp/randSubEns/shared:
  width .26-.45 at K=8); succeeds only on 2-atom families (repMaj/domtail, width 0
  at K=2 -- unique 2-moment measure on [0,m]).
- Edgeworth route: remainder phi(z)*lambda_K*He_{K-1}(z)/K! non-decaying because
  standardized cumulants are O(1) on correlated families (domtail lambda3=1.155,
  lambda4=-.667; repMaj lambda4=-1.968; shared lambda4=-.857). Fails on
  non-Gaussian; succeeds only on CLT-like ident/thrshift (lambda4=-2/n->0).

Spread-fixed-shape families (nested/exp/randSubEns/shared) kill BOTH.
Gaussianity proxy correlation INVERTED: corr(|lambda4|, LP width)=-0.73 (LP wins
on the MOST non-Gaussian 2-atom families; Edgeworth on the Gaussian ones).
Coupling: dial_48 restriction is EXACTLY measure-preserving (n=8 enum diff 0.00)
=> NULL coupling; restriction does not move families into the success region
(zero-fix model resolves against the candidate). Required order grows with n,
not depth d. Incompatible pair a survivor would need: (LP) K=n^o(1) pinning
Theta(n)-support measures, vs (Edgeworth) lambda_k=o(1) for correlated middle
gates -- cannot both hold. No survivor; no Lean skeleton. No P=NP/P!=NP claim.

## Cycle 01 disposition (updated)

- density leg: DEAD (dial_49, exact terms above). Confirms WATSON 7a445210 floor.
- build-out: tail-only candidate (a)/(b)/(c) -> dial_50 ground test (CYCLE 02).
- NEW structural fact for the residual: the two-sided LP/Edgeworth dichotomy +
  NULL restriction coupling. Threaded into dial_50 and WATSON-2 as follow-ups.
- relocated residual for WATSON-2 (cycle 02): is the r >= n^{c(d-1)/2}/delta floor
  fundamental for TAILS, and does the LP/Edgeworth dichotomy hold for tail objects
  (i.e. is a single object good on BOTH discrete and Gaussian regimes possible, or
  is an import needed)?
