# Loop settlement_dial_14: adversarial-family estimators — Gaussian Θ(1) limit bias, depth-2 moment survivor sketch, overlap-threshold dichotomy

Scope: Tier C frontier link, manufacture round 14. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_13 `841f5b57`, clean.

DECIDES: estimators for the dial_13 adversarial family
(`g_j = Maj(S_j)`, S_j random (n/2)-subsets, top Maj_m,
m=n): (1) Gaussian with exact overlap covariance; (2)
order-r moment closure at depth 2; (3) tensor/profile DP over
the thresholded overlap graph. HOURS: exact enumeration
(n≤16) + limit-law integral + overlap-graph simulation
(recomputed); one kernel build. PRIOR: dial_08 (δ_r shape
term, 1/24 pair), dial_13 (adversarial costs), dial_06
(profile injectivity).

## 1. GAUSSIAN WITH EXACT OVERLAP COVARIANCE: FAIL at shifted thresholds (Θ(1) limit bias); exact only by symmetry at centre

Gate sums Y_j = Σ_{i∈S_j}(2x_i−1)/√|S_j| are jointly
asymptotically Gaussian (finite-dimensional CLT for sums of
independent vectors) with corr(Y_i,Y_j) = |S_i∩S_j|/(n/2) ≈ 1/2
for random subsets. But the top acceptance is a function of
m=n growing coordinates: writing Y_j ≈ √ρ·Z₀ + √(1−ρ)·Z_j
(ρ≈1/2 common factor), `Σ_j sign(Y_j)/m →ᵈ 2Φ(Z₀) − 1`
(Z₀ standard normal) — a **non-Gaussian limit law**
(variance of limit = E[(2Φ(Z)−1)²] = 0.3348, computed).
Exact finite-n enumeration (random subsets, fixed seed,
odd |S_j|, continuity-corrected Gaussian with exact
enumerated mean/variance): n=12, shift 1: true 0.461914,
Gauss 0.446248, bias −0.015666; n=16, shift 2: true 0.406631,
Gauss 0.377639, bias **−0.028993**; n=16, shift 0: bias
+0.010353 (tie-mass artefact). Limit bias at relative
threshold θ (Σg/m ≥ 1/2+θ): θ=0.1 → −0.0179, θ=0.2 → **−0.0353**,
θ=0.3 → −0.0480 (Gauss-matching-variance vs limit law,
computed by quadrature). So bias does not vanish as
n→∞ at any fixed θ≠0: **Θ(1) shape term**, the dial_08 δ₂
phenomenon in limit form (Gaussian closure = order-2 moment
factorization; the limit law's third+ cumulants are
nonzero). At the symmetric threshold θ=0 the estimate is
exact by complement symmetry (both sides 1/2) — the only
exact point. Worst-case subsets (nested S_j) embed the
dial_08 rational pair ⇒ bias ≥1/24 there as well (§20 field
`MissingLemma_GaussianOverlapHyp.accurate` refused general;
Berry–Esseen per finite-dimensional marginal does not
control the growing-dimensional orthant probability).
Checks: 1 FAIL (shifted-threshold family, every n); 2 FAIL
(exact terms above, →−0.0353 limit); 3 FAIL (no opened
Gaussian-orthant theorem at growing dimension with this
correlation structure — candidate-internal limit computation
is the refusal); 4 PASS (covariances from overlaps are
poly-time via hypergeometric/binomial sums per pair);
5 PASS (§20 field).

## 2. MOMENT CLOSURE AT DEPTH 2: conditional survivor sketch (order r(n)→∞ fits shape at depth 2 only)

Estimator: compute moments of Σg_j up to order r (joint gate
moments via Venn regions of ≤r subsets, DP state
∏|S_j| ≤ n^r per tuple, m^r tuples ⇒ cost
exp(O(r·log(mn)))), then output the midpoint of the moment-LP
bounds for Pr[Σg ≥ thr] (LP over laws on {0,…,m} matching
moments ≤ r; dual has r+1 constraints).
Bias: any two laws on {0,…,m} with equal moments ≤r differ
at a step threshold by ≤ δ_r (finite-difference extremal
pair, dial_08: δ_r = Θ(1/r), values 1/3,1/3,1/5,1/7,1/11,1/21
recomputed dial_08; upper bound via polynomial approximation
of the step function / LP duality — candidate-internal
sketch, named field below). Minimax error ≤ δ_r/2.
Choose r = r(n) with r→∞, r·log(mn) ≤ n^{1−Ω(1)}: e.g.
r = n/log²n gives cost exp(O(n/log n)) ≤ 2^{n−n^{1/2}}
eventually (shape δ=1/2) and bias O(log²n/n) = o(1).
Depth-2 specificity (exact scope): there is no amplification
recurrence — one top gate, error = δ_r/2 directly. At
depth ≥3 the dial_08 recurrence
E_d = Θ(min(1, δ_r·n^{c(d−1)/2})) reappears and the same
choice fails at (3,2) (dial_08 incompatibility verbatim).
Checks (depth ≤ 2 only): 1 PASS-restricted (∀d≤2, ∀c; r
depends on (d,c) only through budget split); 2 PASS-
restricted (bias O(1/r), r=n/log²n ⇒ o(1)); 3 CONDITIONAL
pass at paper level (LP-duality/moment bound is
candidate-internal derivation sketch — the named field
`MissingLemma_MomentClosureDepth2Hyp.accurate` in §20 carries
it at skeleton grade; opened support: none claimed beyond
the finite-difference computation dial_08); 4 PASS-restricted
(cost exp(O(r log(mn))) fits shape at chosen r); 5 PASS (§20).
Disposition: **conditional survivor at depth ≤ 2,
MILESTONE-ONLY** (not depth ≥3, not TC0). This is the first
round in which a named-field estimator reaches o(1) on the
adversarial family — precisely because depth is 2 and no
amplification applies.

## 3. THRESHOLD OVERLAP-GRAPH DP: dichotomy FAIL (giant component or independence bias)

Threshold graph on gates: edge iff |overlap − n/4| > τ
(noise σ ≈ √n·0.35·… hypergeometric std ≈3.5 at n=200,
computed). Simulation (n=m=200, random (n/2)-subsets,
recomputed): τ=3 (≈0.86σ): 6328 edges, one component of 200;
τ=7 (≈2σ): 676 edges, still one component of 200 ⇒
component DP states exponential (profile over giant
component = dial_13 cost). τ=10 (≈2.9σ): largest components
10,8,7,5 (138 components) ⇒ DP cheap, but dropped edges are
essentially all of them: treating components independently
= independence approximation, whose bias at n=16 scale is
exact: Gaussian-independence estimate 0.226627 vs true
0.406631, bias **−0.180004** (vs exact-covariance Gaussian
−0.028993 from §1). Perturbation bound form: dropping weak
edges shifts Var(Σg) by Δ = Σ_{dropped} 2Cov(g_i,g_j),
acceptance shift ≈ φ(z)·Δ/(2σ³)-scale — at random subsets
Δ/Var = Θ(1) whenever the threshold disconnects the graph,
since typical overlaps carry corr ≈1/2 (not weak). There is
no τ with both small components and small dropped mass:
overlap deviations concentrate (σ≈√n/4·√… ≈3.5 at n=200)
while typical overlap n/4 carries the correlation. Checks:
1 FAIL general (both τ regimes exhibited); 2 FAIL (bias
−0.180004 exact at disconnected regime); 3 FAIL
`TensorOverlapEstimatorHyp.accurate_weakbounded` guard is
vacuous on random subsets (no τ satisfies it with o(1) bias);
4 PASS cost-wise at τ=10 only; 5 PASS (§20 field).
**Disposition: FAIL** — thresholding cannot manufacture the
component structure the DP needs.

## DOPPLER

Cluster: adversarial-family estimator terms. N_before 3
(Gaussian shape term at depth 2; moment-order tradeoff;
overlap-component structure); N_after 2 (depth-2 moment-LP
field — survivor at depth≤2 only; threshold-graph dichotomy
term); net +1 (moment-closure term closed at depth 2 by
r(n) choice, depth≥3 term spawned as the boundary);
zoom +2 (limit law, then graph threshold); error_named yes
(limit bias −0.0353 at θ=0.2; independence bias −0.180004
exact). ETA undefined.

## STOP

Gaussian+covariance: FAIL (Θ(1) limit bias at shifted
thresholds; exact only at centre by symmetry). Moment
closure: conditional survivor at depth ≤2 via order-r LP
midpoint (r=n/log²n, cost fits shape, bias O(1/r)) —
MILESTONE-ONLY, depth≥3 excluded by dial_08 recurrence.
Threshold-overlap DP: FAIL dichotomy (giant component vs
−0.180 independence bias). No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §20 append. Warnings linter-only.
- Axioms: all `#print axioms` (92 incl. three new §20 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_13 `841f5b57`; our files only.
- Numerics: exact enumeration n=12/16 (Gaussian biases
  −0.015666/−0.028993, independence bias −0.180004), limit-law
  integral (Var 0.3348, biases θ=0.1/0.2/0.3), overlap-graph
  simulations n=m=200 (τ=3: 6328 edges one component; τ=7:
  676 edges one component; τ=10: largest comp 10) — scratch
  python in temp, recomputed this room. One discarded pass:
  initial overlap thresholds (τ=14/28/50) used σ≈√n/2;
  hypergeometric σ≈3.5 at n=200 corrected before quoting.
