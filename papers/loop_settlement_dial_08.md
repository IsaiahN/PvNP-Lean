# Loop settlement_dial_08: Gaussian/moment estimator FAIL (covariance fixes variance, not shape) + inclusion-exclusion FAIL (2^{#top} term)

Scope: Tier C frontier link, manufacture round 8 (two NEW
families). No P=NP/P!=NP claim, no TC0 claim; milestone-only
labels carried. HEAD at start: `33a3f49d` (dial_07), clean.

DECIDES: (1) Gaussian/moment propagation with covariance —
does it answer the dial_01 covariance-drop term, and what is
the d-level recurrence/uniformity? (2) Björklund-style
inclusion-exclusion over top gates — cost by #top gates, class
where it wins or exact failing term. Minimum two dial/zoom
rounds on the top candidate (Gaussian: R1 order-2 closure,
R2 order-r Edgeworth). HOURS: exact computations (recomputed
this room: Gaussian biases, rational moment pair, δ_r values,
Bonferroni partial sums); one kernel build. PRIOR: gen_01
Candidate A (Pot_r, δ_r = Θ(1/r), recurrence
E_d = Θ(min(1, n^{c(d−1)/2}/r)), incompatibility at (3,2)),
gen_02 (nested product-law bias →0.479/0.5, mean-gap 0.1 term),
dial_03 (shared-block bias 5/16 — same common-cause shape).

## 1. GAUSSIAN/MOMENT ESTIMATOR: FAIL — covariance included still leaves Θ(1) shape bias

Candidate: propagate E[S], Var(S) (order-2 moments of each
gate's weighted input sum S, covariance of layer outputs
included), accept via Gaussian CDF Φ((ES−t)/√Var) (Berry–Esseen
invoked per level). Two dial/zoom rounds:

R1 (dial: order-2 Gaussian closure). On the nested family
(candidate-internal, p_j = 0.8 − 0.4j/(m−1), mean marginal 0.6,
threshold (m+1)/2, m=101; true acceptance 0.6000):
independence-Gaussian (variance without covariance) gives
0.982663, bias +0.382663; covariance-Gaussian (exact nested
Var = 1761.440) gives 0.595087, bias −0.004913 (limit
σ̂=0.416334, Φ(0.240192)=0.594909, bias −0.005091 at m→∞). So including covariance
repairs the variance term on this family — the dial_01
covariance-drop (bias 0.1 at order 1; product-law 0.479 in
gen_02 form) is answered *in the variance component*. But
Gaussian closure factors through moments ≤ 2, and the exact
rational pair below shows Θ(1) bias survives on a realizable
nested family:
μ = uniform on {0,1,2,3}, ν = (1/3, 0, 1/2, 1/6) (ν = μ +
(1/12)(1,−3,3,−1)): identical E[S]=3/2, E[S²]=7/2, Var=5/4
(verified in exact rationals this room), but
Pr[S≥1] = 3/4 vs 2/3 (difference 1/12). Both laws have
decreasing survival functions ((3/4,1/2,1/4), (2/3,2/3,1/6)),
hence are realizable as nested-threshold layer sums
(thresholds at the survival quantiles of a uniform scalar
input sum; quantile approximation error →0 in n). Any
estimator factoring through (mean, variance) — Gaussian
closure included — outputs one value for both, so bias
≥ (1/12)/2 = **1/24** on at least one member, at a single
gate. Berry–Esseen does not rescue: it controls sums of
*independent* summands; nested middle wires are functions of
one scalar (maximal dependence), and the pair shows the
Kolmogorov distance of such layer sums to their Gaussian
fit is Θ(1) in the worst case (shape/cumulant term, not
variance term). Check 2 FAIL, exact term 1/24 at one level.

R2 (zoom: order-r cumulant/Edgeworth closure). Factoring
through moments ≤ r inherits the gen_01 finite-difference
pair bias δ_r/2 with δ_r = Θ(1/r) (recomputed this room from
ε_max = 1/((r+2)C(r+1,⌊(r+1)/2⌋)): δ₁=1/3, δ₂=1/3, δ₃=1/5,
δ₅=1/7, δ₉=1/11, δ₁₉=1/21). d-level recurrence on the aligned
iterated-MAJORITY family (gen_01 solved form):
`E_{l+1} ≤ A_ℓ·E_l + δ_r` ⟹ `E_d = Θ(min(1, n^{c(d−1)/2}/r))`.
Error needs `r ≫ n^{c(d−1)/2}`; moment cost needs
`r·log n = o(n)` (log₂T = Θ(r log n)) — incompatible at
(d,c)=(3,2) (r ≫ n² vs r = o(n/log n)), exactly gen_01 A-R2.
Gaussian/Edgeworth closure does not avoid δ_r: at r=2 it is
δ₂/2 with δ₂=1/3 (pair above, sharper constant 1/24 for the
s₀=1 threshold); at growing r it is the same exponent
incompatibility. Uniformity in d fails: fixing r gives
E_d = Θ(1) after composition for every d ≥ 2 (amplification
of a constant per-level shape bias); growing r(d,c) breaks
cost at (3,2). Checks: 1 FAIL (exact term:
c(d−1)/2 − α > 0 outside c(d−1)<2); 2 FAIL (1/24 at r=2,
Θ(1) after composition; PASS only per-fixed-(d,c) in
c(d−1)<2 region — recorded as such); 3 FAIL
`MissingLemma_GaussianMomentHyp.accurate` (no opened source;
the pair is a candidate-internal refusal of the *form*, so
the field is refused, not merely ungrounded, at order 2);
4 PASS conditional in-region (2^{O(n^α log n)}), FAIL at
α ≥ 1; 5 PASS as bound field (§14). **Disposition: FAIL.**
Covariance inclusion answers the variance component of the
0.1 term (computed +0.382663 → −0.004913 on the nested
family) but the shape component δ_r survives at every fixed
closure order and the growing-order recurrence is
incompatible at (3,2).

## 2. INCLUSION-EXCLUSION OVER TOP GATES: FAIL general (2^{#top} term); restricted form collapses to §8

Shape: acceptance = Pr[∨ top gates fire]; IE over subsets T of
top gates: `Σ_T (−1)^{|T|} N(∧_{j∈T} gate_j=0)`, cost
`2^{#top}` subset evaluations.
R1 (full IE): depth-d size-n^c circuits can have
#top = Θ(n^c) (e.g. top OR-layer over n^c majority gates).
Cost term: `2^{Θ(n^c)}` subset evaluations — for c ≥ 2 this is
≫ 2^n already (super-brute-force); for c=1, 2^n vs required
2^{n−n^δ}: ratio 2^{n^δ} → ∞. Per-subset evaluations are
themselves counting problems on the restricted depth-(d−1)
circuit (brute force 2^n each ⇒ total 2^{#top+n}); with a
free exact per-subset oracle the subset count alone refuses
check 4. FAIL, exact term `2^{#top}`, #top = Θ(n^c) family.
R2 (zoom: partial IE / Bonferroni order τ): truncated sums
diverge as estimates (computed, independent Bern(1/2) top
gates, m=#top): m=100, τ=5: partial sum −2.13·10⁶ (error
−2.13·10⁶ vs true ≈1), next term 1.86·10⁷; m=1000, τ=10:
+2.52·10²⁰, next term 1.16·10²²; τ=20: +3.11·10³⁵. Terms
C(m,k)2^{−k} grow until k ≈ m/3, so truncation at any
τ = o(m) is useless; hybrid IE over bottom gates hits the
same count at the bottom layer. FAIL check 2/4 by the terms
above. Restricted form (recorded, not a new survivor): if
#top ≤ n − n^δ AND per-subset evaluations are exact in poly
time, IE fits — but poly per-subset evaluation on the
restricted circuit is exactly the §8–§12 DP classes
(disjoint/independent/shared-bounded), where DP already gives
the exact acceptance without IE. IE therefore adds no class:
**FAIL as an independent family; restricted form collapses
to §8.** Checks: 1 FAIL (#top=Θ(n^c) family at every (d,c));
2 FAIL truncated (exact terms above), PASS full only with
oracle; 3 FAIL (no opened Björklund transfer to depth-d
threshold top layers at this scope; per-subset evaluation is
the original counting problem); 4 FAIL `2^{Θ(n^c)}`;
5 PASS as bound field (§14 `MissingLemma_InclusionExclusionHyp
.accurate_topbounded`, guard = topBounded conjunction).

## DOPPLER

Cluster: Gaussian/moment + IE terms. N_before 2
(covariance-drop term — answered only in variance component;
shape term δ_r spawned); N_after 2 (shape-bias term at
closure order r; IE subset-evaluation term — per-subset
counting = original problem); net 0 (variance term closed,
shape term spawned; IE term refined to subset-evaluation
equivalence); zoom +2 (closure order, then truncation order);
error_named yes (1/24 exact pair; Bonferroni +2.52·10²⁰ at
m=1000, τ=10). ETA undefined.

## STOP

Gaussian/moment: FAIL — covariance fixes variance
(+0.382663 → −0.004913 on nested family) but shape bias
≥1/24 (r=2 pair, exact rationals) and δ_r recurrence
incompatible at (3,2) refuse all closure orders. IE: FAIL
general by 2^{Θ(n^c)}; truncated forms diverge (exact terms);
restricted form collapses to §8 DP. No survivor this round.
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §14 append. Warnings linter-only.
- Axioms: all `#print axioms` (65 incl. two new §14 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `33a3f49d` (dial_07); finish-check HEAD in
  report; our files only in this commit.
- Numerics: nested Gaussian biases (m=101 + independence/
  covariance variances, σ̂ integral), δ_r recomputed from
  ε_max formula (matches gen_01 values), exact rational pair
  (fractions module), Bonferroni partial sums — scratch
  python in temp, recomputed this room.
