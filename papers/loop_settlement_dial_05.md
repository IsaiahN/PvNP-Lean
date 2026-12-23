# Loop settlement_dial_05: dense-coset residual closed by fibre-average bound + summary-state shared enumeration

Scope: Tier C frontier link, manufacture round 5. No P=NP/P!=NP
claim, no TC0 claim; all separation shapes milestone-only.
HEAD at start: `5938fdb9` (dial_04), clean for our files.

DECIDES: (1) dial_04 residual — dense codes
`n^δ ≤ k ≪ mv < n` (dial_04 cap `B/2^k` vacuous): bound
extension or escaping family, with exact Ē and savings s;
(2) shared-guard exit — `w_d = Σ s_ℓ` growth, failing regime,
and a smarter summary-state enumeration. HOURS: derivation +
exact/normal numeric pass (recomputed this room); one kernel
build. PRIOR: dial_04 (min-cap coset tradeoff, full-support
Ē=n, residual gap verbatim), dial_03 (subcube tradeoff,
shared-block bias 5/16), dial_02 (tie scaling τ≈0.8√m·q).

## 1. DENSE COSETS: NO ESCAPE — fibre-average bound μ ≥ E_a[min(p_L,1−p_L)]

Cap threshold first (exact): `B = C(mv,⌊mv/2⌋)`,
`log₂B = mv − (1/2)·log₂(πmv/2) + o(1)` — computed: mv=100 →
log₂B = 96.349 (approx 96.352); mv=1000 → 994.691 (approx
994.691). So the dial_04 min-cap is vacuous iff
`k ≤ mv − (1/2)·log₂(πmv/2) + o(1)`, i.e. codimension
`mv − k ≥ (1/2)·log₂(mv) + O(1)` — throughout the dense regime
`k ≪ mv`. The cap argument is therefore the wrong instrument
there; the fibre-average argument below is dimension-free.

Theorem (candidate-internal). For any coset partition (linear
code C, dim k, mv varying coordinates, f = n−mv fixed) on
F_repMaj^d, with fibers indexed by fixed patterns a (f₁(a) fixed
ones), threshold `t_a = (n+1)/2 − f₁(a)` in V-weight, and
`p_L(a) = Pr[Bin(mv,1/2) < t_a]`:

  **μ ≥ Σ_a 2^{−f}·min(p_L(a), 1−p_L(a)) =: E_min**, and
  **Ē = mv·μ ≥ mv·E_min**, savings s = k.

Proof. In fiber a, every coset has V-weight average exactly
mv/2 (each varying coordinate is balanced on the coset, since
its coordinate functional is nonzero on C). If `t_a ≤ mv/2`,
a const-0 coset (all V-weights `< t_a`) would have average
`< t_a ≤ mv/2` — contradiction, so no const-0 cosets; all
below-threshold points lie in mixed cosets, each holding
`≤ 2^k` of the `p_L(a)·2^{mv}` below-threshold points, so
`μ_a ≥ p_L(a)`. Symmetrically if `t_a > mv/2`, no const-1
cosets (average would exceed mv/2) and `μ_a ≥ 1−p_L(a)`.
Hence `μ_a ≥ min(p_L(a), 1−p_L(a))` in all fibers; average
over a with weights `2^{−f}`. ∎ (Works for every linear code,
dense or not; subcube codes are the special case where the
bound is not tight.)

Regimes (E_min computed exactly, binomial sums, this room;
CLT form labelled where used):
- n=401: mv=401 (f=0): E_min = 0.500000, Ē ≥ 200.5 (actual
  Ē=n=401 by dial_04 full-support exactness);
  mv=200: E_min = 0.249206, Ē ≥ 49.841;
  mv=100: E_min = 0.165979, Ē ≥ 16.598;
  mv=40: E_min = 0.101624, Ē ≥ 4.065.
  Ratios E_min/A_n at n=401 (A_n=0.039770): 12.57, 6.27,
  4.17, 2.56 — μ exceeds the dial_03 tradeoff floor A_n by a
  growing factor in every dense regime tested.
- Scaling (normal approx., labelled): E_min ≈
  E[min(Φ(z),1−Φ(z))], z∼N(0, f/mv). At n=10⁶:
  mv=n^{1/2}=1000: E_min ≈ 0.0107, Ē ≥ 10.67, ratio to A_n ≈ 13.4;
  mv=n^{3/4}: E_min ≈ 0.0579, Ē ≥ 1829, ratio ≈ 72.5;
  mv=n: E_min = 0.5, Ē ≥ 5·10⁵.
  In particular whenever savings `s = k ≥ n^δ` forces
  `mv ≥ k ≥ n^δ`, μ ≥ c·min(1, √(mv/f)) ≫ A_n (≈√(2/(πn))):
  the ratio μ/A_n ≥ c·√(mv·n/f) ≥ c·n^{δ/2} → ∞. **No escaping
  dense family exists: μ small and s large simultaneously is
  impossible in this regime** — escape would need μ ≪ A_n with
  k ≥ n^δ, contradicted by μ ≥ E_min ≫ A_n. Random dense codes
  are worse than the bound (μ≈1 heuristic: a random affine
  coset of size 2^k with k≥n^δ straddles every threshold
  t_a∈(0,mv) w.h.p.), consistent with the bound being a floor.
Constant-suppressed Lean binding: `MissingLemma_DenseCosetBoundHyp`
(field `bound_exists`: `∃ c>0, c·√mv ≤ μ·√n` — the E_min bound
in the weaker `c·√(mv/n)` form, valid in all regimes above
since E_min ≥ c·min(1,√(mv/f)) ≥ c′·√(mv/n); the exact
expectation form is the paper statement, the Lean field is its
ordinary-term binding at skeleton grade).

## 2. SHARED-GUARD EXIT: w_d growth, failing regime, summary-state enumeration

Concrete growth family: per level ℓ a fresh shared block S_ℓ of
`s_ℓ` variables feeding all level-ℓ gates, private blocks
disjoint. Level-(ℓ+1) gates read level-ℓ outputs, so shared
variables of levels ≤ ℓ are linked into one component through
the shared level-ℓ blocks: `w_d = Σ_{ℓ≤d} s_ℓ` (single component
in the worst case). With s_ℓ = s constant: w_d = s·d, naive cost
`2^{sd}·poly`; savings guard `2^{w_d}·poly ≤ M·2^{n−c₀n^δ}`
fails exactly when `s·d ≥ n − n^δ − O(log n)`, i.e.
`d ≥ (n − n^δ)/s` — for d = Θ(n) the estimator is brute force,
exact failing term `2^{w_d}` at `w_d = n`. (ACC0 depth is
constant in the classical regime, but the skeleton quantifies
∀d; the guard is class membership, stated in dial_04.)

Smarter enumeration (exact): a shared block enters a majority
gate only through its Hamming sum. Conditional on block sums
`(σ_1,…,σ_d)`, σ_ℓ ∈ [0,s_ℓ], level gates depending on S_ℓ are
functions of σ_ℓ and their private (disjoint) inputs only, hence
independent given the sum vector; bottom-up DP over sum-vectors
is exact. State count `∏_ℓ (s_ℓ+1)` vs `2^{Σs_ℓ}`: at s=3,
log₂ states = 2d vs 3d (d=10: 4¹⁰ vs 8¹⁰, factor 1024× saving;
d=50: factor 2⁵⁰ ≈ 1.13·10¹⁵, recomputed). Guard exit improves
from `d ≥ (n−n^δ)/s` to `d ≥ (n−n^δ)/log₂(s+1)` — a constant
factor `s/log₂(s+1)` wider class, still exponential in d, still
failing at d = Θ(n/log s). Bias: 0 exact (sums are sufficient
statistics; no tie approximation). Tie-weighted variant
(dial_02 τ≈0.8√m·q): treating shared blocks by pivot-probability
weighting instead of enumeration costs poly but reintroduces
the dial_03 correlation bias at the first gate where a shared
block is pivotal with nonconstant conditional marginal — the
5/16 term is the obstruction, and τ-scaling only bounds the
probability a shared input is pivotal, not the bias conditional
on pivotality. Recorded as REFUSED as an exact method; the
summary enumeration is the survivor.

Checks (summary-state class, guard = state budget): 1 PASS
restricted (∀d,c in class; class widens dial_04's by the
`s/log₂(s+1)` factor); 2 PASS restricted (err 0 exact);
3 PASS candidate-internal (sufficient-statistic identity);
4 PASS iff `∏(s_ℓ+1)·poly` fits the shape, FAIL outside by the
state-count term at `d·log₂(s+1) ≥ n − n^δ`; 5 PASS (Lean §11:
`AccMajSummaryEstimatorHyp`, `SepAccMajSummary`,
`transfer_iff_hierarchyStep_AccMajSummary`,
`sepAccMajSummary_of_estimator`, `accMajSummary_prog_instance_final`,
construction `accMajSharedEstimator_of_summary`).
MILESTONE-ONLY. Remaining named: `accurate_summary`,
`AccMajSummarySepTransferHyp.transfer`, verdict replay,
`MissingLemma_DenseCosetBoundHyp.bound_exists` (now a proved-at-
paper-level bound at ordinary-term grade, Lean field binding).

## DOPPLER

Cluster: dense-coset residual + shared-guard exit terms.
N_before 2 (dense residual gap; w_d growth exit);
N_after 1 (summary-state guard term — the exit is now a
quantified class boundary, formulation term); net +1 by count
(residual gap closed by E_min bound; one narrower guard term
spawned); zoom +2 (fibre-average instrument, then block-sum
sufficient statistics); error_named yes (cap-vacuity threshold
k ≤ mv − (1/2)log₂(πmv/2); exit at d·log₂(s+1) ≥ n−n^δ).
ETA undefined (TC0 closure rate still 0; all closures here are
restricted-class).

## STOP

Dense cosets: **no escape** — μ ≥ E_min ≫ A_n whenever
k ≥ n^δ (ratio ≥ c·n^{δ/2}); cap-vacuity threshold computed
exactly; dial_04 residual closed. Shared guard: naive
enumeration exits at w_d = sd ≥ n−n^δ; summary-state enumeration
is exact and exits later (d·log₂(s+1) ≥ n−n^δ), §11 bound,
MILESTONE-ONLY. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §11 append. Warnings linter-only.
- Axioms: all `#print axioms` (54 incl. six new §11 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `5938fdb9`; one unrelated sister commit landed
  during the loop (`c5d1504e` at finish-check); our files only
  in this commit.
- Numerics: E_min exact binomial sums n=401 (mv=40..401),
  log₂B thresholds exact mv=100/1000, normal-approx regimes at
  n=10⁶ (labelled), summary-state cost table s=3 — scratch
  python in temp, recomputed this room.
