# Loop frontierb3b_mint_35: Mint26's `MissingLemma_LTFWeightIndepRestriction` (A)-path attempt — EO fiber route REFUTED as weight-independent path; exact spectral window + scale-invariance discharged; minimal spectral field named

DECIDES: Mint26's `MissingLemma_LTFWeightIndepRestriction` (Peres 2004 / Kane
2014 / CTW STOC2026 weight-independence via random restriction for LTFs), the
cited/capped external theorem behind mint_26's reductions
`thm45AvgCoverage_of_ltfWeightIndepRestriction` /
`thm45PartitionSelection_of_ltfWeightIndepRestriction`. Attempt (A): the genuine
construction, time-boxed to one loop with capped reduce-loop.
HOURS: Python exact-enumeration checks FIRST (n ≤ 10, five weight families,
two threshold regimes); one separate Lean file
(`lean/FrontierB3bMint35.lean`, namespace `FrontierB3bMint.Mint35`, importing
`FrontierB3bMint26`) built via the serialized slot (owner mint-35): EXIT=0,
0 warnings, 0 errors, 0 sorryAx, trio axioms `[propext, Classical.choice,
Quot.sound]`.
PRIOR CASE: mint_26 (Stage 66): bounded-weight Thm 4.5 discharged unconditionally
for universal `W0 : Nat`; the unbounded-weight gap reduced to
`MissingLemma_LTFWeightIndepRestriction` (`∃ C0 ≥ 0, ∀ g k, ∑_I gateBadSpecs
≤ C0·k/√n·2^{n-k}·C(n,k)`), capped and uninhabited.
ANALOGUE: Peres/Kane weight-independence is a *spectral* (ℓ₂-normalized)
Littlewood–Offord anti-concentration phenomenon: random restrictions of LTFs
are non-constant with probability O(k/√n) regardless of the weight scale,
because LTFs are scale-invariant and the relevant window length is measured
against the outside weight scale.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound or CAPP claim.
The Mint26 statement is NOT discharged here; the minimal analytic remainder is
named `MissingLemma_SpectralLO` (capped, uninhabited).

## STAGE 75A: PYTHON CHECK — statement true as stated, EO route refuted

Exact enumeration (average bad fraction over all k-subsets I and all
2^{n-k} specs, n ≤ 10): equal weights (majority), superincreasing (2^i),
one huge + unit weights (M = 10^3 and 10^6), weights 1..n, random weights in
[-100,100], thresholds at the median. In all families the ratio
(average bad fraction)/(k/√n) stayed ≤ ≈ 0.78 — no counterexample, and no
corrected bounded-weight hypothesis is needed for the statement's truth.
The capped scale-invariant spectral majorant
`min(1, (1 + W_I/‖w_J‖₂)/√(m_J+1))` (m_J = outside support size) averaged
to ratio ≤ ≈ 0.97 in the same tests and is invariant under M → 10^6 scaling.

The same enumeration REFUTES the repo's EO fiber route as a weight-independent
path: the averaged `W_I · FmaxSpec` mass divided by (k/√n) reached ratio
≈ 110 for (1000, 1, …, 1) weights and grows linearly under weight scaling,
while the true bad fraction is unchanged. Reason (proved in Lean below):
scaling all weights of a gate by λ > 0 leaves its evaluation — hence
`gateBadSpecs` — invariant, but scales `W_I = Σ_{i∈I}|w_i|` by λ with
`FmaxSpec` unchanged (fiber partition is unchanged). So NO uniform constant
can bound `∑_I W_I·FmaxSpec` by `C0·k/√n·total`. Weight-independence must
come from a scale-normalized window bound, not the raw fiber bound.

## STAGE 75B: DISCHARGED BUILDING BLOCKS (kernel-checked)

1. **Exact spectral window** — `gateNonConstOnColumn_iff`: a gate is
   non-constant on `Column(I) z` iff the outside weight lies in
   `[t - P_I, t - N_I - 1]` (P_I/N_I = positive/negative inside weight
   sums), via the extremal column assignments `colLow`/`colHigh` achieving
   the inside minima/maxima. This is the window whose length is `W_I`.
2. **Spec cap** — `gateBadSpecs_le_totalSpecs`: `gateBadSpecs g I ≤ 2^{n-|I|}`
   (via `Fintype.card (Spec I) = 2^{n-|I|}`), and
   `sum_gateBadSpecs_le_of_large`: the Mint26 bound holds unconditionally
   with `C0 = 1` whenever `√n ≤ k` (trivial regime).
3. **Scale invariance vs. fiber growth** — `eval_scaleGate`,
   `gateBadSpecs_scale` (evaluation and bad-spec count invariant under
   positive rescaling), `absWeightIn_scale` (`W_I` scales by λ),
   `FmaxSpec_pos` (largest fiber ≥ 1).
4. **Refutation of the uniform weighted form** — `not_weightedFiberBound`:
   `¬ ∃ C0 ≥ 0, ∀ g k, ∑_I W_I·FmaxSpec ≤ C0·k/√n·2^{n-k}·C(n,k)`,
   witnessed by rescaled n = 1 dictators (`absWeightIn = λ`, `FmaxSpec ≥ 1`,
   RHS independent of λ; take λ > C0). The mint_06 EO route
   (`gateBadSpecs ≤ W_I·FmaxSpec`) is therefore intrinsically
   weight-dependent, matching mint_26's bounded-weight proof which needs
   the `W0` factor.

## STAGE 75C: MINIMAL REMAINING FIELD + DISCHARGED REDUCTION (capped loop)

`MissingLemma_SpectralLO` packages exactly the unproved analytic core in
scale-invariant (spectral) form: (a) the per-column spectral
Littlewood–Offord bound
`gateBadSpecs g I ≤ min(2^{n-|I|}, C1·(1 + W_I/‖w_J‖₂)·2^{n-|I|}/√(m_J+1))`
(outside-ℓ₂-normalized window bound, with the pure cap when the outside
weights vanish), and (b) its average over k-subsets
`≤ C0·k/√n·2^{n-k}·C(n,k)`. Clause (a) plus the window characterization of
75B.1 is the Peres/Kane anti-concentration input; clause (b) is its
averaging over the random restriction. No instance is claimed.

DISCHARGED REDUCTION: `ltfWeightIndep_of_spectralLO :
MissingLemma_SpectralLO → Mint26.MissingLemma_LTFWeightIndepRestriction`
(per-I bound + `Finset.sum_le_sum` + clause (b)), and thence
`thm45AvgCoverage_of_spectralLO` / `thm45PartitionSelection_of_spectralLO`
by mint_26's already-discharged reductions. Every step around the field is
kernel-checked; only the spectral LO bound + its averaging remain cited.

## Build receipt

`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-35 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint35.lean"`
(note: the repo root is `PvNP-Lean/`, so `cd PvNP-Lean/lean`):
BUILD-END owner=mint-35 EXIT=0, 0 warnings, 0 errors; `#print axioms` for
`gateNonConstOnColumn_iff`, `gateBadSpecs_le_totalSpecs`,
`sum_gateBadSpecs_le_of_large`, `not_weightedFiberBound`,
`ltfWeightIndep_of_spectralLO`, `thm45AvgCoverage_of_spectralLO`,
`thm45PartitionSelection_of_spectralLO` all `[propext, Classical.choice,
Quot.sound]`, 0 sorryAx. (A first attempt with `cd lean` from the decode
root failed with `EXIT=1` — wrong repo root; rerun from `PvNP-Lean/lean`
gave EXIT=0.)

## Verdict

PARTIAL (A)-PATH: the Mint26 statement passed the exact-enumeration truth
check unchanged (no corrected hypothesis needed); the EO fiber route is
REFUTED as a weight-independent proof path (kernel-checked scaling
refutation); the exact weight window, spec cap, trivial regime, and
scale-invariance blocks are discharged; the reduce-loop is capped at the
single named spectral field `MissingLemma_SpectralLO`, with all reductions
from it to Mint26's external theorem and to Thm 4.5 (both forms) discharged.

Updated Tier B open-field list:

- `MissingLemma_SpectralLO` — cited, capped (mint_35; implies
  `MissingLemma_LTFWeightIndepRestriction` by discharged reduction)
- `MissingLemma_LTFWeightIndepRestriction` — cited, capped (mint_26;
  now also implied by `MissingLemma_SpectralLO`)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `MissingLemma_AlmanWilliamsPointwise ε` — superseded, unrefuted (open)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_DNFThresholdWidth γ` — cited, capped (mint_34)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

No P=NP/P!=NP claim.
