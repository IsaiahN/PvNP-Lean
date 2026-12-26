# Loop frontierb3b_mint_52: Hoeffding's lemma for Bernoulli variables (Tier B)

Scope: Tier B frontier link — discharge Mint51's sole named input
`AW15_BernoulliMGF` (Hoeffding's lemma for one `[0,1]`/Bernoulli
variable, the single-variable MGF step of AW15 §3 driving the
sampling chain `AW15_BernoulliMGF` ⇒ `mgf_bound_of_bernoulli`).
No P=NP/P!=NP claim.

## Verdict: CLOSED (the Bernoulli MGF, the Bernstein refinement, and the decoupling inequality are all discharged; no named sub-field remains in the sampling chain)

`lean/FrontierB3bMint52.lean` (`FrontierB3bMint.Mint52`, imports
only `FrontierB3bMint51` plus Mathlib's probability library;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`).

**What was formalized.** On the explicit Bernoulli law on `Bool`
(`μ` at `true`, `1−μ` at `false`, mean `μ ∈ [0,1]`, variable
`X = 1_{true} ∈ [0,1]`):

- `AW15_BernoulliMGF52` — the exact Mint51 form
  `(1−μ)e^{−λμ} + μe^{λ(1−μ)} ≤ exp(λ²/8)` for *every* real `λ`
  (the centred MGF bound; the pointwise form remains refuted).
- `AW15_BernsteinMGF52` — the sharper
  `≤ exp(μ(e^λ − 1 − λ))` for `λ ≥ 0` (Mint51's `AW15_BernsteinMGF`).
- `AW15_DecouplingInequality52` — the decoupled bound for the
  symmetrized sum, `(∑∑ exp(λ(W−W′)))/n^{2s} ≤ exp(sλ²/2)`
  (Mint51's `AW15_DecouplingInequality`).
- Headline bridge `sampling_of_bernoulli52`: `10 ∣ n` ⇒ Mint46's
  `AW15_SamplingConcentration` (via Mint51's `sampling_of_mgf51`).

**Proof method (discharged reductions).**
- Bernoulli: Mathlib's booked Hoeffding lemma
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` for `bernX ∈ [0,1]`
  under the Bernoulli law. The sub-Gaussian parameter is
  `((‖1−0‖₊/2)² : ℝ) = 1/4`, so `exp(cλ²/2) = exp(λ²/8)` exactly.
  New work discharged around it: the explicit Bernoulli PMF
  (`PMF.ofFintype`), its mean (`bernIntegral`, two-point finite
  sum), and the finite two-point MGF computation (`bernMGF`).
  No second-derivative computation is re-proved here — the
  `ψ″ ≤ 1/4` (tilted-variance) calculus is inside Mathlib's lemma.
- Bernstein: free from `1+x ≤ e^x` (`Real.add_one_le_exp`). The
  left side is `exp(−λμ)·(1−μ+μe^λ)` and
  `1−μ+μe^λ = 1+μ(e^λ−1) ≤ exp(μ(e^λ−1))`; multiplying by the
  positive factor `exp(−λμ)` gives `exp(μ(e^λ−1−λ))`.
- Decoupling: free from Bernoulli twice. The finite double-sum
  factorizes (`decoupling_factor`), the uncentred sums factor out
  `exp(±sλμ)`, the centred sums are bounded by Bernoulli at
  `±λ`, the means cancel, and `exp(sλ²/4) ≤ exp(sλ²/2)`.

**Mathematical honesty.** The averaging hypothesis (mean `μ`)
remains load-bearing — the pointwise form is Mint51's
`no_pointwise_hoeffding`, re-cited, not re-claimed. The
boundedness hypothesis `[0,1]` (range length `1`, hence `1/4` and
`1/8`) and the two-point law are explicit throughout; no
independence is needed at this per-coordinate step (independence
is Mint51's discharged `mgf_sum_eq_prod`).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-52 -Command "cd
  C:\Users\Admin\Desktop\decode\PvNP-Lean\lean; lake env lean -R .
  -o FrontierB3bMint52.olean FrontierB3bMint52.lean"` → `BUILD-END
  owner=mint-52 EXIT=0`, 0 errors, 0 `sorryAx`, no warnings
  (ran after removing the unused `↓reduceIte` simp arg and
  renaming the unused Bernstein binders `_hμ0/_hμ1`; the
  `lake env lean -R . FrontierB3bMint52.lean` form without `-o`
  also gave `EXIT=0`).
- No cslib-frontier import — cslib/substantial external
  sub-theorems are restored as Mathlib's booked Hoeffding lemma
  instead (Mathlib is already a lake dependency). Dependency
  olean `FrontierB3bMint51.olean` was already present; only the
  new `FrontierB3bMint52.olean` was built and copied into
  `.lake/build/lib/lean` (the olean search path).
- `#print axioms` (all): trio (`propext`, `Classical.choice`,
  `Quot.sound`); `mint52_verdict` axiom-free.
- Sister files untouched (explicit-file commits only).

## Pathmap addendum

- Tier B open-field list (updated): Mint51's sole named input
  `Mint51.AW15_BernoulliMGF` is now **discharged**
  (`Mint52.AW15_BernoulliMGF52` via `bernoulli_mgf`); the two
  secondary fields are also discharged
  (`AW15_BernsteinMGF52`, `AW15_DecouplingInequality52`). Hence
  Mint46's `AW15_SamplingConcentration` now follows from
  `10 ∣ n` alone (no analytic hypothesis —
  `sampling_of_bernoulli52`), and `AW15_ChernoffForm33` is closed
  in both regimes (`μ ≥ 1/4` via Bernoulli, `μ < 1/4` via
  Bernstein). **No named field remains in the sampling chain.**
- Next minimal step: `AW15_InterpEngine` (Lemma 3.1, det-1
  unimodularity / Lemma 3.2 Vandermonde) feeding
  `Mint46.AW15_RecursiveConstruction` — now the only remaining
  Tier B analytic frontier in the AW15 chain.
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ `AW15_InterpEngine` named; `AW15_SamplingConcentration`
   **closed** in mint_52, no named field).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
