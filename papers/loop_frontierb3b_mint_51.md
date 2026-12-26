# Loop frontierb3b_mint_51: AW15 Lemmas 3.3-3.4 Chernoff/MGF machinery (Tier B)

Scope: Tier B frontier link — go one level deeper than mint_49
into the Chernoff/MGF concentration machinery AW15 (Alman-Williams
2015, FOCS 2015, arXiv:1507.05106, §3, Lemmas 3.3-3.4) needs, to
the extent one loop allows. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields (the MGF iteration, the \
\n Markov/Chernoff step, the Hoeffding↔Chernoff crossover, and the \
\n sampling closure are discharged; Hoeffding's lemma per \
\n coordinate, the Bernstein refinement, and the decoupling \
\n inequality are named)

`lean/FrontierB3bMint51.lean` (`FrontierB3bMint.Mint51`, imports
only `FrontierB3bMint49`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`).

**What was formalized.** On the explicit finite AW15 sample space
`σ : Fin s → Fin n` (i.i.d. uniform positions, `s = n/10`):
the corrected MGF bound `AW15_MGFBound51`
`(∑_σ exp(λ(Wσ − sμ)))/n^s ≤ exp(sλ²/8)` for *every* real `λ`
(both tails), the Hoeffding tail (`AW15_HoeffdingBound51`,
Mint49's `AW15_HoeffdingBound`, exponent `2sd²`) and the
multiplicative Chernoff form (`AW15_ChernoffForm33`, Mint49's,
deviation range `0 < δ < 1`, exponent `sμδ²/2`), with Mint49's
rounding/calibration (`10 ∣ n`, `chernoff_calibration`) carried
through to Mint46's `AW15_SamplingConcentration`.

**Discharged reductions.**
- `mgf_sum_eq_prod` (MGF iteration / independence factorization,
  exact finite form): the MGF sum over the product space
  factorizes over the `s` coordinates
  (`Finset.prod_univ_sum` + `Fintype.piFinset_univ`).
- `mgf_bound_of_bernoulli`: `AW15_BernoulliMGF` (Hoeffding's lemma
  per coordinate) + factorization + exact Bernoulli-factor count
  (`bernoulli_factor_sum`) ⇒ `AW15_MGFBound51`, by raising the
  per-coordinate bound to the `s`-th power.
- `markov_chernoff` (headline 1): `AW15_MGFBound51` ⇒ Hoeffding
  tail `exp(−2sd²)` — a genuine counting Markov/Chernoff step
  (on the bad set `sμ − Wσ ≥ sd`, so
  `1 ≤ exp(λ(sμ−Wσ))/exp(λsd)`; optimize at `λ = 4d`), not just
  Mint49's `exp`-algebra.
- `chernoff33_of_hoeffding` / `hoeffding_of_chernoff33`: the two
  named forms imply each other in the complementary mean regimes
  `μ ≥ 1/4` (at `d = δμ`) / `μ ≤ 1/4` (at `δ = d/μ`); the
  crossover `μ = 1/4` is exact.
- `sampling_of_mgf51` (headline 2): `AW15_BernoulliMGF` +
  `10 ∣ n` ⇒ Mint46's `AW15_SamplingConcentration` at that `n`,
  via `mgf_bound_of_bernoulli` ⇒ `markov_chernoff` ⇒ Mint49's
  `hoeffding_implies_sampling` (calibration `exp(−2sd²) = ε² ≤ ε/4`).

**Named sub-fields (substantial external sub-theorems).**
- `AW15_BernoulliMGF` — Hoeffding's lemma for one Bernoulli/`[0,1]`
  variable, `(1−μ)e^{−λμ} + μe^{λ(1−μ)} ≤ exp(λ²/8)`, all real
  `λ`, `μ ∈ [0,1]`. This is now the *sole* named input to the
  whole sampling-concentration chain.
- `AW15_BernsteinMGF` — the sharper Bernoulli MGF
  `≤ exp(μ(e^λ − 1 − λ))`, `λ ≥ 0`; needed to close
  `AW15_ChernoffForm33` for `μ < 1/4` (see below).
- `AW15_DecouplingInequality` — decoupled MGF bound for the
  symmetrized sum `S − S′`, `≤ exp(sλ²/2)` (per-coordinate
  increments in `[−1,1]`); not needed for sampling concentration,
  named for AW15's martingale/decoupling extensions.
- `AW15_MGFBound51`, `AW15_HoeffdingBound51`, `AW15_ChernoffForm33`
  (the concentration forms themselves, now reduced to the above).

**Mathematical honesty (hypotheses carried explicitly; refutations).**
- Correction: Mint49's `AW15_MGFBound` as literally stated is
  degenerate — its deviation term is `sμ − sμ = 0`, so its left
  side is identically `1` (`mint49_mgf_degenerate`). True but
  content-free; `AW15_MGFBound51` is the corrected deviation form.
- `no_pointwise_hoeffding`: Hoeffding's lemma has NO pointwise
  form — `exp(λ(y−μ)) ≤ exp(λ²/8)` for all `y, μ ∈ [0,1]` is
  false (`y=1, μ=0, λ=1` gives `e ≤ e^{1/8}`). Corrected form:
  average over a variable of mean `μ` (`AW15_BernoulliMGF`).
- `chernoff_opt_lower` / `no_chernoff_opt_small_mu`: the Chernoff
  optimization `λ²/8 − λδμ ≤ −μδ²/2` has NO real solution for
  `μ < 1/4` (completing the square:
  `(λ−4δμ)² + 4μδ²(1−4μ) > 0`). Hence `AW15_ChernoffForm33` for
  small `μ` does not follow from Hoeffding's MGF bound and needs
  `AW15_BernsteinMGF`; the corrected hypothesis for the Hoeffding
  route is `μ ≥ 1/4`.
- `[0,1]`-boundedness and mutual independence remain load-bearing
  (Mint49's `no_indep_counterexample` / `no_bound_counterexample`,
  re-cited); the deviation-range hypothesis `0 < δ < 1` and the
  rounding hypothesis `10 ∣ n` are carried as in mint_49.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-51 -Command "cd
  C:\Users\Admin\Desktop\decode\PvNP-Lean\lean; lake env lean -R .
  FrontierB3bMint51.lean"` → `BUILD-END owner=mint-51 EXIT=0`,
  0 errors, 0 `sorryAx`, no warnings.
- No cslib-frontier import (oleans take hours) — cslib/substantial
  external sub-theorems restored as named hypotheses only.
  Dependency olean `FrontierB3bMint49.olean` was missing and was
  built first via the wrapper (`-o FrontierB3bMint49.olean`),
  then copied into `.lake/build/lib/lean` (the olean search path).
- `#print axioms` (all): trio (`propext`, `Classical.choice`,
  `Quot.sound`); `mint51_verdict` axiom-free.
- Sister files untouched (explicit-file commits only).

## Pathmap addendum

- Tier B open-field list (updated): Mint46's
  `AW15_SamplingConcentration` is now **reduced to a single named
  field** `Mint51.AW15_BernoulliMGF` (Hoeffding's lemma for one
  Bernoulli variable) plus the rounding hypothesis `10 ∣ n`
  (`sampling_of_mgf51`); the MGF iteration, Markov/Chernoff step,
  and calibration are fully discharged. `AW15_ChernoffForm33` is
  reduced to named `AW15_BernsteinMGF` in the small-mean regime
  `μ < 1/4` and to `AW15_BernoulliMGF` for `μ ≥ 1/4`. Remaining
  named frontier: `AW15_BernoulliMGF`, `AW15_BernsteinMGF`,
  `AW15_DecouplingInequality`, and `AW15_InterpEngine`
  (Lemma 3.1, det-1 unimodularity) feeding
  `Mint46.AW15_RecursiveConstruction`.
- Next minimal step: discharge `AW15_BernoulliMGF` (Hoeffding's
  lemma for Bernoulli variables — the `ψ(μ)` second-derivative
  bound, or a cslib import if one lands) or `AW15_InterpEngine`
  (Lemma 3.2 Vandermonde), or import a cslib AW15 formalization
  if one lands.
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ `AW15_InterpEngine` named; `AW15_SamplingConcentration`
   reduced to named `Mint51.AW15_BernoulliMGF`).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
