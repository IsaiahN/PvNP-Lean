# Loop frontierb3b_mint_49: AW15 Lemmas 3.3-3.4 Hoeffding concentration (Tier B)

Scope: Tier B frontier link — formalize the Hoeffding concentration
steps AW15 (Alman-Williams 2015, FOCS 2015, arXiv:1507.05106, §3,
Lemmas 3.3-3.4) need, to the extent one loop allows. No P=NP/P!=NP
claim.

## Verdict: PARTIAL with named sub-fields (Chernoff/Hoeffding forms + \
\n calibration + per-bit plug discharged; MGF machinery named)

`lean/FrontierB3bMint49.lean` (`FrontierB3bMint.Mint49`, imports
only `FrontierB3bMint46`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`).

**What was formalized.** The shared sample space `σ : Fin s → Fin n`
with `s = n/10` (i.i.d. uniform positions), the one-sided Hoeffding
tail `exp(−2·s·d²)`, the multiplicative Chernoff form (Lemma 3.3),
and the calibration with `a = √10·√(ln(1/ε))`, `d = a/√n`, which
gives exponent `2·ln(1/ε)`, i.e. `exp(−2sd²) = ε² ≤ ε/4` for
`0 < ε < 1/4` (Mint46's `AW15_SamplingConcentration` bound). All
substantial external sub-theorems are named fields:
`AW15_MGFBound` (MGF/Chernoff machinery — the one-sided MGF bound
`E[exp(λ(S−μ))] ≤ exp(sλ²/8)` for independent `[0,1]` variables),
`AW15_HoeffdingBound` (one-sided Hoeffding tail `exp(−2sd²)`),
`AW15_ChernoffForm33` (multiplicative Chernoff `exp(−sμδ²/2)`).
`AW15_SamplingConcentration` (Mint46's field) is restated as the
definitionally-equal field this file reduces to.

**Mathematical honesty (hypotheses carried explicitly).**
- `[0,1]`-boundedness and mutual independence are load-bearing for
  the `exp(−2sd²)` form. Refuted-with-counterexample, discharged
  (`no_indep_counterexample`, `no_bound_counterexample`):
  (i) two perfectly correlated `{0,1}` variables deviate below
  `μ − 1/2` with probability `1/2 > exp(−1) ≈ 0.368`; (ii) a single
  variable uniform on `{0,2}` deviates below `μ − 1` with
  probability `1/2 > exp(−2) ≈ 0.135`. Corrected hypotheses are
  named in `AW15_HoeffdingBound`.
- Multiplicative Chernoff carries deviation-range `0 < δ < 1`
  (`AW15_ChernoffForm33`); for `δ ≥ 1` the threshold `(1−δ)μ ≤ 0`
  is vacuous for `[0,1]` variables, so the certified form excludes
  it rather than asserting a false bound.
- Divisibility rounding: the exact calibration needs
  `(n/10 : ℝ) = n/10`, i.e. `10 ∣ n` (`chernoff_calibration`
  carries it; general `n` gets `ε^{20s/n}` with `s = ⌊n/10⌋`,
  which is why Mint46's field stays named rather than claimed
  unconditionally).

**Discharged reductions.**
- `hoeffding_implies_sampling` (headline): `AW15_HoeffdingBound`
  + `10 ∣ n` ⇒ Mint46's `AW15_SamplingConcentration` at that `n`.
- `chernoff_calibration`: the exponent arithmetic
  `2sd² = 2·ln(1/ε)`; `sq_le_quarter` (`ε² ≤ ε/4`).
- `mgf_implies_hoeffding`: MGF ⇒ Hoeffding at `λ = 4d` (the
  Chernoff/Markov exponent algebra).
- `union_bound_finset`: the `(m+1)²`-event union bound over the
  sharp construction's bad events (`Finset.card_biUnion_le` +
  sum bound); `per_bit_error_plug` / `per_bit_error_tends_zero`:
  at `ε_m = (m+1)^{-3}` the plugged per-bit error is `1/(m+1)`,
  hence `→ 0` — the plugging of per-threshold concentration into
  the sharp construction's per-bit error.
- `no_indep_counterexample` / `no_bound_counterexample` (above).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-49 -Command "cd
  C:\Users\Admin\Desktop\decode\PvNP-Lean\lean; lake env lean -R .
  FrontierB3bMint49.lean"` → `BUILD-END owner=mint-49 EXIT=0`,
  0 errors, 0 `sorryAx`.
- No cslib-frontier import (oleans take hours) — cslib/substantial
  external sub-theorems restored as named hypotheses only.
  Dependency olean `FrontierB3bMint46.olean` already present; no
  rebuild needed.
- `#print axioms` (all): trio (`propext`, `Classical.choice`,
  `Quot.sound`); `mint49_verdict` axiom-free.
- Sister files untouched (explicit-file commits only).

## Pathmap addendum

- Tier B open-field list (updated): Mint46's
  `AW15_SamplingConcentration` is now **reduced** (not just named):
  `Mint49.hoeffding_implies_sampling` discharges it modulo the
  named `AW15_HoeffdingBound` (⇐ named `AW15_MGFBound`) and the
  rounding hypothesis `10 ∣ n`; the Chernoff form, calibration,
  and per-bit plug are fully discharged. Remaining named frontier:
  `AW15_MGFBound` (MGF/Chernoff machinery) and `AW15_InterpEngine`
  (Lemma 3.1, det-1 unimodularity) feeding
  `Mint46.AW15_RecursiveConstruction`.
- Next minimal step: discharge `AW15_InterpEngine` (Lemma 3.2
  Vandermonde) or `AW15_MGFBound` (Hoeffding's lemma + independence
  factorization), or import a cslib AW15 formalization if one lands.
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ `AW15_InterpEngine` named; `AW15_SamplingConcentration`
   reduced to named `Mint49.AW15_HoeffdingBound`/`AW15_MGFBound`).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
