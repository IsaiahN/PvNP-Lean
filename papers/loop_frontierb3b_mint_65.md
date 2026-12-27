# Loop frontierb3b_mint_65: `AnalyticWindow63` sampled-window calculation (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — the AW15 §3 sampled-window
analytic calculation Mint63's `AnalyticWindow63` names (the per-bit error
tail under the sampled window that Mint46 §3.1's geometric series feeds).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `WindowPointwiseLink65`

`lean/FrontierB3bMint65.lean` (`FrontierB3bMint.Mint65`; imports
`FrontierB3bMint63`, `FrontierB3bMint57`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`, no errors/warnings).

**What was discharged (the AW15 §3 analytic tail calculation).**

- (upper tail) Mint57's `sampling57_all_n` is one-sided (lower tail only);
  `sampling_upper65` discharges the missing upper tail (fraction of `σ`
  with sampled mean `≥ μ + d` is `≤ ε/4`) by transporting the lower tail
  through the complement identities `sampleWeight_compl` / `weight_compl` /
  `mean_compl` (`W' = s − W`, `μ' = 1 − μ`) applied to the input `!x`.
- (window event) `window_bad65`: the two-sided sampled window `windowGood`
  (sampled mean within the deviation `d` of the true mean) has bad fraction
  `≤ ε/2`, as the union of the lower and upper tails; `window_good_frac65`
  states it as good fraction `≥ 1 − ε/2`; `window_bad_quarter65` gives the
  `≤ ε/4` budget form (run at `ε/2`) that `Mint63.product_good_fraction63`
  expects for the sampling-bad set.
- (per-bit geometric tail composition) On any Fintype coin space,
  `layer_bad_gen65` composes per-layer bad fractions `≤ (1/4)^i·δ` over
  the first `k` layers to the geometric sum `∑_{i<k} (1/4)^i·δ` (induction
  with the generalized union bound `union_bound_gen65`); `layer_tail_gen65`
  absorbs it to `(4/3)·δ` via Mint46's `geom_series_bound`, and
  `layer_tail_lt65` gives `< ε` at `2δ ≤ ε` (Mint46's
  `symmetric_tail_absorb`). `window_layers65` then composes the window
  event with the layers: joint good fraction `≥ 1 − ε` when the window
  bad fraction is `≤ ε/4` and `(4/3)·δ ≤ 3ε/4` — the per-bit error
  composition feeding Mint46 §3.1.
- (wiring) `window_gives_good65`: the named pointwise link implies the
  per-bit `≥ 1 − ε` good fraction on the sampled coin space (the
  pointwise-correct coins contain the window-good coins, whose fraction is
  `≥ 1 − ε/2`).

**The named sub-field (NOT discharged).** `WindowPointwiseLink65`: the
window-filter restriction of the tail — on the window-good coins, the
composed gate (sampled subvector + NEAR selector + interpolator) computes
`thrBit j x` pointwise. Everything before and after it (sampling tail both
sides, window event, per-bit geometric tail composition, selector
correctness from Mint63, interpolation application from Mint59/Mint48) is
discharged; the transfer from "sampled weight inside the window" to
"threshold bit recovered" is the single remaining analytic step.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-65 -Command "cd lean; lake env lean -R .
  FrontierB3bMint65.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-65 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint63.olean` was missing; built via
  wrapper with `-o .lake/build/lib/lean/FrontierB3bMint63.olean`
  (`BUILD-END owner=mint-65 EXIT=0`, all trio axioms). All other deps
  (Mint63/59/57/52/…) present. Only in-repo Mint oleans + Mathlib; no
  cslib-frontier import.
- `#print axioms` (10 theorems): trio (`propext`, `Classical.choice`,
  `Quot.sound`); no `sorryAx`. `window_layers65` required care with the
  conjunct-filter decidability instance during application
  elaboration (cross-site instance mismatch would force value evaluation);
  the final route uses the direct union bound + split per set so every
  filter instance comes from one elaboration.
- No `.olean` committed (build artifacts under `.lake/`).

## Pathmap addendum

- Tier B open-field list (updated): mint_65 discharges the AW15 §3
  analytic tail calculation against Mint63's `AnalyticWindow63` — the
  two-sided sampling tail (`sampling_upper65`), the sampled-window event
  (`window_bad65` / `window_bad_quarter65`: window-complement fraction
  `≤ ε/4`), the per-bit geometric tail composition (`layer_bad_gen65` →
  `layer_tail_gen65` / `layer_tail_lt65`), and the joint window+layers
  composition (`window_layers65`). The remaining open step is the
  window-filter restriction: `Mint65.WindowPointwiseLink65` (on the
  window-good coins the composed gate computes `thrBit j x` pointwise).
  `AW15_InterpEngine` **closed** (mint_48), `AW15_SamplingConcentration`
  **closed for all `n`** (mint_57), threading induction **discharged**
  (mint_57), one-step reductions **discharged** (mint_59), product
  encoding + selector panel + link reduction **discharged** (mint_63),
  sampled-window analytic tail **discharged** (mint_65).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint65.WindowPointwiseLink65` (the
   window-filter restriction of the AW15 §3 tail — the sampled weight in
   the window implies `thrBit` recovery) plus Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families; interp engine closed in mint_48, sampling concentration closed
   for all `n` in mint_57, threading induction discharged in mint_57,
   one-step reductions discharged in mint_59, product encoding + selector
   panel discharged in mint_63, sampled-window analytic tail discharged
   in mint_65). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
