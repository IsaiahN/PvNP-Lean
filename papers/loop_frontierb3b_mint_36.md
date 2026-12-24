# Loop frontierb3b_mint_36: Fourier/L2 symmetric-threshold route (distinct construction) — PARTIAL (discharged Fourier blocks + one exact named remaining sub-field)

## Verdict: PARTIAL

`lean/FrontierB3bMint36.lean` (namespace `FrontierB3bMint.Mint36`, imports
`FrontierB3bMint34` only; no existing `FrontierB3bMint*.lean` file edited).

Attempt (C) per the 2026-12-23 decision: a DISTINCT construction of
`RemainingField_DNFThresholdWidth γ` (Mint34) via the Fourier/L2 method —
bound the DNF width needed for a symmetric threshold via its Fourier
spectrum (L2 mass concentration: symmetric threshold functions have Fourier
mass concentrated on low degrees; a width-`d` DNF term is a degree-`d`
monomial). This run does NOT re-derive Mint34's discharged blocks (imported
via `FrontierB3bMint34` and reused in F0), but discharges the Fourier
machinery around a NEW minimal sub-lemma. Time-boxed to one loop with capped
reduce-loop: the spectrum concentration + truncation-to-DNF conversion
exceeds the box at exactly one point, isolated below as
`RemainingField_FourierThresholdSpectrum γ` — **not** papered over, no
`True`-trivial.

### Discharged building blocks (kernel-checked)

- **F0 reuse (Mint34, imported not re-derived)**: `dnfRS_or_error`
  (RS approximation of the DNF OR, pointwise error `≤ (1/2)^k`),
  `deg_dnfRSGate` (degree `≤ k·w` for width-`w` DNF terms), and the wiring
  `dnfField_implies_summ` / `tilde_of_dnfField` / `synthesis_from_dnfField` /
  `transfer_from_dnfField` via F5/F6.
- **F1 Fourier characters**: `sgnBool` (sign encoding), `fourierChar`
  (`χ_S(x) = ∏_{i∈S} sgn(x_i)`), `fourierCoeff` (average of `f·χ_S`),
  `truncPoly` (degree-`d` truncation), `fourierTail`
  (`∑_{|S|>d} f̂(S)^2`), with `fourierTail_nonneg` and
  `fourierTail_mono` (tail monotone decreasing in `d`).
- **F2 orthogonality**: `fourierChar_eq_prod_univ`,
  `sum_prod_eq_prod_sum_local` (cube sum of a product = product of local
  sums, via `Finset.sum_prod_piFinset`), `sum_fourierChar_mul`
  (`∑_x χ_S χ_T = 2^m` if `S = T` else `0`), `sum_fourierChar_dual`
  (`∑_S χ_S(y) χ_S(x) = 2^m` if `y = x` else `0`).
- **F3 reconstruction / Parseval / L2 tail (exact identities)**:
  `fourier_reconstruction` (`f = ∑_S f̂(S) χ_S`), `parseval`
  (`∑_S f̂(S)^2 = 2^{-m} ∑_x f(x)^2`), `fourierCoeff_truncPoly`
  (coefficients of the truncation: kept at `|S| ≤ d`, zero above),
  `trunc_L2_error` (L2 error of the degree-`d` truncation is *exactly*
  `fourierTail f d`), `fourierTail_le_one_of_le_one` (tail `≤ 1` for
  `0/1`-valued `f`, Parseval sanity check).
- **F5/F6 wiring**: `fourierField_implies_dnfField`
  (`RemainingField_FourierThresholdSpectrum γ` ⇒ Mint34
  `RemainingField_DNFThresholdWidth γ`, by `w := d` — the Fourier degree is
  the DNF width — and Mint34's degree accounting `k·w ≤ m^{1/2+γ}`);
  `fourierField_gives_L2_approximator` (the field gives a degree-`d` real
  polynomial approximating each sum bit with L2 error `≤ err m`, by the
  discharged `trunc_L2_error`); `tilde_of_fourierField` (⇒ Mint27
  `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`, via Mint34/Mint33);
  `synthesis_from_fourierField` (through Mint32's corrected CAPP);
  `transfer_from_fourierField` (corrected frontier transfer directly).

### The minimal remaining cited sub-lemma (NAMED, uninhabited, CAPPED)

`RemainingField_FourierThresholdSpectrum γ`: per sum bit, low-degree Fourier
mass concentration (`fourierTail (sumBitFn m kbit) d ≤ err m`) together
with the width-`d` DNF the concentrated spectrum is supposed to supply,
degree budget `k·d ≤ m^{1/2+γ}`, RS error `(1/2)^k ≤ err m`,
`(m+1)·err m → 0`. The discharged Parseval/tail identities above show the
L2 content is real and exactly quantified; the missing content is exactly
this concentration + truncation-to-DNF conversion (the analytic core of
the Fourier route: symmetric thresholds have spectrum concentrated well
within `m^{1/2+γ}`, and that concentration is what produces the width
bound). It is strictly the Fourier-route statement: every reduction around
it (Parseval, tail = L2 error, degree `k·d`, RS error, union bound,
synthesis) is discharged.

### What is NOT claimed

- No instance of `RemainingField_FourierThresholdSpectrum γ` (cited external
  Fourier concentration for symmetric thresholds; uninhabited here).
  Consequently `RemainingField_DNFThresholdWidth γ` (Mint34) and
  `RemainingField_SymmThresholdBits γ` (Mint33) remain uninhabited.
- `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (unbounded output weights)
  remains named/superseded as in mint_32/33/34; the LTF engine remains
  separately capped.
- No P=NP/P!=NP claim.

## Build receipt

- Dependency oleans: Mint34's olean was missing; built via wrapper
  `... -Mode Run -Owner mint-36 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint34.olean FrontierB3bMint34.lean"`
  → BUILD-END EXIT=0 (Mint25–Mint33, Mint35 oleans prebuilt).
- Wrapper (owner `mint-36`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-36 -Command "cd lean; lake env lean -R . FrontierB3bMint36.lean"`
  → BUILD-END EXIT=0, 0 errors, only deprecation/linter warnings on
  `if_pos`/`if_neg` aliases and unused simp args.
- 0 `sorryAx`; trio axioms `[propext, Classical.choice, Quot.sound]` for all
  fifteen `#print axioms` entries (`sgnBool_sq`, `fourierChar_eq_prod_univ`,
  `sum_prod_eq_prod_sum_local`, `sum_fourierChar_mul`,
  `sum_fourierChar_dual`, `fourier_reconstruction`, `parseval`,
  `fourierCoeff_truncPoly`, `trunc_L2_error`,
  `fourierTail_le_one_of_le_one`, `fourierField_implies_dnfField`,
  `fourierField_gives_L2_approximator`, `tilde_of_fourierField`,
  `synthesis_from_fourierField`, `transfer_from_fourierField`).

## Tier B open-field list (updated)

1. `RemainingField_FourierThresholdSpectrum γ` (Mint36) — named, CAPPED; the
   Fourier-route symmetric-threshold spectrum bound (low-degree L2 mass
   concentration + truncation-to-DNF conversion), sole remaining external
   input of the Fourier-route engine. Prices:
   `RemainingField_DNFThresholdWidth γ` (Mint34) by
   `fourierField_implies_dnfField`; closes the corrected CAPP by
   `synthesis_from_fourierField`.
2. `RemainingField_DNFThresholdWidth γ` (Mint34) — named, CAPPED; the
   DNF-route symmetric-threshold width bound. Now additionally priced by
   field (1) via the Fourier route.
3. `RemainingField_SymmThresholdBits γ` (Mint33) — named, CAPPED; sole
   remaining external input of the hash-route engine (AW 2015 symmetric
   thresholds). Now additionally priced by field (2) via the DNF route and
   by field (1) via the Fourier route.
4. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited capped engine;
   *derived* from field (3) (`Mint33.tilde_of_remainingField`), from field
   (2) (`Mint34.tilde_of_dnfField`) and from field (1)
   (`tilde_of_fourierField`), so the capped assumption narrows to fields
   (1)/(2)/(3) alone.
5. `MissingLemma_LTFWeightIndepRestriction` — cited, capped (unchanged).
6. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (`RemainingField_unboundedOut`) — named,
   superseded for any 1hotSUM discharge (unchanged).
7. `Tc0OpenHyp` — Tier C blocker, named NOT inhabited (carried from mint_29/32/33/34).
8. `dial_46` pipeline — DONE `6cdc6b92` (unchanged).

Net: the Õ(√m) engine now has three independent capped routes (hash route,
Mint33; DNF+RS route, Mint34; Fourier/L2 route, Mint36) converging on the
same symmetric-threshold core; the Fourier route additionally discharges the
exact Fourier machinery (orthogonality, Parseval, tail = L2 error) around
its concentration budget. No P=NP/P!=NP claim.
