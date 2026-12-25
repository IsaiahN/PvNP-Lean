# Loop frontierb3b_mint_46: AW15 Thm 1.1 transcription + recursion stages (last named Tier B step)

Scope: Tier B frontier link, last named step — transcribe
`AW15_ThresholdProbPoly γ`. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields (sharp statement + reductions discharged)

`lean/FrontierB3bMint46.lean` (`FrontierB3bMint.Mint46`, imports
only `FrontierB3bMint43`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only):

**AW15 Thm 1.1 transcription (the field, corrected).** The paper
(FOCS 2015, arXiv:1507.05106, §3) proves a *sharp* bound, not
Mint43's `m^{1/2+γ}` form: for every threshold and every
`0 < ε < 1/4`, a shared-randomness distribution over `F₂` polynomials
of degree `O(√(m · ln(1/ε)))` (the paper proves the explicit
`41·√(m·ln(1/ε))`), correct pointwise on the whole cube with
probability `≥ 1−ε`. Mint43's `γ`-field is the loose-but-sufficient
wrapper needed once `ε_m → 0` (`err m = (m+1)^{-3}` gives
`(m+1)²·err m → 0`): for fixed `γ > 0`,
`O(√(m·ln m)) ≤ m^{1/2+γ}` eventually since `ln m = o(m^γ)`.
Formalized and **discharged**: `AW15_ThresholdPolySharp` (one shared
`P : Fin Rr → Nat → PolyF2Gate` for all thresholds — the coupling
AW15 §3.1 requires) and `sharp_to_gamma`.

**Discharged reductions.**
- `sharp_to_gamma` (headline): sharp ⇒ Mint43 field, via
  `log_le_rpow_div` (`ln y ≤ y^γ/γ` for `y ≥ 1`, from `u ≤ exp u`)
  and `degree_eventual` (`C·√(3m·ln(m+1)) ≤ m^{1/2+γ}` eventually).
- `degree_closed_form`: the AW15 recurrence closes by strong
  induction; `closing_ineq` verifies AW15's degree arithmetic at
  `K = 200·C` (absorbing the `ln(4/ε)` shift via the `+30` slack).
- `geom_series_bound` / `symmetric_tail_absorb`: AW15 §3.1 error
  tail (`δ+δ/4+⋯ ≤ (4/3)δ < ε` at `δ = ε/2`).
- `nearGate` eval/degree (≤ 2D), the `NEAR` selector composition.
- Wiring: `wholeCube_of_sharp`, `tilde_of_sharp`,
  `synthesis_of_sharp` (Mint42 assembly / Mint27 Tilde / Mint32 CAPP).

**Named sub-fields (not discharged).** `AW15_InterpEngine` (Lemma 3.1,
window interpolation, `det = 1` unimodularity) and
`AW15_SamplingConcentration` (Lemmas 3.3–3.4, Hoeffding for the sampled
subvector), feeding `AW15_RecursiveConstruction` (the `M_{n,θ,ε}`
recursion with degree sequence `Dfun`). `sharp_of_recursive` reduces
the construction field to the sharp theorem.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-46 -Command "cd C:\Users\Admin\Desktop\decode\PvNP-Lean\lean; lake env lean -R .
  FrontierB3bMint46.lean"` → `BUILD-END owner=mint-46 EXIT=0`,
  1 unused-tactic linter warning (harmless), 0 errors, 0 `sorryAx`.
- Dependency olean built first (was missing):
  `.lake/build/lib/lean/FrontierB3bMint43.olean` (`EXIT=0`), and the
  Mint46 olean (`.lake/build/lib/lean/FrontierB3bMint46.olean`, `EXIT=0`).
- `#print axioms sharp_to_gamma / sharp_of_recursive /
  degree_closed_form / geom_series_bound`: trio
  (`propext`, `Classical.choice`, `Quot.sound`); `mint46_verdict`
  axiom-free.
- No cslib import (oleans take hours to build here) — cslib results
  restored as named hypotheses only.

## Pathmap addendum

- Tier B open-field list (updated): item 1 is now **split**:
  Mint43's `AW15_ThresholdProbPoly γ` → sharp
  `Mint46.AW15_ThresholdPolySharp` → `AW15_RecursiveConstruction`
  → `AW15_InterpEngine` (Lemma 3.1) + `AW15_SamplingConcentration`
  (Hoeffding). The `m^{1/2+γ}`-vs-`O(√(m log 1/ε))` conversion is
  discharged (`sharp_to_gamma`); covering route remains refuted (Mint42).
- Next minimal step: discharge `AW15_InterpEngine` (det-1 unimodularity,
  Lemma 3.2, Vandermonde) or `AW15_SamplingConcentration` (Hoeffding,
  Lemmas 3.3–3.4), or import a cslib AW15 formalization if one lands.
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ `AW15_InterpEngine`, `AW15_SamplingConcentration`). Covering route
   refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
