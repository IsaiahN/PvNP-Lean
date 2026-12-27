# Loop frontierb3b_mint_72: `SharpProbabilisticConstruction71` one-step attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint71's named field
`SharpProbabilisticConstruction71` (= Mint57's
`AW15_AssemblyThreading_core`, the AW15 §3 one-step recursive
composed family: sample + NEAR + interpolated per-bit gates,
threaded pointwise over the whole cube; Mint46
`AW15_ThresholdPolySharp` probabilistic form: degree
`O(√(m ln 1/ε))`, pointwise error `≤ ε`, whole cube).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `OneStep72`

`lean/FrontierB3bMint72.lean` (`FrontierB3bMint.Mint72`; imports
`FrontierB3bMint71`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- (a) The one-step clause, isolated. `OneStep72 Dfun` restates
  Mint57's step clause verbatim (the implication from a correct
  family at `n/10`, error `ε/4`, degree `≤ Dfun (n/10) (ε/4)`,
  to a correct family at `n`, error `ε`, degree `≤ Dfun n ε`),
  and `construction72_iff_parts` proves by definitional equality
  that the core is exactly the conjunction of the degree
  recurrence, the base bound, the base families, and `OneStep72`
  — the step is the only remaining content of the core.
  `onestep_apply72` is the per-step application lemma (the step
  applied at any concrete `(n, ε)`, `n ≥ 10`),
  `onestep_apply72_of_construction` specializes it to the field's
  own degree sequence, and `onestep_apply72_twice` threads two
  applications (family at `(n/10)/10 = n/100`, error
  `(ε/4)/4 = ε/16`, up to a family at `n` with error `ε`, degree
  tracked by `Dfun` at each level) — the two-level composition
  of the strong induction, discharged standalone. The step's
  correctness itself (sampling tail + NEAR window + exact
  interpolation threaded pointwise over the whole cube) remains
  the named sub-field: the single analytic sub-step no
  re-statement discharges.
- (b) Degree / error budget threading, discharged.
  `degree_budget72` (closed form `200·C·√(n·(L+30))`, Mint57
  with Mint46's discharged closing inequality) and
  `degree_budget72_of_construction` (the field's degree sequence
  satisfies it for every `n, ε`); `sharp72_of_recursive`
  (sharp `O(√(m ln(1/ε)))`, constant `1200·C`, Mint46
  `sqrt_add_thirty_le` absorbing the `+30`); `geom_tail72`
  (`δ+δ/4+⋯ ≤ (4/3)δ`, Mint46), `tail_absorb72` (`< ε` at
  `2δ ≤ ε`, Mint46), and the explicit two-layer composition
  `two_layer_error72` (`δ + δ/4 = (5/4)δ` over the first two
  layers, sum evaluated); `union_bound72` / `per_bit72`
  (Mint49's `(m+1)²` additivity).
- (c) The `10 ∣ n` removal, integrated. `ceilDiv10_ge72`
  (`⌈n/10⌉ ≥ n/10`, Mint57), `ceilDiv10_eq72` (`⌈n/10⌉ = n/10`
  for `10 ∣ n` — the rounded sample size agrees with the core's
  `n / 10`), `ceilDiv10_lt72` (`⌈n/10⌉ < n` for `n ≥ 10`, the
  termination side of the threading induction), with
  `sampling72_all_n` (Mint57, all `n ≥ 10`) and
  `sampling72_dvd` (Mint52's `n/10` recovery) stated side by
  side; `near_eval72` / `near_comp_degree72` (degree
  `≤ 2D + r`, Mint57) and `interp_engine72` (Mint48 via
  Mint57, unconditional) complete the one-step ingredients.
- (d) The chain into Mint42's whole-cube assembly, discharged
  modulo the named field by application (Mint54's chain via
  Mint71): `recursive72_of_construction`,
  `families72_of_construction` (families for every `n`, Mint57),
  `sharp72_of_construction`, `corrected72_of_construction`
  (Mint70's `CorrectedBudget70`), `gamma72_of_construction`,
  `assembly72_of_construction` (Mint42
  `RemainingField_WholeCubeAssembly`), `tilde72_of_construction`
  (Mint27), `synthesis72_of_construction` (Mint32 corrected
  CAPP). Mint70's exact-route boundary is interfaced
  (`exact_lower72`, `sqrt_impossible72`): the probabilistic
  family carries error `ε > 0` and is not contradicted by the
  exact degree-`n` lower bound. `mint72_verdict` is
  content-carrying (Hoeffding + interpolation + error tail +
  two-layer composition + `⌈n/10⌉` termination + exact lower
  bound + conditional sharp chain).

**Scope note.** The one-step correctness itself (`OneStep72`,
i.e. Mint71's `SharpProbabilisticConstruction71`) is not proved
in this loop — it is the named field that must be used. What is
proved is that the core decomposes with the step as its only
remaining conjunct, that the step's per-application and
two-step threading are discharged, and that the degree budget,
the error budget, the `10 ∣ n` removal, and the whole Mint42 /
Tilde / CAPP wiring are closed around it.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-72 -Command "cd lean; lake env lean -R .
  FrontierB3bMint72.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-72 EXIT=0`, 0 errors, 0 warnings.
- Dependency olean: `FrontierB3bMint71.olean` was missing and was
  built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint71.olean` (`EXIT=0`).
  Sister files were not built or edited, and no `.olean` is
  committed.
- `#print axioms` (11 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_72 **attempts**
  `SharpProbabilisticConstruction71` (mint_71's reduction of
  `CorrectedBudget70` to Mint57's `AW15_AssemblyThreading_core`)
  and isolates its step clause as the single named field
  `OneStep72`. Discharged around it: core decomposition
  (`construction72_iff_parts`), per-step application and
  two-step threading (`onestep_apply72`,
  `onestep_apply72_twice`), degree closed form with discharged
  closing inequality within the sharp `O(√(m ln 1/ε))` budget
  (`degree_budget72_of_construction`, `sharp72_of_recursive`),
  error threading (`geom_tail72`, `tail_absorb72`,
  `two_layer_error72`, `union_bound72`, `per_bit72`), the
  `10 ∣ n` removal integration (`ceilDiv10_ge72`,
  `ceilDiv10_eq72`, `ceilDiv10_lt72`, `sampling72_all_n`,
  `sampling72_dvd`), NEAR + interpolation (`near_eval72`,
  `near_comp_degree72`, `interp_engine72`), and Mint54's chain
  into Mint42's whole-cube assembly / Mint27 Tilde / Mint32
  corrected CAPP by application, compatible with mint_70's
  exact-degree-`n` refutation boundary. `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed
  for all `n`** (mint_57), threading induction **discharged**
  (mint_57), one-step reductions **discharged** (mint_59),
  product encoding + selector panel + link reduction
  **discharged** (mint_63), sampled-window analytic tail
  **discharged** (mint_65), every reduction around the pointwise
  window link **discharged** (mint_66), window-filter
  restriction reductions + degree accounting **discharged**
  (mint_67), sampled-weight stability + conditional uniform
  upgrade **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget **refuted**
  (mint_70), probabilistic sharp form **reduced to one named
  field** (mint_71), one-step clause **isolated with
  application + two-step threading discharged** (mint_72).
  Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint72.OneStep72` (= Mint71's
   `SharpProbabilisticConstruction71` = Mint57's
   `AW15_AssemblyThreading_core`, the AW15 §3 one-step composed
   family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget strengthening
   is **refuted** (mint_70); the probabilistic `√`-budget is
   **reduced to the single named step clause** (mint_72), with
   the core decomposition, per-step application, two-step
   threading, degree/error budget threading, and the `10 ∣ n`
   removal integration discharged around it. Covering route
   refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
