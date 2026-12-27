# Loop frontierb3b_mint_73: `Mint72.OneStep72` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint72's named field
`Mint72.OneStep72` (= Mint71's `SharpProbabilisticConstruction71` =
Mint57's `AW15_AssemblyThreading_core`, the AW15 §3 one-step recursive
composed family: sample + NEAR + interpolated per-bit gates, threaded
pointwise over the whole cube; Mint46 `AW15_ThresholdPolySharp`
probabilistic form: degree `O(√(m ln 1/ε))`, pointwise error `≤ ε`,
whole cube). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise73`

`lean/FrontierB3bMint73.lean` (`FrontierB3bMint.Mint73`; imports
`FrontierB3bMint72`, `FrontierB3bMint48`, `FrontierB3bMint59`; kernel
`EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`, `choice`
(`Classical.choice`), `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- (a) The sampling window, discharged. `SampleBad73` names the
  concrete sampling-bad predicate (`sampleWeight` over
  `s = ⌈n/10⌉` below the true mean by `√10·√(ln 1/ε)/√n`), and
  `sampleWindow73` proves the `ε/4` bad fraction from Mint57's
  `sampling57_all_n` (via Mint72 `sampling72_all_n`), all `n ≥ 10`,
  no divisibility; `sampling73_dvd` recovers Mint52's `n/10` form.
- (b) The composed pointwise link, isolated. `ComposedPointwise73
  Dfun` states the product-coin formulation: a shared
  shared-randomness family `P` of degree `≤ Dfun n ε`, a fixed
  sample map `σOf`, and per-`(j, x)` a subfamily-good set `B`
  (bad `≤ ε/4`) with the sampled-bad fraction `≤ ε/4` and
  pointwise `P r j = thrBit j x` on (not sampled-bad) `∧ B`.
  The ingredients are discharged: NEAR evaluation and its
  in-window/out-of-window cases (`near_eval73`, `near_one73`,
  `near_zero_of_A73`), Mint48's det-1 binomial unimodularity
  (`binomDetOne73`, `AW15_BinomDetOne` proved) and exact window
  interpolation (`interp73`, `interp_apply73`), composed degree
  `≤ 2D + r` (`compDegree73`). That the composed gate recovers
  the threshold bit on good coins (sampled weight in the NEAR
  window ⇒ selector + interpolator correct) is the named link.
- (c) The union-bound reduction, discharged.
  `onestep73_of_composed73` proves `ComposedPointwise73 Dfun →
  Mint72.OneStep72 Dfun` by the discharged `union_bound73` /
  `good_fraction73` / `oneStep_error73` (`ε/4 + ε/4 ≤ ε`):
  sampling-good plus subfamily-good gives the `≥ 1 − ε` good
  fraction at degree `≤ Dfun n ε`.
- Degree / error budgets, discharged by Mint72 application:
  `degree_budget73_of_construction` (`200·C·√(n·(L+30))`),
  `sharp73_of_recursive` (`O(√(m ln 1/ε))`), `geom_tail73`,
  `tail_absorb73`, `two_layer_error73`.
- Threading, discharged by Mint72 application: per-step and
  two-step (`n → n/10 → n/100`) application of the step,
  `recursive73_of_construction`, `sharp73_of_construction`,
  `assembly73_of_construction` (Mint42 whole-cube assembly),
  `synthesis73_of_construction` (Mint32 corrected CAPP), and
  Mint70's exact-route boundary `exact_lower73` (degree `n` for
  exact gates; the probabilistic family is not contradicted).

**Scope note.** The one-step correctness itself
(`ComposedPointwise73`, i.e. the Mint72 one-step core) is not
proved in this loop — it is the named field that must be used.
What is proved is that the sampling window is discharged, that
the composed link implies the step by a discharged union bound,
and that degree/error budget threading, two-step threading, and
the whole Mint42 / CAPP wiring close around it.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-73 -Command "cd lean; lake env lean -R .
  FrontierB3bMint73.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-73 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint72.olean` was missing and was
  built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint72.olean` (`EXIT=0`).
  Sister files were not built or edited, and no `.olean` is
  committed.
- `#print axioms` (15 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_73 **attempts**
  `Mint72.OneStep72` (Mint71's reduction of `CorrectedBudget70`
  to Mint57's `AW15_AssemblyThreading_core`) and isolates the
  composed pointwise link as the single named field
  `ComposedPointwise73`. Discharged around it: sampling window
  (`sampleWindow73`, all `n`, no divisibility), NEAR + det-1
  interpolation + degree composition (`near_*73`,
  `binomDetOne73`, `interp73`, `compDegree73`), the union-bound
  reduction (`onestep73_of_composed73`), degree/error budget
  threading (`degree_budget73_of_construction`,
  `geom_tail73`, `two_layer_error73`), per-step/two-step
  threading, and Mint54's chain into Mint42's whole-cube assembly
  / Mint32 corrected CAPP by application, compatible with mint_70's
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
  application + two-step threading discharged** (mint_72),
  composed pointwise link **isolated with sampling window
  discharged and union-bound reduction discharged** (mint_73).
  Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint73.ComposedPointwise73` (= Mint72's `OneStep72` =
   Mint71's `SharpProbabilisticConstruction71` = Mint57's
   `AW15_AssemblyThreading_core`, the AW15 §3 one-step composed
   family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget strengthening
   is **refuted** (mint_70); the probabilistic `√`-budget is
   **reduced to the single named composed-pointwise link**
   (mint_73), with the sampling window, NEAR + interpolation,
   union-bound reduction, degree/error budget threading, and the
   `10 ∣ n` removal discharged around it. Covering route
   refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
