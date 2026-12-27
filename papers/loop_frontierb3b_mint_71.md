# Loop frontierb3b_mint_71: `CorrectedBudget70` probabilistic sharp attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint70's `CorrectedBudget70`
(the Mint46 `AW15_ThresholdPolySharp` probabilistic form: shared-randomness
threshold polynomials, degree `O(√(m ln 1/ε))`, pointwise error `≤ ε`,
whole cube). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `SharpProbabilisticConstruction71`

`lean/FrontierB3bMint71.lean` (`FrontierB3bMint.Mint71`; imports
`FrontierB3bMint70`, `FrontierB3bMint57`, `FrontierB3bMint52`,
`FrontierB3bMint49`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- (a) Randomized family construction, closed except the core.
  `SharpProbabilisticConstruction71` := Mint57's
  `AW15_AssemblyThreading_core` (the AW15 §3 one-step recursive
  composed family: sample + NEAR + interpolated per-bit gates,
  threaded pointwise over the whole cube) — the genuine sub-step
  exceeding this loop, isolated as the single named field.
  Everything around it is discharged and citable from this file:
  sampling for all `n` (`sampling_all_n71`, `sampling_dvd71`,
  via Mint57's `10 ∣ n` removal from Mint52's Bernoulli MGF;
  `bernoulli71`/`bernoulli_field71`/`hoeffding71`), the NEAR selector
  eval/degree (`near_eval71`, `near_degree71`,
  `near_comp_degree71` with degree `≤ 2D + r`), the interpolation
  engine (`interp_engine71`, Mint48 via Mint57, unconditional), and
  the threading induction (`recursive71_of_construction`, Mint57's
  strong induction on `n` running Mint46's discharged recursion
  through the probabilistic error form).
- (b) Degree accounting within the sharp budget, discharged.
  `degree_closed_form71` (Mint57, with Mint46 `closing_ineq`
  discharged at `K = 200·C`, `closing_ineq71`) and
  `sharp71_of_recursive` / `corrected71_of_construction`
  (degree `1200·C·√(m ln(1/ε))` via Mint46 `sharp_of_recursive`).
  Mint70's refutation boundary is interfaced as the exact-route
  limit: `exact_lower_bound71` (exact full-range degree `= n` for
  `thrBit 1`), `subwindow71` (degree `r − 1` = window width),
  `sqrt_impossible71` (no exact gate meets the `√` budget
  eventually). Below the `√` line exact is impossible, so pointwise
  error `≤ ε` — not exactness — is the target; the sharp family
  carries only a `≥ 1 − ε` good fraction per `x`, never the `∀ x`
  exactness Mint70 refutes, hence no contradiction.
- (c) Error additivity into Mint42's whole-cube assembly wiring,
  discharged modulo the named field. `geom_series71` (Mint46's
  `δ+δ/4+⋯ ≤ (4/3)δ` recurrence error), `union_bound71` /
  `per_bit71` / `per_bit_tends_zero71` (Mint49's `(m+1)²` bad-event
  additivity, `1/(m+1) → 0`), `sharp71_of_construction`,
  `corrected71_of_construction` (Mint70's `CorrectedBudget70`
  interface, `corrected71_iff_sharp`), `gamma71_of_construction`,
  `assembly71_of_construction` (Mint42's
  `RemainingField_WholeCubeAssembly`), `symm71_of_assembly`,
  `tilde71_of_construction` (Mint27), `synthesis71_of_construction`
  (Mint32 corrected CAPP). `mint71_verdict` is content-carrying
  (Hoeffding + interpolation + error tail + exact degree-`n`
  lower bound + conditional sharp chain).

**Scope note.** The probabilistic sharp form itself
(`SharpProbabilisticConstruction71` = Mint57's one-step core) is
not proved in this loop — it is the named field that must be used.
What is proved is that *every* reduction around it (sampling,
interpolation, degree closed form, error additivity, whole-cube /
Tilde / CAPP wiring, and compatibility with Mint70's exact-route
refutation) is closed; the remaining strength in the assembly core
is exactly the threaded pointwise correctness of the composed
family.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-71 -Command "cd lean; lake env lean -R .
  FrontierB3bMint71.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-71 EXIT=0`, 0 errors, 0 warnings.
- Dependency olean: `FrontierB3bMint70.olean` was missing and was
  built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint70.olean` (`EXIT=0`).
  Sister files were not built or edited, and no `.olean` is
  committed.
- `#print axioms` (14 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_71 **attempts**
  `CorrectedBudget70` in its probabilistic sharp form and reduces it
  to the single named field `SharpProbabilisticConstruction71`
  (= Mint57 `AW15_AssemblyThreading_core`, the AW15 §3 one-step
  recursive composed family). Discharged around it: sampling for
  all `n` (mint_57/mint_52), NEAR + interpolation (mint_46/mint_48/
  mint_57), degree closed form with discharged closing inequality
  within the sharp `O(√(m ln 1/ε))` budget (mint_46/mint_57),
  error additivity (`δ+δ/4+⋯`, `(m+1)²` union bound) into Mint42's
  whole-cube assembly / Mint27 Tilde / Mint32 corrected CAPP, and
  compatibility with mint_70's exact-degree-`n` refutation
  boundary. `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`** (mint_57),
  threading induction **discharged** (mint_57), one-step reductions
  **discharged** (mint_59), product encoding + selector panel +
  link reduction **discharged** (mint_63), sampled-window analytic
  tail **discharged** (mint_65), every reduction around the
  pointwise window link **discharged** (mint_66), window-filter
  restriction reductions + degree accounting **discharged**
  (mint_67), sampled-weight stability + conditional uniform
  upgrade **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget **refuted**
  (mint_70), probabilistic sharp form **reduced to one named
  field** (mint_71). Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint71.SharpProbabilisticConstruction71` (= Mint57's
   `AW15_AssemblyThreading_core`, the AW15 §3 one-step composed
   family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget strengthening
   is **refuted** (mint_70); the probabilistic `√`-budget is
   **reduced to the single named field** (mint_71), with every
   surrounding reduction discharged. Covering route refuted
   (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
