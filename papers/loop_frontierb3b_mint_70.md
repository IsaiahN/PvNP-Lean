# Loop frontierb3b_mint_70: AW15 degree budget attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint69's `D = n`
exact construction vs AW15's `O(√(m log 1/ε))` degree budget.
No P=NP/P!=NP claim.

## Verdict: REFUTED (option (c) — the exact full-range route is
impossible; corrected hypothesis named, no sub-field assumed)

`lean/FrontierB3bMint70.lean` (`FrontierB3bMint.Mint70`; imports
`FrontierB3bMint69`, `FrontierB3bMint48`, `FrontierB3bMint47`,
`FrontierB3bMint46`, `FrontierB3bMint25`, `FrontierB3bMint51`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- (subwindow budget — the Mint69 construction restricted):
  `subwindow_interp70` — on any weight window `[k, k+r)` there is
  a gate of degree `r − 1` taking prescribed values on every
  input of weight `k + i` (Mint47's discharged interpolation via
  Mint48's proved `AW15_BinomDetOne`; Mint46's `k + r ≤ n` side
  condition unused, exactly as in Mint69). So the degree scale
  of this construction is the *window width*, not the range:
  the full range `[0, n]` is the case `r = n + 1`, degree `n`
  (`fullrange_interp70`, Mint69 `thr_gate69`). A claim that
  degree `r − 1` with `r ≪ n` works on the full range is
  precisely what is refuted below.
- (kernel counterexample / lower bound, `Ω(n)` — in fact `= n`):
  `exact_degree_ge_n70` — the threshold bit `thrBit 1` (OR) on
  the full weight range `[0, n]` has exact `F₂` degree `n`:
  every gate computing it on *every* `x` has degree `≥ n`
  (and `not_exact_degree_le70`: none of degree `≤ n − 1`,
  `n ≥ 1`). Proof is the full-cube top-coefficient argument
  recycling Mint25's discharged `poly_sum_zero_plain`
  (`mono_sum_zero_plain`: a monomial of degree `< n` misses
  some coordinate and sums to `0` over the cube). Hence any
  gate of degree `< n` sums to `0`, while
  `sum_thrBit_one70` computes `∑_x thrBit 1 x = 1` in `ZMod 2`
  (`thrBit 1 x = 1 + [x = 0]`; `∑_x 1 = (2^n : ZMod 2) = 0`
  for `n ≥ 1`, plus the singleton zero input). Tightness:
  Mint69's gate at `j = 1` attains degree `n`.
- (sqrt budget unattainable by the exact route):
  `sqrt_budget_eventually_lt70` — for every fixed `C > 0` and
  `0 < ε < 1/4`, eventually `C·√(n·ln(1/ε)) < n` (by squaring;
  equivalent to `C²·ln(1/ε) < n`). With the lower bound,
  `exact_family_sqrt_impossible70` — no gate exact on every
  `x` meets `D ≤ C·√(n·ln(1/ε))` for any constant `C` at any
  fixed `ε < 1/4`. The full weight range is the kernel window
  where the exact determinative degree is `n`, not `√`.
- (corrected hypothesis, named): `CorrectedBudget70` := Mint46's
  `AW15_ThresholdPolySharp` (the *probabilistic* AW15 budget:
  shared-randomness distribution, per-`x` good fraction
  `≥ 1 − ε`, via the recursive sampling/window construction
  whose closed form `degree_closed_form` and closing
  inequality `closing_ineq` are already discharged in Mint46).
  `corrected_budget70_iff` is `Iff.rfl`; `sharp_of_recursive70`
  re-exports Mint46's `sharp_of_recursive` (consumption of the
  corrected hypothesis through the discharged chain).
  `mint70_verdict` is content-carrying (subwindow
  interpolation + exact degree-`n` lower bound + tightness).

**Scope note.** The refutation is for the error-`0`, all-`x`,
all-coins form obtained by trying to squeeze Mint69's
full-range interpolation to `O(√(m log 1/ε))`. It does not
refute AW15's actual statement, which allows per-`x` error
`≤ ε` over a distribution; the corrected hypothesis above is
the named form that must be used. Mint46's recursion/closed
form (the probabilistic route to the budget) is untouched.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-70 -Command "cd lean; lake env lean -R .
  FrontierB3bMint70.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-70 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint69.olean` was missing and
  was built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint69.olean` (`EXIT=0`).
  Sister files were not built or edited, and no `.olean` is
  committed.
- `#print axioms` (11 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_70 **refutes** the
  exact full-range extension of mint_69 to the AW15 `√`
  budget — the exact determinative degree of `thrBit 1` (OR)
  on the full range is `n` (`exact_degree_ge_n70`,
  `sum_thrBit_one70`, tight vs mint_69), and
  `C·√(n·ln(1/ε)) < n` eventually for every fixed `C > 0`,
  `0 < ε < 1/4` (`sqrt_budget_eventually_lt70`,
  `exact_family_sqrt_impossible70`). The corrected hypothesis
  is named as `CorrectedBudget70` := Mint46's
  `AW15_ThresholdPolySharp` (probabilistic, per-`x` error
  `≤ ε`, via Mint46's discharged recursion/closed form).
  Subwindow exact interpolation at degree `r − 1`
  (`subwindow_interp70`) remains discharged. `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed
  for all `n`** (mint_57), threading induction **discharged**
  (mint_57), one-step reductions **discharged** (mint_59),
  product encoding + selector panel + link reduction
  **discharged** (mint_63), sampled-window analytic tail
  **discharged** (mint_65), every reduction around the
  pointwise window link **discharged** (mint_66),
  window-filter restriction reductions + degree accounting
  **discharged** (mint_67), sampled-weight stability +
  conditional uniform upgrade **discharged** (mint_68),
  uniform gluing (degree `n`) **discharged** (mint_69),
  exact-route `√`-budget **refuted** (mint_70).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   reduced to Mint57's `AW15_AssemblyThreading_core` full form
   (the AW15 budget in probabilistic form,
   `Mint70.CorrectedBudget70` := Mint46's
   `AW15_ThresholdPolySharp`). The AW-side named step
   `Mint68.UniformGluing68` is **closed** (mint_69, degree
   `n`, now proved degree-optimal for the exact full-range
   route by mint_70); the exact `√`-budget strengthening is
   **refuted** (mint_70). The remaining strength in the
   assembly core is the `Dfun`/base-family recursion at the
   AW15 degree budget in its corrected (probabilistic,
   per-`x` error `≤ ε`) form, carried by Mint46
   `AW15_RecursiveConstruction`. Covering route refuted
   (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
