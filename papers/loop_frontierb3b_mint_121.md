# Loop frontierb3b_mint_121: `LowDegreeSelector120` attack (the budget inequality — the last direct-AW15 analytic residue) — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_120.  Mint120 exhibited the exact
sampled-weight selector (`sampleSelector120`, degree
`≤ s = ceilDiv10 n`) and the deterministic uniform gate
`uniformGate120` reading `thrBit` pointwise on every
window-good `(x, r)` at degree `≤ s + swinSup120`, and
isolated `LowDegreeSelector120` (a selector family of degree
`Dsel` with `Dsel + swinSup120 n eps ≤ Dfun89 n eps`) as
the selector-form residue: uniformity at `Dfun89` is
equivalent (sufficiency discharged) to the budget
inequality for some selector degree.  This mint attacks
that inequality directly: either the discharged `Dsel = s`
satisfies the bound, or a strictly lower-degree exact
selector is needed.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `LowDegreeSelector121` (the `Dsel = s` sub-route `BudgetDischarged121` is REFUTED)

`lean/FrontierB3bMint121.lean` (`FrontierB3bMint.Mint121`;
imports `FrontierB3bMint120`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE DISCHARGED-SELECTOR BUDGET IS FALSE (`dfun_lt_s121`,
  `s_eq_121`, `not_budget_s121`) — NEW: the Mint120
  budget with the discharged degree,
  `BudgetDischarged121 : ∀ n eps, 10 ≤ n → 0 < eps < 1/4 →
  s + swinSup120 n eps ≤ Dfun89 n eps`, is FALSE.  Counterexample
  `n = 10^9`, `eps = 1/5`: `s = ceilDiv10 10^9 = 100000000`,
  while the Mint89 closed form gives
  `(Dfun89 : ℝ) ≤ 400·√(10^9·(log 5 + 30)) ≤ 400·185000
  = 74000000 < 100000000 = s ≤ s + swinSup120`
  (crude `log 5 ≤ 4`, so the radicand `≤ 34·10^9 ≤ 185000²`).
  The Mint116 numeric at `10^7` is too weak for this
  purpose (`s = 10^6 < 7.4·10^6` there); the crossover
  `n/10 > 400·√(n·(log(1/eps)+30))` is at `n ≳ 5·10^8`,
  witnessed at `10^9`.  Hence the literal `Dsel = s`
  discharge cannot satisfy the Mint120 budget for all `n`:
  the deterministic route needs a strictly lower-degree
  exact selector at large `n`.
- STRICTLY-LOWER-DEGREE FORM (`lt_s_of_lowDegree121`) — NEW:
  any witness to `LowDegreeSelector121` at `(10^9, 1/5)`
  must have `Dsel < s` (indeed `Dsel ≤ Dfun89 < s`, since
  `swinSup120 ≥ 0`).  The minimal remaining step is thus a
  selector of strictly lower degree than the discharged
  one; no `Dsel < s` exact construction is exhibited in
  this loop (the indicator polynomial has literal degree
  `s` over the sampled bits, and its `F₂` multilinear
  lower bound is outside the loop budget).
- THE CHAIN (`uniformPointwise121_of_selector121`,
  `onestep121_of_selector121`, `recursive121_of_selector121`,
  `assembly121_of_selector121`, `construction121`,
  `assemblyVia54_121`, `uniformFamilyDegreeN121`,
  `onestep121_of_composed121`, `composed121_of_uniform121`,
  `onestep121_of_uniform121`, `#print axioms`) — DISCHARGED
  by application to Mint120.  The catalog-route selector stays
  refuted (`not_perCoinSelector121`); the deterministic gate
  and its degree/reading are carried (`uniformGate_degree121`,
  `uniformGate_reads121`, `dischargedSelector_degree121`).

**Named sub-fields (not discharged).** Minimal remainder:
`LowDegreeSelector121` (definitionally
`Mint120.LowDegreeSelector120`) — a sampled-weight selector
family, per `(n, eps)`, of degree `Dsel` with
`Dsel + swinSup120 ≤ Dfun89`; at large `n` any witness
satisfies `Dsel < s` (`lt_s_of_lowDegree121`), so it is a
lower-degree exact selector, not the discharged `s`-degree
indicator.  Implies `UniformPointwise121`, hence `OneStep121`
and the whole Mint54 chain.  `UniformPointwise121`
(definitionally `Mint120.UniformPointwise120`) retained as
the original minimal field.  Numeric: `WindowWidth121`.
Panel alias: `ProductCoin121 = Mint75.ProductCoin75 Dfun89`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-121 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint121.lean"` — `BUILD-END owner=mint-121
  EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint120.olean` was missing
  (Mint120 was type-checked without producing an olean), so
  it was built first via the same wrapper with
  `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint120.olean
  FrontierB3bMint120.lean` (`EXIT=0`).  No `.olean` committed;
  no sister files edited; only `lean/FrontierB3bMint121.lean`
  and this paper created (the pre-existing
  `lean/FrontierB3bMint41.lean` modification and other
  untracked sister files left alone).
- `#print axioms` (21 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_121 attacks the
  budget inequality `Dsel + swinSup120 ≤ Dfun89` of mint_120.
  The discharged `Dsel = s` route is REFUTED as a universal
  discharge: at `n = 10^9`, `eps = 1/5`, `s = 10^8` exceeds
  the Mint89 closed form `Dfun89 ≤ 400·√(n·(log(1/eps)+30))
  ≤ 7.4·10^7 < s` (`not_budget_s121`), so no proof of
  `LowDegreeSelector120` can use the literal sampled-weight
  indicator at degree `s` for all `n`.  The remaining step
  is exactly a strictly lower-degree exact sampled-weight
  selector (`LowDegreeSelector121`; at the counterexample
  any witness has `Dsel < s`, `lt_s_of_lowDegree121`).
  Existence of such a selector is NOT discharged: its
  degree lower bound (the `F₂` multilinear degree of the
  weight indicator over the sampled bits) is outside this
  loop.  The deterministic uniform gate at degree
  `≤ s + swinSup120`, the distribution-over-quotient no-go
  (mint_119), the catalog-route refutation, and the
  selector-free panel (`ProductCoin121`) are chain-connected
  as before.  The whole chain (recursive → sharp →
  whole-cube assembly) follows from `LowDegreeSelector121`.
- Also (chain from selector): `LowDegreeSelector121 →
  UniformPointwise121 → OneStep121 →
  Mint46.AW15_RecursiveConstruction →
  Mint72.SharpProbabilisticConstruction72 →
  Mint42.RemainingField_WholeCubeAssembly`.

## Tier B open-field list (updated)

1. `LowDegreeSelector121` — the selector form of the
   uniformity residue, strictly-lower-degree form: a
   sampled-weight selector family, per `(n, eps)`, of
   degree `Dsel` with `Dsel + swinSup120 ≤ Dfun89`
   (discharged `s`-degree selector REFUTED as a universal
   budget witness at `(10^9, 1/5)`: `s = 10^8 > Dfun89`;
   any witness at large `n` has `Dsel < s`).  Implies
   `UniformPointwise121`, hence `OneStep121` and the
   whole Mint54 chain.
2. `UniformPointwise121` (alias `Mint120.UniformPointwise120`
   = `Mint119.UniformPointwise119` = … =
   `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Deterministic
   uniform gate exhibited at degree `≤ s + swinSup120`
   (mint_120, carried); the `Dfun89` budget is the named
   selector residue above.  Alias `ComposedPointwise121` =
   `Mint73.ComposedPointwise73 Dfun89`.
3. `WindowWidth121` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
4. `ProductCoin121` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117–121).
5. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
6. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
7. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
