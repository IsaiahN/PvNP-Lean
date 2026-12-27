# Loop frontierb3b_mint_79: `ProductCoin78` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint78's named
field `ProductCoin78` (the canonical product coin with explicit
per-coin positioned windows `(kOf, rOf)` at sharp sizing
`rOf ≤ Dfun n ε`, `kOf + rOf ≤ n`, the last AW-side named step).
No P=NP/P!=NP claim.

## Verdict: REFUTED (as stated)

`lean/FrontierB3bMint79.lean` (`FrontierB3bMint.Mint79`; imports
`FrontierB3bMint78`, `FrontierB3bMint46`, `FrontierB3bMint70`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`choice` (`Classical.choice`), `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE WIDTH BUDGET ( analytic): with
  `δ = √10·√(ln 1/ε)/√n` (`delta79`), `δ·n = √10·√L·√n`
  (`delta_mul_n79`) and
  `2·δ·n ≤ 7·√(n·(L+30))` (`width_budget79`, `L = ln 1/ε`):
  the Mint78 window width is within the sharp
  `O(√(n·(L+30)))` scale that bounds `Dfun` in Mint46's
  closed form. The sizing *width* is not the obstruction.
- The CONDITIONAL PER-PAIR WINDOW SELECTION: for a given
  two-sided-good pair `(x, σ)` with window top `Hi ≤ n`, the
  integer window `[⌊Lo⌋₊, ⌈Hi⌉₊)` — selected from the sampled
  weight alone, not the true weight — contains the true
  weight, has `0 < r`, `k + r ≤ n`, and width
  `(r:ℝ) < 2δn + 2` (`pair_window79`); the degree comparison
  `r ≤ Dfun n ε` follows from `2δn + 2 ≤ Dfun n ε`
  (`pair_window_degree79`). The residual conditions are
  `Hi ≤ n` and the budget lower bound, not uniformity.
- THE UNIFORM PER-COIN SIZING (REFUTED): the residual named
  field `SharpWindowSizing79` isolates exactly the window part
  of `ProductCoin78` (per-*coin* `(kOf, rOf)` with
  `kOf + rOf ≤ n` containing the true weight for *every* `x`
  on good coins).
  `sizing_refuted79`: on the all-true input (`weight = n`),
  Mint78's band (`ε/2 < 1`) leaves a good coin, and no window
  with `k + r ≤ n` contains weight `n` (`no_window_top79`:
  `n = k + i`, `i < r` forces `k + r ≥ n + 1`). Hence
  `SharpWindowSizing79` and consequently `Mint78.ProductCoin78`
  (`productCoin78_refuted79`, at `n = 10, ε = 1/8` where the
  `10`-coin space makes the band and subfamily fractions
  force a coin good *and* in `Bset`) are uninhabited for every
  `Dfun`.
- THE REDUCTIONS (discharged, retained as implications):
  `SharpWindowSizing79` + `ProductCoin77` ⇒ `ProductCoin78`
  (`productCoin78_of_sizing`), and `ProductCoin78 →
  ProductCoin77 → ProductCoin76 → OneStep72`, with the Mint54
  chain (`construction79_of_parts`, `sharp79_of_productCoin78`)
  by application. The antecedent is refuted, so no endpoint
  claim is made.

**Scope note.** The refutation is of the *uniform per-coin
windows under `k + r ≤ n`*, not of the AW15 construction. The
obstruction is the `w = n` boundary (Mint46's `k + r ≤ n` side
condition) plus uniformity: a repair needs `k + r ≤ n + 1` (or
excluding the weight-`n` input) and coin/x-dependent
positioning, with the width analysis above discharged for the
per-pair form.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-79 -Command "cd lean; lake env lean -R .
  FrontierB3bMint79.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-79 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint78.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint78.olean`); the rest of
  the chain was already present. Sister files were not built or
  edited, and no `.olean` is committed.
- `#print axioms` (16 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_79 **attempts**
  `ProductCoin78` (the sharp window sizing, the last AW-side
  named step) and discharges the width budget
  (`2δn ≤ 7√(n·(L+30))`) and the conditional per-pair sizing
  (`[⌊Lo⌋₊, ⌈Hi⌉₊)`, width `< 2δn + 2`, degree comparison),
  then **refutes** the uniform per-coin sizing as stated —
  `SharpWindowSizing79` and `ProductCoin78` are uninhabited
  for every `Dfun` (weight-`n` boundary under `k + r ≤ n`).
  The remainder for a repair is the boundary/positioning
  reformulation (`k + r ≤ n + 1` or excluding `w = n`, with
  coin/x-dependent windows); `ProductCoin78 → ProductCoin77 →
  ProductCoin76 → OneStep72` and the Mint54 chain are threaded
  by application with the refuted antecedent. `AW15_InterpEngine`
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
  discharged and union-bound reduction discharged** (mint_73),
  composed gate **exhibited with evaluation / degree /
  conditional correctness discharged** (mint_74), both analytic
  tails **discharged** + interpolator reading **discharged**
  (mint_75), two-sided tails **transferred** (mint_76),
  exact-cover coin map **discharged canonically** (mint_77),
  composed-gate panel + sampled-weight window transport
  **discharged** (mint_78), sharp width budget + conditional
  per-pair sizing **discharged**, uniform per-coin sizing
  **refuted** (mint_79). Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to the boundary/positioning reformulation of
   `Mint78.ProductCoin78` (now **refuted as stated** by
   mint_79: uniform per-coin windows cannot contain the
   weight-`n` input under `k + r ≤ n`). The width budget and
   conditional per-pair sizing are discharged; the repair is
   `k + r ≤ n + 1` (or excluding `w = n`) with coin/x-dependent
   windows. The exact-cover coin map (existence + `K`-cover
   fraction equivalence), both sampling tails (canonical and
   transferred), the fraction preservation, the composed gate
   in both panel orientations, the window positioning transported
   to the sampled-weight window step, the interpolator reading
   on a positioned window, the union-bound reduction,
   degree/error budget threading, and the `10 ∣ n` removal are
   discharged around the remaining reformulation. Covering
   route refuted (Mint42); exact `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
