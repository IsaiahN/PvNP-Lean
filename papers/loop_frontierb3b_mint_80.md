# Loop frontierb3b_mint_80: `ProductCoin78` REPAIR attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint79 named the
repair for `ProductCoin78`: `k + r ≤ n + 1` (or excluding the
weight-`n` input) with coin/x-dependent positioning. No
P=NP/P!=NP claim.

## Verdict: REFUTED — both repairs fail as uniform sharp statements (uniformity resonance)

`lean/FrontierB3bMint80.lean` (`FrontierB3bMint.Mint80`; imports
`FrontierB3bMint79`, `FrontierB3bMint57`, `FrontierB3bMint75`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`choice` (`Classical.choice`), `Quot.sound`; 0 errors,
2 linter warnings).

**What was discharged.**

- (a) THE `n + 1` WINDOW ADMITS THE TOP INPUT: `(n, 1)`
  satisfies `n + 1 ≤ n + 1` and contains weight `n`
  (`top_window_admits80`); `(0, n + 1)` contains every weight
  (`window_all_top80`, Mint78 by application). Mint79's
  single-input obstruction is removed by the `+1`.
- (b1) REPAIR 1, EXACT FORM: `SharpWindowSizing80 Dfun`
  (uniform per-coin windows, `kOf + rOf ≤ n + 1`) and the
  assembled `ProductCoin80 Dfun`. It breaks twice: (i) the
  top window `(n, 1)` is outside every interpolator interface
  — Mint63/Mint76/Mint78 all need `k + r ≤ n`
  (`top_window_outside_interp80`); extending interpolation
  across the top window is the named field `InterpTop80`
  (NOT discharged). (ii) The couple bound (below) forces
  `rOf = n + 1` on a jointly-good coin.
- (b2) REPAIR 2, EXACT FORM: `SharpWindowExcludingTop80 Dfun`
  (sizing only for `weight < n`, `k + r ≤ n` kept) conjoined
  with the named x-dependent selector field `TopSelector80
  Dfun` (NOT discharged) as `ExcludingTop80`. The included
  couple `(weight 0, weight n − 1)` forces `rOf ≥ n` on a
  jointly-good coin.
- THE COUPLE BOUND (discharged): Mint78's canonical band
  `ε/2` per input + the union bound leave a coin good for
  two prescribed inputs at once (`good_coin_couple80`); for
  the assembled coin, four predicates (good on both extreme
  inputs × both per-input `Bset`s, bad fractions summing to
  `5ε/4 < 1`) leave a coin passing all four
  (`productCoin80_couple_coin80`). Containing weight `0`
  forces `kOf = 0`; containing weight `n` (resp. `n − 1`)
  then forces `rOf ≥ n + 1` (resp. `≥ n`):
  `sizing80_lower` (`n + 1 ≤ Dfun n ε`),
  `excludingTop80_lower` (`n ≤ Dfun n ε`),
  `productCoin80_lower80` (`n + 1 ≤ Dfun n ε`).
- (c) DEGREE/ERROR ACCOUNTING: under the Mint57 sharp budget
  (`SharpBudget80`), the closed form gives
  `Dfun n ε ≤ 200C·√(n·(L+30))` (`degree_accounting80`, by
  application); at `n = K²`, `K > 1400C`, this is `< n`
  (`budget_beaten80`); the composed gate has degree
  `≤ 2D + r` (`composed_degree_accounting80`); errors are
  unchanged: band `ε/2` + subfamily `ε/8 ≤ ε`
  (`error_accounting80`, Mint78 by application). Hence all
  three budget refutations hold:
  `sizing80_refuted_of_budget80`,
  `excludingTop80_refuted_of_budget80`,
  `productCoin80_refuted_of_budget80`.
- THE CORRECTED STATEMENT (discharged): positioning must be
  PER-PAIR `(x, σ)`, not per-coin — `[⌊Lo⌋₊, ⌈Hi⌉₊)` read
  off the sampled weight contains the true weight with
  `k + r ≤ n`, `(r:ℝ) < 2δn + 2`, and `r ≤ D` under
  `2δn + 2 ≤ D` (`corrected_window80`,
  `corrected_window_degree80`; Mint79 by application). No
  `n + 1` relaxation and no top exclusion: the window moves
  with `x` via `σ`.
- THE REDUCTIONS (discharged): `SharpWindowSizing80` +
  `ProductCoin77` ⇒ `ProductCoin80` (`productCoin80_of_sizing80`),
  and `ProductCoin80 → ProductCoin77 → ProductCoin76 →
  OneStep72`, sharp form by application. The antecedents are
  refuted under the budget, so no endpoint claim is made.

**Scope note.** The refutation is of the *uniform per-coin*
sharp sizing under either repair, not of the AW15
construction. The boundary obstruction is a uniformity
resonance: each repair buys closure at one side (the top
single input) and breaks at the other (the opposite-end
couple pinning `r`, and the interpolator's `k + r ≤ n`
side condition). Named residuals: `InterpTop80`,
`TopSelector80`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-80 -Command "cd lean; lake env lean -R .
  FrontierB3bMint80.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-80 EXIT=0`, 0 errors, 2 linter
  warnings (`introMerge`).
- Dependency oleans: `FrontierB3bMint79.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint79.olean`); the rest
  of the chain was already present. Sister files were not
  built or edited, and no `.olean` is committed.
- `#print axioms` (25 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_80 **attempts** both
  Mint79-named repairs of `ProductCoin78` — the `k + r ≤ n + 1`
  uniform sizing (`SharpWindowSizing80`/`ProductCoin80`) and
  the top-excluding sizing + x-dependent selector
  (`ExcludingTop80` = `SharpWindowExcludingTop80` ∧
  `TopSelector80`, named) — and **refutes** both as uniform
  sharp statements under the Mint57 budget, by the exact
  couple bound (weights `0` and `n` pin `r ≥ n + 1`;
  weights `0` and `n − 1` pin `r ≥ n`; four-predicate union
  bound for the assembled coin). The `n + 1` window
  additionally falls outside the interpolator's
  `k + r ≤ n` interface (named `InterpTop80`). The corrected
  statement — per-pair `(x, σ)` positioning
  (`corrected_window80`) — is **discharged** (Mint79 by
  application). `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`**
  (mint_57), threading induction **discharged** (mint_57),
  one-step reductions **discharged** (mint_59), product
  encoding + selector panel + link reduction **discharged**
  (mint_63), sampled-window analytic tail **discharged**
  (mint_65), every reduction around the pointwise window
  link **discharged** (mint_66), window-filter restriction
  reductions + degree accounting **discharged** (mint_67),
  sampled-weight stability + conditional uniform upgrade
  **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget **refuted**
  (mint_70), probabilistic sharp form **reduced to one named
  field** (mint_71), one-step clause **isolated with
  application + two-step threading discharged** (mint_72),
  composed pointwise link **isolated with sampling window
  discharged and union-bound reduction discharged** (mint_73),
  composed gate **exhibited with evaluation / degree /
  conditional correctness discharged** (mint_74), both
  analytic tails **discharged** + interpolator reading
  **discharged** (mint_75), two-sided tails **transferred**
  (mint_76), exact-cover coin map **discharged canonically**
  (mint_77), composed-gate panel + sampled-weight window
  transport **discharged** (mint_78), sharp width budget +
  conditional per-pair sizing **discharged**, uniform
  per-coin sizing **refuted** (mint_79), both Mint79-named
  boundary repairs **refuted as uniform sharp statements**,
  per-pair positioning **discharged as the corrected
  statement** (mint_80). Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   reduced to per-pair positioning of the product coin
   (mint_80: uniform per-coin windows are refuted under both
   Mint79 repairs — `k + r ≤ n + 1` and top-exclusion — by
   the couple bound; the per-pair `(x, σ)` window
   (`corrected_window80`) is discharged). Named residuals:
   `InterpTop80` (interpolator at `k + r ≤ n + 1`) and
   `TopSelector80` (degree-budgeted selector for `w = n`).
   The exact-cover coin map, both sampling tails, the
   fraction preservation, the composed gate in both panel
   orientations, the sampled-weight window transport, the
   interpolator reading on a positioned window, the
   union-bound reduction, degree/error budget threading,
   and the `10 ∣ n` removal are discharged around the
   remaining reformulation. Covering route refuted (Mint42);
   exact `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
