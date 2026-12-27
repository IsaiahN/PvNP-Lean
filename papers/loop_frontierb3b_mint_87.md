# Loop frontierb3b_mint_87: `HalfSelect86` attempt (preset per-coin alignment) — REFUTED

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint86's named
residual `HalfSelect86`: the preset per-coin choice
`(kOf, rOf)` (chosen from the coin/sample alone, before `x`)
that must align with the `x`-dependent choice bit
`halfBit86 = [mid ≤ weight x]` on `≥ 1 − ε/8` of the coins
per `x` — the last AW-side selector alignment step.
No P=NP/P!=NP claim.

## Verdict: REFUTED for `HalfSelect86` as stated (hence also for `SampleHalfSelect85`)

`lean/FrontierB3bMint87.lean` (`FrontierB3bMint.Mint87`; imports
`FrontierB3bMint86`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
2 style warnings (`haveI` linter remarks)).

**The refutation (DISCHARGED).** At the vacuous-band instance
`n = 10`, `ε = 1 / exp 10` (`δ = √10 > 1`,
`Mint84.band_vacuous84`: every pair `(x, σ)` is good), any
preset per-coin windows `(kOf, rOf)` with a per-`x` `Bset`
(bad fraction `≤ ε/8 < 1/32`) force a shared good coin
between the all-false input (weight `0`) and the all-true
input (weight `10`): by Mint85 `bsetUnion85` the conjunction
of the two `Bset`s has bad fraction `≤ ε/8 + ε/8 = ε/4
< 1/16 < 1`, hence is nonempty. At that shared coin the
single preset window (length `≤ (10+2)/2 = 6`, on-interface)
would need to contain both weight `0` and weight `10`,
but `kOf r + j.val ≤ 9 < 10` — contradiction
(`halfSelect87_refuted`). Corollary:
`SampleHalfSelect85` is refuted too
(`sampleHalfSelect87_refuted`), via Mint86's identity
`HalfSelect86 ↔ SampleHalfSelect85`
(`halfSelect_iff85_87`): the `Bset` escape hatch is too
small (`ε/8`) to separate the two extreme inputs.

**Why no preset exists (all constructions closed off).**
Canonical cover, the Mint77 `canonicalOf77` construction,
and averaging/union-bound arguments all fail for the same
structural reason: the choice bit genuinely flips between
`x = ⊥ⁿ` (weight `0`) and `x = ⊤ⁿ` (weight `10`) on shared
good coins, and one coin-alone preset window cannot serve
both. The preset cannot align with the `x`-dependent bit
on `≥ 1 − ε/8` of the coins for all `x` at once — this is
not a bad choice of preset but a proof that no preset
exists.

**What was discharged around it (Mint86/Mint85 by
application).**

- THE EXPLICIT RULE (`halfChoice87`, Mint86 `halfChoice86`):
  midpoint bit `halfBit86` selects the containing half;
  both halves sample-selected, only the bit is
  `x`-dependent.
- THE SELECTOR GATE (`selectorGate87`, Mint86
  `halfSelectorGate86`): per-coin midpoint-threshold gates
  of degree `≤ n` exist for any preset (Mint70) — the
  gate half of any selector construction is always
  available.
- THE PANEL (`panelChosen87`, Mint86 `halfPanelChosen86`):
  composed gate reads `thrBit` on the chosen half with
  interpolator degree `< (r+1)/2` — the reading is fine;
  it is the preset feeding it one window per coin for all
  `x` that fails.
- ERROR ACCOUNTING (`halfError87`, Mint86 `halfError86`,
  Mint85): `ε/2 + ε/8 = 5ε/8 ≤ ε`.
- THE CONDITIONAL (`halfSelectRead87`, Mint86
  `halfSelectRead86`): correct as a conditional, now
  vacuous — its premise `HalfSelect86` is refuted.
- REDUCTIONS: `ProductCoin78 → ProductCoin77` (Mint86).

**Named sub-fields (not discharged).**

- `InterpOvershoot83` (Mint83, carried over): Mint48 engine
  across the `⌈δn⌉ + 1` overshoot. `HalfSelect86` /
  `SampleHalfSelect85` / `HalvingStep83` are all REFUTED,
  not open: the halving route's selector steps are closed
  off, not merely conditional.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-87 -Command "lake env lean -R .
  FrontierB3bMint87.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-87 EXIT=0`, 0 errors, 2 style
  warnings (`haveI` linter).
- Dependency oleans: built on demand with `-o` ascending
  from `FrontierB3bMint44` through `FrontierB3bMint86`
  (next to sources, then `FrontierB3bMint86.olean`
  copied to `.lake/build/lib/lean/`, which is where
  `lake env` resolves imports; per-source oleans removed
  after the build; sister files not edited; no `.olean`
  committed).
- `#print axioms` (10 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_87 REFUTES
  `HalfSelect86` (preset per-coin `(kOf, rOf)` alignment
  with the `x`-dependent bit `halfBit86`), hence
  `SampleHalfSelect85`: at the vacuous-band instance
  `n = 10`, `ε = 1 / exp 10` the two extreme inputs
  (`⊥¹⁰`, weight `0`; `⊤¹⁰`, weight `10`) have `Bset`s
  covering `> 15/16` shared coins, and one length-`≤ 6`
  on-interface preset window cannot contain both weights.
  The rule, gate, panel, accounting and conditional
  reading are discharged around it (mint_87, Mint86 by
  application); the halving route's selector steps
  (`HalvingStep83`, `SampleHalfSelect85`,
  `HalfSelect86`) are all refuted as stated. Remaining
  named residual: `InterpOvershoot83`.

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   `OffTopCap82`, `HalvingStep83`, `SampleHalfSelect85`
   and `HalfSelect86` are all refuted (not merely
   conditional) — at `n = 10` the margin `δ` alone exceeds
   `1`, the band is vacuous, and no single per-coin
   window statement (even with a decidable `Bset` escape
   hatch of bad fraction `≤ ε/8`) can hold: the two
   extreme inputs force a shared good coin whose preset
   window would need both weights `0` and `10`. The top
   pairs are handled by Mint82's top selector, the bottom
   by its dual, the whole-range jump-ahead split and the
   oversized `[0, n)` short-circuit are discharged
   (guard-pass closes in one jump; guard-fail
   short-circuits to the raw window), oracle dyadic halving
   with per-level degree/error accounting + termination is
   discharged, the two-half cover (sample-selected halves),
   the explicit midpoint-threshold selector rule, the
   full-cube selector gate of degree `≤ n`, both panel
   orientations, the chosen-half composed reading, and
   the `5ε/8` bad-fraction accounting are discharged.
   Named residual: `InterpOvershoot83` (Mint48 engine
   across the `⌈δn⌉ + 1` overshoot). The exact-cover coin
   map, both sampling tails, the fraction preservation,
   the composed gate in both panel orientations, the
   sampled-weight window transport, the interpolator
   reading on a positioned window, the union-bound
   reduction, degree/error budget threading, and the
   `10 ∣ n` removal are discharged around the remaining
   step. Covering route refuted (Mint42); exact
   `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
