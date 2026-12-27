# Loop frontierb3b_mint_86: `SampleHalfSelect85` selector construction (rule + gate + panel)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint85's named
residual `SampleHalfSelect85` (the sample-side halved-window
selector construction, the last AW-side selector step).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `HalfSelect86` (= `SampleHalfSelect85` + explicit selector family)

`lean/FrontierB3bMint86.lean` (`FrontierB3bMint.Mint86`; imports
`FrontierB3bMint85`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged / CLOSED.**

- THE EXPLICIT RULE (`halfChoice86`, `thrBit_halfBit86`): for a
  positioned window `[k, k+r)` containing `weight x`, let
  `mid = k + (r+1)/2` and `bit = [mid ≤ weight x]`
  (`halfBit86`). Bit `0` ⇒ low half `[k, mid)` contains `x`;
  bit `1` ⇒ high half `[mid, k+r)` contains `x`. Both halves
  are sample-selected (Mint85 `twoHalfQuotient85`); the bit is
  the only `x`-dependent input. Chosen-half length
  `≤ (r+1)/2` with real degree bound `r' ≤ r/2 + 1`
  (`chosenHalf_len86`, Mint85 `oracleDegree85`).
- THE SELECTOR GATE (`halfSelectorGate86`, `selectorFamily86`):
  the bit is `thrBit mid x`, computed exactly on the whole
  cube by a `PolyF2Gate` of degree `≤ n` (Mint70
  `fullrange_interp70`). Per-coin families `SelOf` computing
  `thrBit (kOf r + (rOf r + 1)/2)` therefore always exist —
  the gate half of the selector construction is closed.
- THE PANEL, BOTH ORIENTATIONS (`halfPanelOrient1_86`,
  `halfPanelOrient2_86`, `composedDegree86`,
  `halfPanelChosen86`): orientation 1 (`A = 0`, `B = t`,
  `G = 1` — Mint78 `selector_mul_thr78`, where `B` may be
  `SelOf` with `t = thrBit mid x`) and orientation 2
  (`A = 0`, `B = 1`, `G = t` — Mint78 `selector_window78`),
  Mint74 `ComposedGate74` with `2D + r` degree composition,
  and the composed reading on the chosen half with
  interpolator degree `< (r+1)/2`.
- DEGREE/ERROR ACCOUNTING PRESERVED (`halfError86`,
  `halfUnion86`, `halfGood86`, Mint85 by application): band
  `ε/2` + subfamily `ε/8` → `5ε/8 ≤ ε`, union bound, good
  fraction `≥ 1 − 5ε/8`.
- THE CONDITIONAL, CLOSED (`halfSelectRead86`,
  `halfSelectComposed86`, Mint85 by application): conditional
  on `HalfSelect86`, a degree-`< (n+2)/2` interpolator (and
  the composed selector gate) reads `thrBit` on good
  `∧ Bset` coins. Reductions: `HalfSelect86 ↔
  SampleHalfSelect85` (`halfSelect_iff85`), `→ SampleHalfSelect84`,
  `ProductCoin78 → ProductCoin77` (Mint85).

**Named sub-fields (not discharged).**

- `HalfSelect86` (≡ `SampleHalfSelect85`): the preset
  per-coin halved windows `(kOf, rOf)` must be listed from
  the coin/sample alone, yet align with the `x`-dependent
  choice bit on `≥ 1 − ε/8` of the coins per `x` (`Bset`,
  bad fraction `≤ ε/8`). The rule, gate, panel,
  accounting and conditional reading are discharged; the
  preset-window alignment is the irreducible remaining
  coincidence — the exact residual of the halving route.
- `InterpOvershoot83` (Mint83, carried over): Mint48 engine
  across the `⌈δn⌉ + 1` overshoot.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-86 -Command "cd lean; lake env lean -R .
  FrontierB3bMint86.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-86 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint85.olean` built on demand
  with `-o` into `.lake/build/lib/lean/` (not committed);
  sister files not built or edited; no `.olean` committed.
- `#print axioms` (19 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_86 discharges the
  selector construction as a rule — midpoint-threshold choice
  bit (`halfBit86`) with low/high containment
  (`halfChoice86`), full-cube selector gate of degree `≤ n`
  (`halfSelectorGate86`), both Mint78 panel orientations
  with Mint74 `ComposedGate74` (`2D + r`), chosen-half
  composed reading at degree `< (r+1)/2`, `ε/8` accounting
  and the conditional reading through Mint85 — and names
  the unique remaining coincidence `HalfSelect86`
  (≡ `SampleHalfSelect85`): preset per-coin halved windows
  aligning with the `x`-dependent bit on `≥ 1 − ε/8` coins
  per `x`, together with `InterpOvershoot83`.
  (`HalvingStep83`/`OffTopCap82` stay refuted;
  `AW15_InterpEngine` closed (mint_48),
  `AW15_SamplingConcentration` closed for all `n` (mint_57),
  threading induction discharged (mint_57), one-step reductions
  discharged (mint_59), product encoding + selector panel +
  link reduction discharged (mint_63), sampled-window analytic
  tail discharged (mint_65), every reduction around the pointwise
  window link discharged (mint_66), window-filter restriction
  reductions + degree accounting discharged (mint_67),
  sampled-weight stability + conditional uniform upgrade
  discharged (mint_68), uniform gluing (degree `n`) discharged
  (mint_69), exact-route `√`-budget refuted (mint_70),
  probabilistic sharp form reduced to one named field (mint_71),
  one-step clause isolated with application + two-step threading
  discharged (mint_72), composed pointwise link isolated with
  sampling window discharged and union-bound reduction discharged
  (mint_73), composed gate exhibited with evaluation / degree /
  conditional correctness discharged (mint_74), both analytic
  tails discharged + interpolator reading discharged (mint_75),
  two-sided tails transferred (mint_76), exact-cover coin map
  discharged canonically (mint_77), composed-gate panel +
  sampled-weight window transport discharged (mint_78), sharp
  width budget + conditional per-pair sizing discharged, uniform
  per-coin sizing refuted (mint_79), both Mint79-named boundary
  repairs refuted as uniform sharp statements, per-pair
  positioning discharged as the corrected statement (mint_80),
  per-pair composed application + budget threading + `10 ∣ n`
  removal discharged, top-pair cap `HiCap81` refuted (mint_81),
  top/bottom selector handling discharged, off-top cap
  `OffTopCap82` refuted, jump-ahead + oversized-jump
  short-circuit + raw window + oracle halving discharged,
  halving residual `HalvingStep83` refuted as stated, sample-side
  halving accounting discharged, repaired halving conditional
  closed (mint_84/85), halved-window selector rule + gate +
  panel discharged, preset-window alignment named (mint_86).
  Covering route refuted (Mint42).)

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   `OffTopCap82` and `HalvingStep83` are refuted (not merely
   conditional) — at `n = 10` the margin `δ` alone exceeds
   `1`, the band is vacuous, and no single per-coin window
   statement can hold. The top pairs are handled by Mint82's
   top selector, the bottom by its dual, the whole-range
   jump-ahead split and the oversized `[0, n)` short-circuit
   are discharged (guard-pass closes in one jump; guard-fail
   short-circuits to the raw window), oracle dyadic halving
   with per-level degree/error accounting + termination is
   discharged, the two-half cover (sample-selected halves)
   is discharged, bad-fraction accounting (`ε/2` band +
   `ε/8` Bset subfamily → good fraction `≥ 1 − 5ε/8`) plus
   the conditional reading on good `∧ Bset` coins (degree-
   `< (n+2)/2` interpolator, composed selector gate) are
   closed given the repaired field, and the selector RULE
   itself is now explicit: midpoint-threshold bit
   (`halfBit86`), low/high containment (`halfChoice86`),
   full-cube selector gate of degree `≤ n`
   (`halfSelectorGate86`), both panel orientations with
   Mint74 `ComposedGate74`, chosen-half composed reading at
   degree `< (r+1)/2`. Named residuals: `HalfSelect86`
   ≡ `SampleHalfSelect85` (preset per-coin halved windows
   aligning with the `x`-dependent choice bit on
   `≥ 1 − ε/8` of the coins per `x` — the irreducible
   coincidence: the bit is `x`-dependent, the preset list
   is coin-alone) and `InterpOvershoot83` (Mint48 engine
   across the `⌈δn⌉ + 1` overshoot). The exact-cover coin
   map, both sampling tails, the fraction preservation, the
   composed gate in both panel orientations, the sampled-weight
   window transport, the interpolator reading on a positioned
   window, the union-bound reduction, degree/error budget
   threading, and the `10 ∣ n` removal are discharged around
   the remaining steps. Covering route refuted (Mint42);
   exact `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
