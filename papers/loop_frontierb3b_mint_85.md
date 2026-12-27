# Loop frontierb3b_mint_85: `SampleHalfSelect84` attempt (repaired halving with Bset)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint84's named
residual `SampleHalfSelect84` (the repaired sample-selected
halving with the `Bset` escape hatch), as Mint78-shaped.
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `SampleHalfSelect85` (= Mint84 `SampleHalfSelect84`)

`lean/FrontierB3bMint85.lean` (`FrontierB3bMint.Mint85`; imports
`FrontierB3bMint84`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged / CLOSED.**

- THE BSET-QUOTIENTED HALVING (`twoHalfQuotient85`): on every
  good pair the raw sampled window (`sampleRawWindow85`,
  Mint84/Mint83 by application) is selected from the sampled
  weight alone, and `twoHalf85` (Mint84 `twoHalf84`) splits it
  into two sample-selected halves one containing `x`. Pairs
  that don't fit any half-window are shed into the bad
  complement `¬Bset` instead of breaking the claim
  (`sampleHalfSelect_eq85`: `SampleHalfSelect85` is
  definitionally Mint84's field, Mint78-shaped).
- THE COMPLEMENTARY FACE (`bsetFace85`, Mint78
  `weight_in_window78`): on good coins the sampled mean is in
  the open band, so the true weight satisfies
  `((sw/s) − δ)·n < w < ((sw/s) + δ)·n` — Mint78's band-good
  implication on the complementary face.
- BAD-FRACTION ACCOUNTING PER LEVEL: band `ε/2` + subfamily
  `ε/8` fold to `5ε/8 ≤ ε` (`bsetError85`, Mint78
  `band_error78`); union bound over band-bad ∪ Bset-bad
  (`bsetUnion85`, Mint78 `union_bound78`); good fraction
  `≥ 1 − 5ε/8` (`bsetGood85`, Mint78 `good_fraction78`); canonical
  band-bad `≤ ε/2` (`canonicalBand85`, Mint77 via Mint78).
- THE MINT83 ORACLE-HALVING INTERFACE (`oracleHalve85`,
  `oracleDegree85`, `oracleTerminate85`, `oversizedFirst85`):
  Mint83 by application. The oracle choice
  `k' = k ∨ k' = k + (r+1)/2` is exactly what the sample side
  cannot make — hence the repaired field.
- THE CONDITIONAL, CLOSED (`sampleHalfSelectRead85`,
  `positionedCorrect85`): conditional on the repaired field,
  a degree-`< (n+2)/2` interpolator reads `thrBit` on good
  `∧ Bset` coins (Mint84 `sampleHalfSelectRead84`) and the
  composed selector gate (`A = 0`, `B = 1`) reads `thrBit`
  (Mint78 `positioned_correct78`). Reductions: identity to
  Mint84's field (`sampleHalfSelect84_of_85`), `ProductCoin78 →
  ProductCoin77 → ProductCoin76 → OneStep72` (Mint78).

**Named sub-fields (not discharged).**

- `SampleHalfSelect85` (= `SampleHalfSelect84`): the Mint78-shaped
  per-coin halved windows plus the decidable `Bset` subfamily.
  The Bset-quotiented shape, the per-level fraction accounting,
  the oracle interface and the conditional reading are
  discharged/closed; the sample-side halved-window **selector
  construction** (selecting the half from the coin/sample
  without covering every good `x`) remains the exact residual.
- `InterpOvershoot83` (Mint83, carried over): Mint48 engine
  across the `⌈δn⌉ + 1` overshoot.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-85 -Command "cd lean; lake env lean -R .
  FrontierB3bMint85.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-85 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint84.olean` built on demand
  into `.lake/build/lib/lean/` (rebuilt Mint81–84 chain was
  present; Mint84 rebuilt explicitly, not committed). Sister
  files not built or edited; no `.olean` committed.
- `#print axioms` (19 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_85 carries
  `SampleHalfSelect84` as `SampleHalfSelect85` (definitionally
  equal): the Bset-quotiented shape, the per-level `ε/8`
  accounting (`ε/2` band + `ε/8` subfamily → good fraction
  `≥ 1 − 5ε/8`), the Mint83 oracle-halving interface, and the
  conditional reading (degree-`< (n+2)/2` interpolator +
  composed selector gate on good `∧ Bset` coins) are
  discharged/closed given the repaired field; the sample-side
  halved-window selector construction remains named, together
  with `InterpOvershoot83`. (`HalvingStep83`/`OffTopCap82`
  stay refuted; `AW15_InterpEngine` closed (mint_48),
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
  closed (mint_84/85). Covering route refuted (Mint42).)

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
   is discharged, and bad-fraction accounting (`ε/2` band +
   `ε/8` Bset subfamily → good fraction `≥ 1 − 5ε/8`) plus
   the conditional reading on good `∧ Bset` coins (degree-
   `< (n+2)/2` interpolator, composed selector gate) are
   closed given the repaired field. Named residuals:
   `SampleHalfSelect85` = `SampleHalfSelect84` (the sample-side
   halved-window selector construction: how to select the
   halved sub-window from the coin/sample without covering
   every good `x`) and `InterpOvershoot83` (Mint48 engine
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
