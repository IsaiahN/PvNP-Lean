# Loop frontierb3b_mint_110: `ComposedPointwise109` attempt (the irreducible analytic core) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_109
(`ComposedPointwise109` = `Mint109.ComposedPointwise109` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint109's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise110`

`lean/FrontierB3bMint110.lean` (`FrontierB3bMint.Mint110`;
imports `FrontierB3bMint109, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE UNPACK + PACK ROUNDTRIP (`composedUnpack110`,
  `composedPack110`, `unpackPackRoundtrip110`,
  `onestep110_of_unpack110`): the named field made explicit — for every
  `n ≥ 10`, `0 < ε < 1/4`, the existential witness (`Rr > 0`,
  degree-`≤ Dfun89 n ε` family `P`, sample map `σOf`,
  uniform degree bound, per-`j, x` subfamily-good `B` with
  both `ε/4` fractions and the pointwise reading on
  `(¬SampleBad) ∩ B`). The pack direction
  (`composedPack110` via Mint109 `composedPack109`)
  rebuilds `ComposedPointwise110` from the same explicit
  data, and the roundtrip (`unpackPackRoundtrip110`)
  closes the loop. `onestep110_of_unpack110` shows the
  unpacked data alone already implies `OneStep110`
  (repack → `onestep110_of_composed110`).
- BARE PACK-DATA SUFFICIENCY (`onestep110_of_packData110`):
  the explicit pack data itself (the existential, no named
  field assumed) already implies `OneStep110` directly —
  pack with `composedPack110`, then `onestep110_of_composed110`.
- BARE PACK-DATA → FULL CHAIN, NEW in this mint
  (`recursive110_of_packData110`, `construction110_of_packData110`,
  `assembly110_of_packData110`): the explicit pack data
  itself (no named field assumed) implies the recursive
  construction (`Mint46.AW15_RecursiveConstruction`), the
  sharp probabilistic construction
  (`Mint72.SharpProbabilisticConstruction72`), and Mint42
  whole-cube assembly directly — pack, then
  `onestep110_of_composed110`, then `recursive110` /
  `construction110` / `assemblyVia54_110`. This is the
  sharpest form of the Mint54-chain entry: the whole chain
  is exactly the existence of that data.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval110`, `perCoinComposedGoodPair110`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint109
  `perCoinSelectorEval109` by application); on every good pair
  Mint109's `perCoinComposedGoodPair109` gives a positioned
  interpolator window reading `thrBit`, degree `≤ 2D + r`.
- THE GOOD-FRACTION BOUND (`goodFractionBound110`,
  `unionBound110`, `goodFractionOnestep110`,
  `unionBadFraction110`, `samplingTail110`,
  `samplingTailUpper110`, `twoSideClosure110`,
  `composedClosure110`, `fullClosure110`): all by application
  to Mint109 — two bad fractions to `≥ 1 − ε` good fraction,
  `≤ ε` bad fraction, two `ε/4` sampling tails, four-part
  composed closure, six-part full closure (coin closure +
  degree absorption + envelope + budget + recursion).
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption110`,
  `degreeBudget110`, `degreeAbsorptionChain110`,
  `perCoinEnvelopeChain110`): all by application to Mint109 —
  `2D + r ≤ Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
  `r ≤ D + ⌈√(n·(L+30))⌉`, sharp `400·√(n·(L+30))` envelope.
- THE COMPOSITION INTO `OneStep89`
  (`onestep110_of_composed110`): Mint109's
  `onestep109_of_composed109` by application.
- BACKGROUND, CITED (`tollOverflow110`): singleton toll
  exceeds `(n+1)^3` for `n ≥ 16` (Mint109 `tollOverflow109`).
- THE THREADING (`construction110`, `recursive110`,
  `assemblyVia54_110`): Mint54 chain to Mint42 whole-cube
  assembly, by application to Mint109.

**Named sub-field (not discharged).** `ComposedPointwise110`
= Mint109's `ComposedPointwise109` (= Mint109.ComposedPointwise109,
Mint73's `ComposedPointwise73 Dfun89`)
— balanced sample map `σOf` (bad `≤ ε/4`), degree-`≤ Dfun89 n ε`
family `P`, subfamily-good `B` (bad `≤ ε/4`), `P r j = thrBit j x`
on `(¬SampleBad) ∩ B`. By `composedUnpack110` +
`composedPack110` + `unpackPackRoundtrip110` this is exactly the
explicit existential — no more, no less. The gate-level evaluation,
union bound, degree absorption are discharged; existence of the
balanced map/family/subfamily-good threading over the whole cube
is the irreducible analytic core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-110 -Command "cd lean; lake env lean -R .
  FrontierB3bMint110.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-110 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint109.olean` was missing and
  was built in-repo via the wrapper (`EXIT=0`, trio axioms);
  `FrontierB3bMint108.olean` was already present in
  `.lake/build/lib/lean`; no `.olean`
  committed; sister files not edited.
- `#print axioms` (29 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_110 attacks
  `ComposedPointwise109` pointwise at `Dfun89` and isolates the
  minimal remaining step as `ComposedPointwise110`
  (Mint109's `ComposedPointwise109`, Mint73's
  `ComposedPointwise73 Dfun89`), closed under an exact
  unpack/pack roundtrip (`composedUnpack110`,
  `composedPack110`, `unpackPackRoundtrip110`) with unpack data
  sufficient for `OneStep110` (`onestep110_of_unpack110`),
  bare pack data sufficient directly (`onestep110_of_packData110`)
  and — new in mint_110 — bare pack data sufficient for the
  full chain (`recursive110_of_packData110`,
  `construction110_of_packData110`, `assembly110_of_packData110`).
  Per-coin composed evaluation, good-fraction union bound with
  two-sided `ε/4` tails, `≥ 1 − ε` closure, `≤ ε` bad-fraction
  closure, two-sided/four-part/six-part closures, degree
  absorption into `Dfun89` with the `400·√(n·(L+30))` envelope,
  composition into `OneStep89`, and Mint54/whole-cube wiring are all
  discharged around it. The whole chain (recursive → sharp →
  whole-cube assembly / Tilde / corrected CAPP) follows from
  that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise110` (= `Mint109.ComposedPointwise109` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: AW15 §3 one-step
   composed-family pointwise correctness (balanced sample map
   + subfamily-good set + exact reading over the whole cube)
   at `Dfun89`. Per-coin evaluation, good-fraction bound,
   degree absorption, closures, unpack/pack roundtrip, bare
   pack-data sufficiency, bare pack-data → full chain,
   composition into `OneStep89`, and Mint54/whole-cube wiring
   discharged (mint_110).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
