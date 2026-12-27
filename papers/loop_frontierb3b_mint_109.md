# Loop frontierb3b_mint_109: `ComposedPointwise108` attempt (the irreducible analytic core) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_108
(`ComposedPointwise108` = `Mint108.ComposedPointwise108` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint108's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise109`

`lean/FrontierB3bMint109.lean` (`FrontierB3bMint.Mint109`;
imports `FrontierB3bMint108, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE UNPACK + PACK ROUNDTRIP (`composedUnpack109`,
  `composedPack109`, `unpackPackRoundtrip109`,
  `onestep109_of_unpack109`): the named field made explicit — for every
  `n ≥ 10`, `0 < ε < 1/4`, the existential witness (`Rr > 0`,
  degree-`≤ Dfun89 n ε` family `P`, sample map `σOf`,
  uniform degree bound, per-`j, x` subfamily-good `B` with
  both `ε/4` fractions and the pointwise reading on
  `(¬SampleBad) ∩ B`). The pack direction
  (`composedPack109` via Mint108 `composedPack108`)
  rebuilds `ComposedPointwise109` from the same explicit
  data, and the roundtrip (`unpackPackRoundtrip109`)
  closes the loop. `onestep109_of_unpack109` shows the
  unpacked data alone already implies `OneStep109`
  (repack → `onestep109_of_composed109`).
- BARE PACK-DATA SUFFICIENCY (`onestep109_of_packData109`):
  the explicit pack data itself (the existential, no named
  field assumed) already implies `OneStep109` directly —
  pack with `composedPack109`, then `onestep109_of_composed109`.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval109`, `perCoinComposedGoodPair109`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint108
  `perCoinSelectorEval108` by application); on every good pair
  Mint108's `perCoinComposedGoodPair108` gives a positioned
  interpolator window reading `thrBit`, degree `≤ 2D + r`.
- THE GOOD-FRACTION BOUND (`goodFractionBound109`,
  `unionBound109`, `goodFractionOnestep109`,
  `unionBadFraction109`, `samplingTail109`,
  `samplingTailUpper109`, `twoSideClosure109`,
  `composedClosure109`, `fullClosure109`): all by application
  to Mint108 — two bad fractions to `≥ 1 − ε` good fraction,
  `≤ ε` bad fraction, two `ε/4` sampling tails, four-part
  composed closure, six-part full closure (coin closure +
  degree absorption + envelope + budget + recursion).
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption109`,
  `degreeBudget109`, `degreeAbsorptionChain109`,
  `perCoinEnvelopeChain109`): all by application to Mint108 —
  `2D + r ≤ Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
  `r ≤ D + ⌈√(n·(L+30))⌉`, sharp `400·√(n·(L+30))` envelope.
- THE COMPOSITION INTO `OneStep89`
  (`onestep109_of_composed109`): Mint108's
  `onestep108_of_composed108` by application.
- BACKGROUND, CITED (`tollOverflow109`): singleton toll
  exceeds `(n+1)^3` for `n ≥ 16` (Mint108 `tollOverflow108`).
- THE THREADING (`construction109`, `recursive109`,
  `assemblyVia54_109`): Mint54 chain to Mint42 whole-cube
  assembly, by application to Mint108.

**Named sub-field (not discharged).** `ComposedPointwise109`
= Mint108's `ComposedPointwise108` (= Mint108.ComposedPointwise108,
Mint73's `ComposedPointwise73 Dfun89`)
— balanced sample map `σOf` (bad `≤ ε/4`), degree-`≤ Dfun89 n ε`
family `P`, subfamily-good `B` (bad `≤ ε/4`), `P r j = thrBit j x`
on `(¬SampleBad) ∩ B`. By `composedUnpack109` +
`composedPack109` + `unpackPackRoundtrip109` this is exactly the
explicit existential — no more, no less. The gate-level evaluation,
union bound, degree absorption are discharged; existence of the
balanced map/family/subfamily-good threading over the whole cube
is the irreducible analytic core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-109 -Command "cd lean; lake env lean -R .
  FrontierB3bMint109.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-109 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint108.olean` was missing and
  was built in-repo via the wrapper (`EXIT=0`); no `.olean`
  committed; sister files not edited.
- `#print axioms` (26 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_109 attacks
  `ComposedPointwise108` pointwise at `Dfun89` and isolates the
  minimal remaining step as `ComposedPointwise109`
  (Mint108's `ComposedPointwise108`, Mint73's
  `ComposedPointwise73 Dfun89`), closed under an exact
  unpack/pack roundtrip (`composedUnpack109`,
  `composedPack109`, `unpackPackRoundtrip109`) with unpack data
  sufficient for `OneStep109` (`onestep109_of_unpack109`) and
  bare pack data sufficient directly (`onestep109_of_packData109`).
  Per-coin composed evaluation, good-fraction union bound with
  two-sided `ε/4` tails, `≥ 1 − ε` closure, `≤ ε` bad-fraction
  closure, two-sided/four-part/six-part closures, degree
  absorption into `Dfun89` with the `400·√(n·(L+30))` envelope,
  composition into `OneStep89`, Mint54/whole-cube wiring are all
  discharged around it. The whole chain (recursive → sharp →
  whole-cube assembly / Tilde / corrected CAPP) follows from
  that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise109` (= `Mint108.ComposedPointwise108` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: AW15 §3 one-step
   composed-family pointwise correctness (balanced sample map
   + subfamily-good set + exact reading over the whole cube)
   at `Dfun89`. Per-coin evaluation, good-fraction bound,
   degree absorption, closures, unpack/pack roundtrip, bare
   pack-data sufficiency, composition into `OneStep89`, and
   Mint54/whole-cube wiring discharged (mint_109).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
