# Loop frontierb3b_mint_106: `ComposedPointwise105` attempt (composed-pointwise fraction bound at `Dfun89`) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_105
(`ComposedPointwise105` = `Mint105.ComposedPointwise105` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint105's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise106`

`lean/FrontierB3bMint106.lean` (`FrontierB3bMint.Mint106`;
imports `FrontierB3bMint105, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE UNPACK + PACK ROUNDTRIP (`composedUnpack106`,
  `composedPack106`, `unpackPackRoundtrip106`):
  the named field made explicit — for every `n ≥ 10`,
  `0 < ε < 1/4`, the existential witness (`Rr > 0`,
  degree-`≤ Dfun89 n ε` family `P`, sample map `σOf`,
  uniform degree bound, per-`j, x` subfamily-good `B` with
  both `ε/4` fractions and the pointwise reading on
  `(¬SampleBad) ∩ B`). NEW in this mint: the pack direction
  (`composedPack106`) rebuilds `ComposedPointwise106` from the
  same explicit data, and the roundtrip
  (`unpackPackRoundtrip106`) closes the loop. The minimal
  exact remaining step is thus identified with the pack-data
  existential: the analytic core is precisely that data's
  existence.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval106`, `perCoinComposedGoodPair106`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint105
  `perCoinSelectorEval105` by application); on every good pair
  (`n ≥ 10`, `¬BandBad75`) Mint105's `perCoinComposedGoodPair105`
  gives a positioned interpolator window reading `thrBit`, and
  composing with the selector band yields a gate of degree
  `≤ 2D + r` reading `thrBit` pointwise at the coin.
- THE GOOD-FRACTION BOUND (`goodFractionBound106`,
  `unionBound106`, `goodFractionOnestep106`,
  `unionBadFraction106`, `samplingTail106`,
  `samplingTailUpper106`, `twoSideClosure106`,
  `composedClosure106`): two bad fractions `≤ a`, `≤ b` give
  a good fraction `≥ 1 − (a+b)` on `Fin Rr` coins (Mint105
  `goodFractionBound105`), the union bound (Mint105
  `unionBound105`), the explicit `≥ 1 − ε` closure (Mint105
  `goodFractionOnestep105`), the complementary `≤ ε`
  bad-fraction closure (Mint105 `unionBadFraction105`), the
  sampling tails on both sides (Mint105 `samplingTail105`,
  `samplingTailUpper105`), the two-sided closure (Mint105
  `twoSideClosure105`), and the four-part composed closure
  (Mint105 `composedClosure105`), all by application. NEW in
  this mint: `fullClosure106` extends the four-part closure
  with the `Dfun89` budget conjunct — coin closure + degree
  absorption + envelope + budget in one five-part discharged
  step.
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption106`,
  `degreeBudget106`, `degreeAbsorptionChain106`,
  `perCoinEnvelopeChain106`): the composed-gate degree
  `2D + r` absorbs into `Dfun89 n ε` whenever the subfamily
  degree `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width
  is sized `r ≤ D + ⌈√(n·(L+30))⌉` (Mint105
  `degreeAbsorption105`), the sharp `400·√(n·(L+30))` budget
  (Mint105 `degreeBudget105`), the two-sided envelope
  (Mint105 `degreeAbsorptionChain105`), and the per-coin
  absorbed-gate threading (Mint105 `perCoinEnvelopeChain105`),
  all by application.
- THE COMPOSITION INTO `OneStep89`
  (`onestep106_of_composed106`): Mint105's
  `onestep105_of_composed105` by application — the single
  composed-pointwise clause implies the full `OneStep106`
  (= Mint105 `OneStep105` = `OneStep89`).
- BACKGROUND, CITED NOT RE-DERIVED (`tollOverflow106`): the
  singleton bond's toll exceeds `(n+1)^3` for `n ≥ 16`
  (Mint105 `tollOverflow105`, Mint61 `toll_overflow_singleton`) —
  the exact per-coin window route would overflow the polynomial
  budget, so the composed-pointwise bound must be approximate
  (recursive family), which `ComposedPointwise106` permits.
- THE THREADING (`construction106`, `recursive106`,
  `assemblyVia54_106`): all discharged pieces package into
  Mint72's `SharpProbabilisticConstruction72`, giving the
  recursive construction and — via the Mint54 chain —
  Mint42's whole-cube assembly.

**Named sub-field (not discharged).** `ComposedPointwise106`
= Mint105's `ComposedPointwise105` (= Mint105.ComposedPointwise105,
Mint73's `ComposedPointwise73 Dfun89`)
— the pointwise composed-gate correctness on the product coin
space: a balanced sample map `σOf` with bad fraction `≤ ε/4`,
a degree-`≤ Dfun89 n ε` family `P`, a subfamily-good set `B`
with bad fraction `≤ ε/4`, and `P r j = thrBit j x` on the good
coins `(¬SampleBad) ∩ B`. By `composedUnpack106` +
`composedPack106` + `unpackPackRoundtrip106` this is exactly
the explicit existential above — no more, no less. The
gate-level evaluation (selector + exact interpolation), the
good-fraction union bound, and the degree absorption are
discharged above; the existence of the balanced sample map,
the degree-bounded family, and the subfamily-good set with
the pointwise reading threaded over the whole cube is the
irreducible analytic core. The reduction
`onestep106_of_composed106` shows this single
composed-pointwise clause implies the full `OneStep106`
(= `Mint72.OneStep72 Dfun89`). The mint_70/80/83 exact-cap /
exact-window refutations do not touch it: those refute the
*exact* per-coin window (`r ≤ n`), while
`ComposedPointwise106` permits the recursive approximate
family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-106 -Command "cd lean; lake env lean -R .
  FrontierB3bMint106.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-106 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint105.olean` was missing and
  was built in-repo via the wrapper
  (`lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint105.olean
  FrontierB3bMint105.lean`, `EXIT=0`); no `.olean` committed;
  sister files not edited.
- `#print axioms` (24 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_106 attacks
  `ComposedPointwise105` pointwise at the explicit `Dfun89`
  and isolates the minimal remaining step as
  `ComposedPointwise106` (Mint105's `ComposedPointwise105`,
  Mint73's `ComposedPointwise73 Dfun89`), now closed under an
  exact unpack/pack roundtrip (`composedUnpack106`,
  `composedPack106`, `unpackPackRoundtrip106`). The per-coin
  composed evaluation (selector band + good-pair
  threading), the good-fraction union bound with the two-sided
  `ε/4` sampling tails, the explicit `≥ 1 − ε` closure, the
  complementary `≤ ε` bad-fraction closure, the two-sided
  closure, the four-part composed closure, and the new
  five-part full closure (`fullClosure106`: coin closure +
  degree absorption + envelope + budget in one), the degree
  absorption (`2D + r` into `Dfun89 n ε`) and budget chained
  into the real `400·√(n·(L+30))` envelope with the per-coin
  absorbed-gate threading, the composition into `OneStep89`,
  and the Mint54/whole-cube wiring are all discharged around
  it. The whole chain (recursive → sharp → whole-cube
  assembly / Tilde / corrected CAPP) follows from that single
  field.

## Tier B open-field list (updated)

1. `ComposedPointwise106` (= `Mint105.ComposedPointwise105` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: the AW15 §3 one-step
   composed-family pointwise correctness (balanced sample
   map + subfamily-good set + exact reading, threaded over
   the whole cube) at the explicit degree sequence
   `Dfun89`. The per-coin composed evaluation,
   good-fraction bound, degree absorption, two-sided closure,
   four-part composed closure, five-part full closure, unpack/pack
   roundtrip, composition into `OneStep89`, and Mint54/whole-cube
   wiring are all discharged around it (mint_106). All AW-side
   window/selector steps are closed or refuted as statements:
   `OffTopCap82`, `HalvingStep83`,
   `SampleHalfSelect85`/`HalfSelect86` refuted (mints
   83/84/87); the Mint48 interpolator reads `thrBit` on any
   positioned window including the raw overshoot windows
   (mint_88). Covering route refuted (Mint42); exact
   `√`-budget / exact-window routes refuted (mints 70/80/83).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
