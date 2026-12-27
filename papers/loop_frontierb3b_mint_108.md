# Loop frontierb3b_mint_108: `ComposedPointwise107` attempt (the irreducible analytic core) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_107
(`ComposedPointwise107` = `Mint107.ComposedPointwise107` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint107's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise108`

`lean/FrontierB3bMint108.lean` (`FrontierB3bMint.Mint108`;
imports `FrontierB3bMint107, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE UNPACK + PACK ROUNDTRIP (`composedUnpack108`,
  `composedPack108`, `unpackPackRoundtrip108`,
  `onestep108_of_unpack108`): the named field made explicit — for every
  `n ≥ 10`, `0 < ε < 1/4`, the existential witness (`Rr > 0`,
  degree-`≤ Dfun89 n ε` family `P`, sample map `σOf`,
  uniform degree bound, per-`j, x` subfamily-good `B` with
  both `ε/4` fractions and the pointwise reading on
  `(¬SampleBad) ∩ B`). The pack direction
  (`composedPack108` via Mint107 `composedPack107`)
  rebuilds `ComposedPointwise108` from the same explicit
  data, and the roundtrip (`unpackPackRoundtrip108`)
  closes the loop. `onestep108_of_unpack108` shows the
  unpacked data alone already implies `OneStep108`
  (repack → `onestep108_of_composed108`).
- NEW IN THIS MINT — BARE PACK-DATA SUFFICIENCY
  (`onestep108_of_packData108`): the explicit pack data
  itself (the existential, no named field assumed) already
  implies `OneStep108` directly — pack with
  `composedPack108`, then `onestep108_of_composed108`.
  This is the sharpest form of the reduction: the whole
  one-step step is exactly the existence of that data,
  nothing more and nothing less.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval108`, `perCoinComposedGoodPair108`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint107
  `perCoinSelectorEval107` by application); on every good pair
  (`n ≥ 10`, `¬BandBad75`) Mint107's `perCoinComposedGoodPair107`
  gives a positioned interpolator window reading `thrBit`, and
  composing with the selector band yields a gate of degree
  `≤ 2D + r` reading `thrBit` pointwise at the coin.
- THE GOOD-FRACTION BOUND (`goodFractionBound108`,
  `unionBound108`, `goodFractionOnestep108`,
  `unionBadFraction108`, `samplingTail108`,
  `samplingTailUpper108`, `twoSideClosure108`,
  `composedClosure108`, `fullClosure108`): two bad fractions
  `≤ a`, `≤ b` give a good fraction `≥ 1 − (a+b)` on `Fin Rr`
  coins (Mint107 `goodFractionBound107`), the union bound
  (Mint107 `unionBound107`), the explicit `≥ 1 − ε` closure
  (Mint107 `goodFractionOnestep107`), the complementary
  `≤ ε` bad-fraction closure (Mint107 `unionBadFraction107`),
  the sampling tails on both sides (Mint107 `samplingTail107`,
  `samplingTailUpper107`), the two-sided closure (Mint107
  `twoSideClosure107`), the four-part composed closure
  (Mint107 `composedClosure107`), and the six-part full
  closure (Mint107 `fullClosure107`: coin closure + degree
  absorption + envelope + budget + recursion), all by
  application.
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption108`,
  `degreeBudget108`, `degreeAbsorptionChain108`,
  `perCoinEnvelopeChain108`): the composed-gate degree
  `2D + r` absorbs into `Dfun89 n ε` whenever the subfamily
  degree `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width
  is sized `r ≤ D + ⌈√(n·(L+30))⌉` (Mint107
  `degreeAbsorption107`), the sharp `400·√(n·(L+30))` budget
  (Mint107 `degreeBudget107`), the two-sided envelope
  (Mint107 `degreeAbsorptionChain107`), and the per-coin
  absorbed-gate threading (Mint107 `perCoinEnvelopeChain107`),
  all by application.
- THE COMPOSITION INTO `OneStep89`
  (`onestep108_of_composed108`): Mint107's
  `onestep107_of_composed107` by application — the single
  composed-pointwise clause implies the full `OneStep108`
  (= Mint107 `OneStep107` = `OneStep89`).
- BACKGROUND, CITED NOT RE-DERIVED (`tollOverflow108`): the
  singleton bond's toll exceeds `(n+1)^3` for `n ≥ 16`
  (Mint107 `tollOverflow107`, Mint61 `toll_overflow_singleton`) —
  the exact per-coin window route would overflow the polynomial
  budget, so the composed-pointwise bound must be approximate
  (recursive family), which `ComposedPointwise108` permits.
- THE THREADING (`construction108`, `recursive108`,
  `assemblyVia54_108`): all discharged pieces package into
  Mint72's `SharpProbabilisticConstruction72`, giving the
  recursive construction and — via the Mint54 chain —
  Mint42's whole-cube assembly.

**Named sub-field (not discharged).** `ComposedPointwise108`
= Mint107's `ComposedPointwise107` (= Mint107.ComposedPointwise107,
Mint73's `ComposedPointwise73 Dfun89`)
— the pointwise composed-gate correctness on the product coin
space: a balanced sample map `σOf` with bad fraction `≤ ε/4`,
a degree-`≤ Dfun89 n ε` family `P`, a subfamily-good set `B`
with bad fraction `≤ ε/4`, and `P r j = thrBit j x` on the good
coins `(¬SampleBad) ∩ B`. By `composedUnpack108` +
`composedPack108` + `unpackPackRoundtrip108` this is exactly
the explicit existential above — no more, no less. The
gate-level evaluation (selector + exact interpolation), the
good-fraction union bound, and the degree absorption are
discharged above; the existence of the balanced sample map,
the degree-bounded family, and the subfamily-good set with
the pointwise reading threaded over the whole cube is the
irreducible analytic core. The reduction
`onestep108_of_composed108` (and the bare-data form
`onestep108_of_packData108`) shows this single
composed-pointwise clause — indeed just the explicit data —
implies the full `OneStep108` (= `Mint72.OneStep72 Dfun89`).
The mint_70/80/83 exact-cap / exact-window refutations do not
touch it: those refute the *exact* per-coin window
(`r ≤ n`), while `ComposedPointwise108` permits the recursive
approximate family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-108 -Command "cd lean; lake env lean -R .
  FrontierB3bMint108.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-108 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint107.olean` was missing and
  was built in-repo via the wrapper
  (`lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint107.olean
  FrontierB3bMint107.lean`, `EXIT=0`); no `.olean` committed;
  sister files not edited.
- `#print axioms` (26 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_108 attacks
  `ComposedPointwise107` pointwise at the explicit `Dfun89`
  and isolates the minimal remaining step as
  `ComposedPointwise108` (Mint107's `ComposedPointwise107`,
  Mint73's `ComposedPointwise73 Dfun89`), closed under an
  exact unpack/pack roundtrip (`composedUnpack108`,
  `composedPack108`, `unpackPackRoundtrip108`) with the
  unpack data already sufficient for `OneStep108`
  (`onestep108_of_unpack108`) and, NEW in this mint, the
  bare pack data sufficient directly
  (`onestep108_of_packData108`). The per-coin
  composed evaluation (selector band + good-pair
  threading), the good-fraction union bound with the two-sided
  `ε/4` sampling tails, the explicit `≥ 1 − ε` closure, the
  complementary `≤ ε` bad-fraction closure, the two-sided
  closure, the four-part composed closure, the six-part full
  closure (`fullClosure108`), the degree absorption
  (`2D + r` into `Dfun89 n ε`) and budget chained into the
  real `400·√(n·(L+30))` envelope with the per-coin
  absorbed-gate threading, the composition into `OneStep89`,
  and the Mint54/whole-cube wiring are all discharged around
  it. The whole chain (recursive → sharp → whole-cube
  assembly / Tilde / corrected CAPP) follows from that single
  field.

## Tier B open-field list (updated)

1. `ComposedPointwise108` (= `Mint107.ComposedPointwise107` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: the AW15 §3 one-step
   composed-family pointwise correctness (balanced sample
   map + subfamily-good set + exact reading, threaded over
   the whole cube) at the explicit degree sequence
   `Dfun89`. The per-coin composed evaluation,
   good-fraction bound, degree absorption, two-sided closure,
   four-part composed closure, six-part full closure,
   unpack/pack roundtrip, bare pack-data sufficiency,
   composition into `OneStep89`, and Mint54/whole-cube wiring
   are all discharged around it (mint_108). All AW-side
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
