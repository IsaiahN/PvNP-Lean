# Loop frontierb3b_mint_105: `ComposedPointwise104` attempt (composed-pointwise fraction bound at `Dfun89`) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_104
(`ComposedPointwise104` = `Mint104.ComposedPointwise104` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint104's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise105`

`lean/FrontierB3bMint105.lean` (`FrontierB3bMint.Mint105`;
imports `FrontierB3bMint104, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE UNPACK (`composedUnpack105`, NEW in this mint): the named
  field made explicit — for every `n ≥ 10`, `0 < ε < 1/4`, the
  existential witness (`Rr > 0`, degree-`≤ Dfun89 n ε` family
  `P`, sample map `σOf`, uniform degree bound, per-`j, x`
  subfamily-good `B` with both `ε/4` fractions and the pointwise
  reading on `(¬SampleBad) ∩ B`). This is the minimal exact
  remaining step, stated as data around it.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval105`, `perCoinComposedGoodPair105`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint104
  `perCoinSelectorEval104` by application); on every good pair
  (`n ≥ 10`, `¬BandBad75`) Mint104's `perCoinComposedGoodPair104`
  gives a positioned interpolator window reading `thrBit`, and
  composing with the selector band yields a gate of degree
  `≤ 2D + r` reading `thrBit` pointwise at the coin.
- THE GOOD-FRACTION BOUND (`goodFractionBound105`,
  `unionBound105`, `goodFractionOnestep105`, `unionBadFraction105`,
  `samplingTail105`, `samplingTailUpper105`, `twoSideClosure105`):
  two bad fractions `≤ a`, `≤ b` give a good fraction
  `≥ 1 − (a+b)` on `Fin Rr` coins (Mint104
  `goodFractionBound104`), the union bound (Mint104
  `unionBound104`), the explicit `≥ 1 − ε` closure (Mint104
  `goodFractionOnestep104`), the complementary `≤ ε`
  bad-fraction closure (Mint104 `unionBadFraction104`), the
  sampling tails on both sides (Mint104 `samplingTail104`,
  `samplingTailUpper104`), and the two-sided closure (Mint104
  `twoSideClosure104`), all by application. NEW in this mint:
  `composedClosure105` conjoins the two-sided coin closure
  with the degree-absorption chain (good `≥ 1 − ε`, bad
  `≤ ε`, `2D + r ≤ Dfun89 n ε`, real `400·√(n·(L+30))`
  envelope) in one four-part discharged step — the full
  bookkeeping around the named field.
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption105`,
  `degreeBudget105`, `degreeAbsorptionChain105`,
  `perCoinEnvelopeChain105`): the composed-gate degree
  `2D + r` absorbs into `Dfun89 n ε` whenever the subfamily
  degree `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width
  is sized `r ≤ D + ⌈√(n·(L+30))⌉` (Mint104
  `degreeAbsorption104`), the sharp `400·√(n·(L+30))` budget
  (Mint104 `degreeBudget104`), the two-sided envelope
  (Mint104 `degreeAbsorptionChain104`), and the per-coin
  absorbed-gate threading (Mint104 `perCoinEnvelopeChain104`),
  all by application.
- THE COMPOSITION INTO `OneStep89`
  (`onestep105_of_composed105`): Mint104's
  `onestep104_of_composed104` by application — the single
  composed-pointwise clause implies the full `OneStep105`
  (= Mint104 `OneStep104` = `OneStep89`).
- BACKGROUND, CITED NOT RE-DERIVED (`tollOverflow105`): the
  singleton bond's toll exceeds `(n+1)^3` for `n ≥ 16`
  (Mint104 `tollOverflow104`, Mint61 `toll_overflow_singleton`) —
  the exact per-coin window route would overflow the polynomial
  budget, so the composed-pointwise bound must be approximate
  (recursive family), which `ComposedPointwise105` permits.
- THE THREADING (`construction105`, `recursive105`,
  `assemblyVia54_105`): all discharged pieces package into
  Mint72's `SharpProbabilisticConstruction72`, giving the
  recursive construction and — via the Mint54 chain —
  Mint42's whole-cube assembly.

**Named sub-field (not discharged).** `ComposedPointwise105`
= Mint104's `ComposedPointwise104` (= Mint104.ComposedPointwise104,
Mint73's `ComposedPointwise73 Dfun89`)
— the pointwise composed-gate correctness on the product coin
space: a balanced sample map `σOf` with bad fraction `≤ ε/4`,
a degree-`≤ Dfun89 n ε` family `P`, a subfamily-good set `B`
with bad fraction `≤ ε/4`, and `P r j = thrBit j x` on the good
coins `(¬SampleBad) ∩ B`. By `composedUnpack105` this is
exactly the explicit existential above. The gate-level
evaluation (selector + exact interpolation), the good-fraction
union bound, and the degree absorption are discharged above;
the existence of the balanced sample map, the degree-bounded
family, and the subfamily-good set with the pointwise reading
threaded over the whole cube is the irreducible analytic core.
The reduction `onestep105_of_composed105` shows this single
composed-pointwise clause implies the full `OneStep105`
(= `Mint72.OneStep72 Dfun89`). The mint_70/80/83 exact-cap /
exact-window refutations do not touch it: those refute the
*exact* per-coin window (`r ≤ n`), while
`ComposedPointwise105` permits the recursive approximate
family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-105 -Command "cd lean; lake env lean -R .
  FrontierB3bMint105.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-105 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint104.olean` was missing and
  was built in-repo via the wrapper
  (`lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint104.olean
  FrontierB3bMint104.lean`, `EXIT=0`); no `.olean` committed;
  sister files not edited.
- `#print axioms` (21 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_105 attacks
  `ComposedPointwise104` pointwise at the explicit `Dfun89`
  and isolates the minimal remaining step as
  `ComposedPointwise105` (Mint104's `ComposedPointwise104`,
  Mint73's `ComposedPointwise73 Dfun89`), now unpacked to its
  explicit existential by `composedUnpack105`. The per-coin
  composed evaluation (selector band + good-pair
  threading), the good-fraction union bound with the two-sided
  `ε/4` sampling tails, the explicit `≥ 1 − ε` closure, the
  complementary `≤ ε` bad-fraction closure, the two-sided
  closure, and the new four-part composed closure
  (`composedClosure105`: coin closure + degree absorption in
  one), the degree absorption (`2D + r` into `Dfun89 n ε`)
  and budget chained into the real `400·√(n·(L+30))` envelope
  with the per-coin absorbed-gate threading, the composition
  into `OneStep89`, and the Mint54/whole-cube wiring are all
  discharged around it. The whole chain (recursive → sharp →
  whole-cube assembly / Tilde / corrected CAPP) follows from
  that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise105` (= `Mint104.ComposedPointwise104` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: the AW15 §3 one-step
   composed-family pointwise correctness (balanced sample
   map + subfamily-good set + exact reading, threaded over
   the whole cube) at the explicit degree sequence
   `Dfun89`. The per-coin composed evaluation,
   good-fraction bound, degree absorption, two-sided closure,
   four-part composed closure, unpack, composition into
   `OneStep89`, and Mint54/whole-cube wiring are all
   discharged around it (mint_105). All AW-side window/selector
   steps are closed or refuted as statements:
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
