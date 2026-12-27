# Loop frontierb3b_mint_95: `ComposedPointwise94` attempt (composed-pointwise fraction bound at `Dfun89`) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_94
(`ComposedPointwise94` = `Mint93.ComposedPointwise93` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint94's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise95`

`lean/FrontierB3bMint95.lean` (`FrontierB3bMint.Mint95`;
imports `FrontierB3bMint94, FrontierB3bMint91,
FrontierB3bMint90, FrontierB3bMint73, FrontierB3bMint65,
FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval95`, `perCoinComposedGoodPair95`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint94
  `perCoinSelectorEval94` by application); on every good pair
  (`n ≥ 10`, `¬BandBad75`) Mint94's `perCoinComposedGoodPair94`
  gives a positioned interpolator window reading `thrBit`, and
  composing with the selector band yields a gate of degree
  `≤ 2D + r` reading `thrBit` pointwise at the coin. These are
  the two panels the composed correctness reads, evaluated per
  coin.
- THE GOOD-FRACTION BOUND (`goodFractionBound95`,
  `unionBound95`, `samplingTail95`, `samplingTailUpper95`):
  two bad fractions `≤ a`, `≤ b` give a good fraction
  `≥ 1 − (a+b)` on `Fin Rr` coins (Mint94
  `goodFractionBound94`), the union bound for bad-coin
  fractions (Mint94 `unionBound94`), the sampling tail is
  `≤ ε/4` on the lower side (Mint94 `samplingTail94`) and on
  the upper side (Mint94 `samplingTailUpper94`). Together this
  is the union-bound bookkeeping converting sampling-good +
  subfamily-good into `≥ 1 − ε` good coins.
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption95`,
  `degreeBudget95`): the composed-gate degree `2D + r` absorbs
  into `Dfun89 n ε` whenever the subfamily degree
  `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width is
  sized `r ≤ D + ⌈√(n·(L+30))⌉` (Mint94
  `degreeAbsorption94`), and the sharp
  `400·√(n·(L+30))` budget (Mint94 `degreeBudget94`).
- THE COMPOSITION INTO `OneStep89`
  (`onestep95_of_composed95`): Mint94's
  `onestep94_of_composed94` by application — the single
  composed-pointwise clause implies the full `OneStep95`
  (= Mint94 `OneStep94` = `OneStep89`).
- BACKGROUND, CITED NOT RE-DERIVED (`tollOverflow95`): the
  singleton bond's toll exceeds `(n+1)^3` for `n ≥ 16`
  (Mint94 `tollOverflow94`, Mint61 `toll_overflow_singleton`) —
  the exact per-coin window route would overflow the polynomial
  budget, so the composed-pointwise bound must be approximate
  (recursive family), which `ComposedPointwise95` permits.
- THE THREADING (`construction95`, `recursive95`,
  `assemblyVia54_95`): all discharged pieces package into
  Mint72's `SharpProbabilisticConstruction72`, giving the
  recursive construction and — via the Mint54 chain —
  Mint42's whole-cube assembly.

**Named sub-field (not discharged).** `ComposedPointwise95`
= Mint94's `ComposedPointwise94` (= Mint93's
`ComposedPointwise93` = Mint73's `ComposedPointwise73 Dfun89`)
— the pointwise composed-gate correctness on the product coin
space: a balanced sample map `σOf` with bad fraction `≤ ε/4`,
a degree-`≤ Dfun89 n ε` family `P`, a subfamily-good set `B`
with bad fraction `≤ ε/4`, and `P r j = thrBit j x` on the good
coins `(¬SampleBad) ∩ B`. The gate-level evaluation (selector +
exact interpolation), the good-fraction union bound, and the
degree absorption are discharged above; the existence of the
balanced sample map, the degree-bounded family, and the
subfamily-good set with the pointwise reading threaded over
the whole cube is the irreducible analytic core. The
reduction `onestep95_of_composed95` shows this single
composed-pointwise clause implies the full `OneStep95`
(= `Mint72.OneStep72 Dfun89`). The mint_70/80/83 exact-cap /
exact-window refutations do not touch it: those refute the
*exact* per-coin window (`r ≤ n`), while
`ComposedPointwise95` permits the recursive approximate
family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-95 -Command "cd lean; lake env lean -R .
  FrontierB3bMint95.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-95 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint94.olean` built on demand
  (same wrapper, `lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint94.olean
  FrontierB3bMint94.lean`), copies in
  `lean/.lake/build/lib/lean/`; per-source `olean` not
  committed; sister files not edited; no `.olean` committed.
- `#print axioms` (14 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_95 attacks
  `ComposedPointwise94` pointwise at the explicit `Dfun89`
  and isolates the minimal remaining step as
  `ComposedPointwise95` (Mint94's `ComposedPointwise94`,
  Mint93's `ComposedPointwise93`, Mint73's
  `ComposedPointwise73 Dfun89`). The per-coin
  composed evaluation (selector band + good-pair
  threading), the good-fraction union bound with the two-sided
  `ε/4` sampling tails, the degree absorption
  (`2D + r` into `Dfun89 n ε`) and budget, the composition
  into `OneStep89`, and the Mint54/whole-cube wiring are all
  discharged around it. The whole chain (recursive → sharp
  → whole-cube assembly / Tilde / corrected CAPP) follows
  from that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise95` (= `Mint94.ComposedPointwise94` =
   `Mint93.ComposedPointwise93` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: the AW15 §3 one-step
   composed-family pointwise correctness (balanced sample
   map + subfamily-good set + exact reading, threaded over
   the whole cube) at the explicit degree sequence
   `Dfun89`. The per-coin composed evaluation,
   good-fraction bound, degree absorption, composition into
   `OneStep89`, and Mint54/whole-cube wiring are all
   discharged around it (mint_95). All AW-side window/selector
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
