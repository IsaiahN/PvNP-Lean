# Loop frontierb3b_mint_101: `ComposedPointwise100` attempt (composed-pointwise fraction bound at `Dfun89`) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_100
(`ComposedPointwise100` = `Mint99.ComposedPointwise99` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint100's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise101`

`lean/FrontierB3bMint101.lean` (`FrontierB3bMint.Mint101`;
imports `FrontierB3bMint100, FrontierB3bMint91,
FrontierB3bMint90, FrontierB3bMint73, FrontierB3bMint65,
FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval101`, `perCoinComposedGoodPair101`):
  on the selector band `A = 0`, `B = 1` the NEAR-composed gate
  reads the interpolator value exactly (Mint100
  `perCoinSelectorEval100` by application); on every good pair
  (`n ≥ 10`, `¬BandBad75`) Mint100's `perCoinComposedGoodPair100`
  gives a positioned interpolator window reading `thrBit`, and
  composing with the selector band yields a gate of degree
  `≤ 2D + r` reading `thrBit` pointwise at the coin. These are
  the two panels the composed correctness reads, evaluated per
  coin.
- THE GOOD-FRACTION BOUND (`goodFractionBound101`,
  `unionBound101`, `samplingTail101`, `samplingTailUpper101`):
  two bad fractions `≤ a`, `≤ b` give a good fraction
  `≥ 1 − (a+b)` on `Fin Rr` coins (Mint100
  `goodFractionBound100`), the union bound for bad-coin
  fractions (Mint100 `unionBound100`), the sampling tail is
  `≤ ε/4` on the lower side (Mint100 `samplingTail100`) and on
  the upper side (Mint100 `samplingTailUpper100`). Together this
  is the union-bound bookkeeping converting sampling-good +
  subfamily-good into `≥ 1 − ε` good coins.
- THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption101`,
  `degreeBudget101`): the composed-gate degree `2D + r` absorbs
  into `Dfun89 n ε` whenever the subfamily degree
  `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width is
  sized `r ≤ D + ⌈√(n·(L+30))⌉` (Mint100
  `degreeAbsorption100`), and the sharp
  `400·√(n·(L+30))` budget (Mint100 `degreeBudget100`).
- THE COMPOSITION INTO `OneStep89`
  (`onestep101_of_composed101`): Mint100's
  `onestep100_of_composed100` by application — the single
  composed-pointwise clause implies the full `OneStep101`
  (= Mint100 `OneStep100` = `OneStep89`).
- BACKGROUND, CITED NOT RE-DERIVED (`tollOverflow101`): the
  singleton bond's toll exceeds `(n+1)^3` for `n ≥ 16`
  (Mint100 `tollOverflow100`, Mint61 `toll_overflow_singleton`) —
  the exact per-coin window route would overflow the polynomial
  budget, so the composed-pointwise bound must be approximate
  (recursive family), which `ComposedPointwise101` permits.
- THE THREADING (`construction101`, `recursive101`,
  `assemblyVia54_101`): all discharged pieces package into
  Mint72's `SharpProbabilisticConstruction72`, giving the
  recursive construction and — via the Mint54 chain —
  Mint42's whole-cube assembly.

**Named sub-field (not discharged).** `ComposedPointwise101`
= Mint100's `ComposedPointwise100` (= Mint99's
`ComposedPointwise99` = Mint73's `ComposedPointwise73 Dfun89`)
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
reduction `onestep101_of_composed101` shows this single
composed-pointwise clause implies the full `OneStep101`
(= `Mint72.OneStep72 Dfun89`). The mint_70/80/83 exact-cap /
exact-window refutations do not touch it: those refute the
*exact* per-coin window (`r ≤ n`), while
`ComposedPointwise101` permits the recursive approximate
family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-101 -Command "cd PvNP-Lean/lean; lake env lean -R .
  FrontierB3bMint101.lean"` (workdir repo root) —
  `BUILD-END owner=mint-101 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint100.olean` was missing;
  built in-repo only via the slot wrapper with
  `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint100.olean
  FrontierB3bMint100.lean` (EXIT=0, trio axioms); then
  `FrontierB3bMint101.olean` via `-o ...FrontierB3bMint101.olean`
  (EXIT=0, trio axioms). No `.olean` committed; sister files
  not edited.
- `#print axioms` (14 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_101 attacks
  `ComposedPointwise100` pointwise at the explicit `Dfun89`
  and isolates the minimal remaining step as
  `ComposedPointwise101` (Mint100's `ComposedPointwise100`,
  Mint99's `ComposedPointwise99`, Mint73's
  `ComposedPointwise73 Dfun89`). The per-coin
  composed evaluation (selector band + good-pair
  threading), the good-fraction union bound with the two-sided
  `ε/4` sampling tails, the degree absorption
  (`2D + r` into `Dfun89 n ε`) and budget, the composition
  into `OneStep89`, and the Mint54/whole-cube wiring are all
  discharged around it. The whole chain (recursive →
  sharp → whole-cube assembly / Tilde / corrected CAPP) follows
  from that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise101` (= `Mint100.ComposedPointwise100` =
   `Mint99.ComposedPointwise99` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: the AW15 §3 one-step
   composed-family pointwise correctness (balanced sample
   map + subfamily-good set + exact reading, threaded over
   the whole cube) at the explicit degree sequence
   `Dfun89`. The per-coin composed evaluation,
   good-fraction bound, degree absorption, composition into
   `OneStep89`, and Mint54/whole-cube wiring are all
   discharged around it (mint_101). All AW-side window/selector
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
