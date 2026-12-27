# Loop frontierb3b_mint_90: `OneStep89` attempt (AW15 §3 one-step pointwise correctness at the explicit degree sequence) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_89
(`OneStep89` = `Mint72.OneStep72 Dfun89`). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise90`

`lean/FrontierB3bMint90.lean` (`FrontierB3bMint.Mint90`;
imports `FrontierB3bMint89, FrontierB3bMint73,
FrontierB3bMint78, FrontierB3bMint88, FrontierB3bMint54`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE ONE-STEP APPLICATION AT THE EXPLICIT SEQUENCE
  (`onestep_apply90`, `onestep_apply90_twice`): Mint72's
  per-step application (`onestep_apply72`,
  `onestep_apply72_twice`) specialized to `Dfun89` — the
  single step and the two-level `n → n/10 → n/100` threading
  (`ε/4`, then `(ε/4)/4`, degree tracked by `Dfun89` at each
  level), all by application.
- DEGREE/ERROR BUDGET THREADING (`degreeBudget90`,
  `degreeComposition90`, `geomTail90`, `oneStepError90`):
  the sharp `400·√(n·(L+30))` closed form (Mint89
  `degreeClosed89`); the composed-gate degree `2D + r`
  absorbing into `Dfun89 n ε` whenever the subfamily degree
  `D ≤ Dfun89 (n/10) (ε/4)` and the interpolation width
  `r ≤ D + ⌈√(n·(L+30))⌉` (by `Mint89.Dfun89_eq_ge` +
  omega) — the budget side of the one-step composition,
  reducing the degree clause to window-width sizing; the
  AW15 geometric tail (Mint46 `geom_series_bound`) and the
  one-step error arithmetic (Mint89/Mint73).
- BASE-CASE HANDLING (`baseFam90`): exact base families for
  `n < 10` from Mint88's unrestricted engine (Mint89
  `baseFam89` by application).
- THE POINTWISE READING (`goodPairRead90`,
  `selectorWindow90`): on every good pair (`n ≥ 10`,
  `¬BandBad75`) a positioned overshoot window exists and
  Mint88's unrestricted engine reads `thrBit` (Mint88
  `overshootGoodPair88`); on the selector band `A = 0`,
  `B = 1` the NEAR-composed gate reads the interpolator
  value exactly (Mint89 `perStepApplication89`). The exact
  interpolator and the selector panel — the two panels the
  composed correctness reads — are both discharged at the
  gate level.
- THE `10 ∣ n` REMOVAL, INTEGRATED (`sampling90`,
  `samplingConcentration_dvd90`): sampling concentration at
  `s = ⌈n/10⌉` for every `n ≥ 10` and its exact recovery of
  Mint46's statement at `10 ∣ n` (Mint89 by application).
- THE THREADING, MINT54 WIRING INCLUDED (`construction90`,
  `recursive90`, `sharp90`, `assemblyVia54_90`,
  `tildeVia54_90`, `synthesisVia54_90`, `sharpVia57_90`):
  all discharged pieces package into Mint72's
  `SharpProbabilisticConstruction72`, giving the recursive
  construction, the sharp AW15 `O(√(m ln 1/ε))` bound, and
  — via the Mint54 chain — Mint42's whole-cube assembly,
  Mint27's Tilde engine, and Mint32's corrected CAPP.

**Named sub-field (not discharged).** `ComposedPointwise90`
= Mint73's `ComposedPointwise73 Dfun89` — the pointwise
composed-gate correctness on the product coin space:
a balanced sample map `σOf` with bad fraction `≤ ε/4`,
a degree-`≤ Dfun89 n ε` family `P`, a subfamily-good set
`B` with bad fraction `≤ ε/4`, and `P r j = thrBit j x` on
the good coins `(¬SampleBad) ∩ B`. This is the irreducible
analytic core of `OneStep89` (sampling tail + NEAR window +
exact interpolation + error series threaded pointwise over
the whole cube); the union-bound bookkeeping
(`good_fraction73`) converting sampling-good + subfamily-good
into `≥ 1 − ε` good coins cannot be discharged in one loop.
The reduction `onestep90_of_composed90` (Mint73
`onestep73_of_composed73` by application) shows this single
composed-pointwise clause implies the full `OneStep90`
(= `Mint72.OneStep72 Dfun89`). The mint_70/80/83
exact-cap/exact-window refutations do not touch it:
those refute the *exact* per-coin window (`r ≤ n`), while
`ComposedPointwise90` permits the recursive approximate
family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-90 -Command "cd lean; lake env lean -R .
  FrontierB3bMint90.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-90 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint88.olean` and
  `FrontierB3bMint89.olean` built on demand (same wrapper,
  `lake env lean -o …`), copies in
  `lean/.lake/build/lib/lean/`, removed after the build;
  per-source `olean` not committed; sister files not edited;
  no `.olean` committed.
- `#print axioms` (14 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_90 attacks
  `OneStep89` pointwise at the explicit `Dfun89` and
  isolates the minimal remaining step as
  `ComposedPointwise90` (Mint73's `ComposedPointwise73
  Dfun89`). The one-step application threading, the
  degree/error budgets (composed degree `2D + r` absorbing
  into `Dfun89 n ε` under explicit width sizing), the
  base-case handling, the gate-level pointwise reading
  (good-pair interpolated reading + selector-band exact
  read), the `10 ∣ n` removal, and the Mint54/whole-cube
  wiring are all discharged around it. The whole chain
  (recursive → sharp → whole-cube assembly / Tilde /
  corrected CAPP) follows from that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise90` (= `Mint73.ComposedPointwise73
   Dfun89`) — the sole remaining field on the direct AW15
   route: the AW15 §3 one-step composed-family pointwise
   correctness (balanced sample map + subfamily-good set +
   exact reading, threaded over the whole cube) at the
   explicit degree sequence `Dfun89`. The one-step
   application, degree/error threading, base families,
   gate-level pointwise reading, `10 ∣ n` removal, and the
   Mint54/whole-cube wiring are all discharged around it
   (mint_90). All AW-side window/selector steps are closed
   or refuted as statements: `OffTopCap82`,
   `HalvingStep83`, `SampleHalfSelect85`/`HalfSelect86`
   refuted (mints 83/84/87); the Mint48 interpolator reads
   `thrBit` on any positioned window including the raw
   overshoot windows (mint_88). Covering route refuted
   (Mint42); exact `√`-budget / exact-window routes refuted
   (mints 70/80/83).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
