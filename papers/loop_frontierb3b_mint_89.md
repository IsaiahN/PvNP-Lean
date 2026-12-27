# Loop frontierb3b_mint_89: `AW15_RecursiveConstruction` attempt (Mint57-threaded recursive/sharp whole-cube assembly) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the remaining Tier B gap after mint_88 closed
the AW-side window/selector residuals (`InterpOvershoot83`
discharged). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `OneStep89`

`lean/FrontierB3bMint89.lean` (`FrontierB3bMint.Mint89`;
imports `FrontierB3bMint88, FrontierB3bMint57, FrontierB3bMint72,
FrontierB3bMint73, FrontierB3bMint54, FrontierB3bMint46`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE EXPLICIT DEGREE SEQUENCE (`Dfun89`, `hrec89`,
  `hbase89`, `degreeClosed89`): the Mint57 core's degree
  sequence is now constructed outright by well-founded
  recursion on `n` — `Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) +
  ⌈√(n·(ln(1/ε)+30))⌉` for `n ≥ 10`, else `n`. It satisfies
  the Mint46 recurrence with `C = 2` (by its defining
  equation; the ceiling is absorbed since
  `√(n·(L+30)) ≥ 1` for `n ≥ 10`), the base bound
  (`√(n·(L+30)) ≥ 5` for `1 ≤ n < 10`), and hence the closed
  form `Dfun89 n ε ≤ (200·2)·√(n·(L+30))` via Mint57's
  `degree_closed_form57`.
- THE BASE FAMILIES (`baseFam89`): for `n < 10`, Mint88's
  unrestricted engine (`interpUnrestricted88`) over the full
  window `(0, n+1)` gives, for every threshold `j`, a gate of
  degree `< n+1` (hence `≤ n = Dfun89 n ε`) reading
  `thrBit j` exactly on every `x`, shared across all `j`
  with `Rr = 1`.
- THE PER-STEP APPLICATION LEMMA (`perStepApplication89`,
  `perStepInterpolated89`): the NEAR selector composed with
  an exact interpolator has degree `≤ 2D + r` and, on the
  selector-band inputs `A = 0`, `B = 1`, reads the
  interpolator value exactly (Mint57 `nearCompDegree57` +
  Mint78 `selector_window78`), fed with Mint88's unrestricted
  interpolator.
- DEGREE/ERROR BUDGET THREADING (`degreeThread89`,
  `errorThread89`, `oneStepError89`): `degree_closed_form57`
  by application; the geometric error tail `< ε` at
  `δ = ε/2` (Mint46 `symmetric_tail_absorb`); the one-step
  arithmetic `ε/4 + ε/4 ≤ ε`.
- THE `10 ∣ n` REMOVAL, INTEGRATED (`sampling89`,
  `samplingConcentration_dvd89`): sampling concentration at
  `s = ⌈n/10⌉` for every `n ≥ 10` (Mint57
  `sampling57_all_n`), and its exact recovery of Mint46's
  sampling statement at `10 ∣ n` (`sampling57_recovers_dvd`).
- THE THREADING, MINT54 WIRING INCLUDED (`construction89`,
  `recursive89`, `sharp89`, `assemblyVia54_89`,
  `tildeVia54_89`, `synthesisVia54_89`, `sharpVia57_89`):
  all discharged pieces package into Mint72's
  `SharpProbabilisticConstruction72` (Mint72's decomposition
  is `Iff.rfl`), giving the recursive construction, the sharp
  AW15 `O(√(m ln 1/ε))` bound, and — via the Mint54 chain —
  Mint42's whole-cube assembly, Mint27's Tilde engine, and
  Mint32's corrected CAPP.

**Named sub-field (not discharged).** `OneStep89` =
`Mint72.OneStep72 Dfun89`: from a correct family at `n/10`
(error `ε/4`, degree `≤ Dfun89 (n/10) (ε/4)`), a correct
family at `n` (error `ε`, degree `≤ Dfun89 n ε`), for every
`n ≥ 10`, `0 < ε < 1/4`. This is the Mint57 core's step
clause with the degree-sequence and base conjuncts surgically
removed (both now discharged); it is the AW15 §3 one-step
correctness calculation (sampling tail + NEAR window + exact
interpolation + error series, threaded pointwise over the
whole cube). The mint_70/80/83 exact-cap and exact-window
refutations do not touch it: those refute the *exact*
per-coin window (r ≥ n), while `OneStep89` permits the
recursive approximate family AW15 actually constructs.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-89 -Command "cd lean; lake env lean -R .
  FrontierB3bMint89.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-89 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint88.olean` built on
  demand (same wrapper, `-o`), removed after the build;
  per-source `olean` not committed; sister files not edited;
  no `.olean` committed.
- `#print axioms` (13 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_89 **discharges**
  the degree-sequence and base-family conjuncts of the
  Mint57 core outright (explicit `Dfun89` by well-founded
  recursion + exact base families from Mint88's unrestricted
  engine) and isolates the minimal remaining step as
  `OneStep89` (`Mint72.OneStep72 Dfun89`). The whole chain
  (recursive → sharp → whole-cube assembly / Tilde /
  corrected CAPP) follows from that single field through the
  Mint54/Mint57 chains. The 10∥n removal rides Mint57's
  `sampling57_all_n`, recovered exactly at divisible `n`.

## Tier B open-field list (updated)

1. `OneStep89` (= `Mint72.OneStep72 Dfun89`) — the sole
   remaining field on the direct AW15 route: the AW15 §3
   one-step composed-family correctness (sampling tail + NEAR
   window + exact interpolation + error series, threaded
   pointwise over the whole cube) at the explicit degree
   sequence `Dfun89`. Degree-sequence construction, base
   families, per-step application, degree/error threading,
   10∥n removal, and the Mint54/whole-cube wiring are all
   discharged around it (mint_89). All AW-side window/selector
   steps are closed or refuted as statements: `OffTopCap82`,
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
