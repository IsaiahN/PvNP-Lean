# Loop frontierb3b_mint_113: `PointwiseOnWindow112` attack (per-pair reading at eps/2 discharged; x-dependence isolated) — PARTIAL, two named sub-fields

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_112
(`PointwiseOnWindow112`: the degree-bounded `P` reading
`thrBit` pointwise on every window-good canonical coin,
window at `eps/2`).  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `UniformPointwise113`, `WindowWidth113`

`lean/FrontierB3bMint113.lean` (`FrontierB3bMint.Mint113`;
imports `FrontierB3bMint112`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE WINDOW-GOOD / BAND-GOOD EQUIVALENCE (`windowGood112_iff_band113`,
  `windowGood_imp_notBand113`, `notBand_imp_windowGood113`,
  `bandGoodHalf113`) — NEW in this mint: `WindowGood112 n x eps r`
  is exactly `¬ Mint75.BandBad75 n x eps (σOfCanon n r)`, since
  `UpperBad112` (Mint65 `windowDev` form) unfolds to
  `Mint75.UpperBad75` (explicit `sqrt10 * sqrt(log(1/eps)) / sqrt n`
  form).  The canonical window-good event at `eps/2` is therefore
  the Mint75/Mint83 two-sided band event at `eps/2`, so every
  Mint83/Mint78 window-positioning lemma applies at `eps/2`
  directly (no tails re-proved).
- THE PER-PAIR WINDOW AT `eps/2` (`perPairWindowHalf113`) — NEW
  in this mint: on every window-good canonical coin there is a
  positioned window `[k, k+width)` with `0 < width`, containing
  the true weight, and `(width : ℝ) < 2 * delta79(n, eps/2) * n + 2`
  (Mint83 `rawWindow83` at `eps/2` via the equivalence above).
- THE PER-PAIR READING (`perPairReadingHalf113`,
  `perPairDegreeBound113`) — NEW in this mint: Mint88's
  unrestricted engine (`interpUnrestricted88`, the Mint48/88
  engine via Mint75's `interp_read75` mechanism) reads
  `thrBit j x` with monomial degree `< width`
  (`G.DegreeBound width`) on every window-good pair.  No
  `k + width ≤ n` hypothesis enters, so the refuted off-top
  cap never blocks this step.
- THE X-DEPENDENCE OBSTRUCTION (formalized, not discharged):
  the per-pair window is positioned from the sampled mean
  `sw/s`, which itself depends on `x`; the per-pair gate
  genuinely depends on `x`, whereas `PointwiseOnWindow112`
  requires a single family `P` fixed BEFORE `x` and `j`
  (`∃ P, ∀ j x r`).  Closing that gap needs a uniform window
  covering all weights of window-good `x` for a fixed coin
  (a priori the full `[0, n]` range, i.e. degree `n+1` ≫
  `Dfun89`), or a selector selecting the `x`-positioned
  subwindow from the coin.  The numeric width-vs-`Dfun89`
  comparison is isolated as `WindowWidth113`; the
  uniform-reading existence itself is `UniformPointwise113`
  (definitionally `Mint112.PointwiseOnWindow112`).
- DEGREE ABSORPTION, CONDITIONAL (`perPairAbsorbed113`,
  `perPairDegreeOfWidth113`): under `WindowWidth113` every
  window-good pair admits a `Dfun89`-bounded (per-pair)
  reading gate.  Mint112's `degreeAbsorption112` (composed
  `2*D + width ≤ Dfun89`) and `degreeBudget112` are
  discharged by application.
- THE COMPOSITION (DISCHARGED): `UniformPointwise113`
  implies `Mint112.PointwiseOnWindow112` and via
  `Mint112.canonical112_of_pointwise112` the Mint111 canonical
  form and the Mint54 chain (recursive, sharp, whole-cube
  assembly).  `ComposedPointwise113` (= `ComposedPointwise112`)
  is retained with its reduction.  Unpack/pack,
  good-fraction bound, and the canonical sampling pieces
  (`canonicalBalanced113`, `windowBadQuarter113`,
  `canonicalUpperBalanced113`, `canonicalWindowGood113`,
  `samplingTail113`) are discharged by application to Mint112
  counterparts.

**Named sub-fields (not discharged).** Minimal:
`UniformPointwise113` (the degree-bounded `P` reading `thrBit`
pointwise on every window-good canonical coin, `P` fixed before
`x` — the uniformity core) and the numeric `WindowWidth113`
(`2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`, the degree
budget the per-pair gate needs; the library discharges only the
upper `≤ 400 * sqrt(n * (L+30))` closed form of `Dfun89`, not
the needed lower bound).  Original alias:
`ComposedPointwise113` (= `ComposedPointwise112` =
`Mint111.ComposedPointwise111` = `Mint73.ComposedPointwise73 Dfun89`).
Per-pair window + per-pair reading + band equivalence +
conditional absorption are discharged; uniformity of `P` in
`x` is the irreducible analytic core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-113 -Command "cd PvNP-Lean/lean; lake env lean -R .
  FrontierB3bMint113.lean"` (workdir repo root) —
  `BUILD-END owner=mint-113 EXIT=0`, 0 errors, 0 warnings
  (iterates: `σOfCanon` identifier encoding repaired,
  `Fin n × Fin 2` gate-type repair, `eps`/`eps/2` hypothesis
  alignment, `obtain` clearing `hcont` repaired; final build
  clean).
- Dependency olean: `lean/.lake/build/lib/lean/`
  `FrontierB3bMint112.olean` was missing and was built in-repo
  via the wrapper `cd PvNP-Lean/lean; lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint112.olean
  FrontierB3bMint112.lean` (`EXIT=0`, trio axioms; deps
  `...Mint111.olean` already present; no `.olean` committed;
  sister files not edited).
- `#print axioms` (33 theorems, incl. the 6 new ones): trio
  (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_113 attacks
  `PointwiseOnWindow112` and discharges a new piece around it:
  the canonical window-good event at `eps/2` is identified
  with the Mint75 band-good event (`windowGood112_iff_band113`),
  the per-pair sampled window at `eps/2` exists with the raw
  width bound (`perPairWindowHalf113`), and Mint88's
  unrestricted engine reads `thrBit` on it with degree
  `< width` (`perPairReadingHalf113`,
  `perPairDegreeBound113`); under `WindowWidth113` this gate
  is `Dfun89`-bounded (`perPairDegreeOfWidth113`).  The sole
  remaining named fields are `UniformPointwise113`
  (definitionally `Mint112.PointwiseOnWindow112`: the
  degree-bounded `P` reading `thrBit` pointwise on every
  window-good canonical coin with `P` fixed before `x` —
  the per-pair window depends on `x` through the sampled
  mean, so uniformity is the irreducible core, discharging-sufficient
  for `CanonicalComposed111` → `ComposedPointwise113` →
  `OneStep113` and the full Mint54 chain; converse not asserted)
  and the numeric `WindowWidth113` (raw half-width fits in
  `Dfun89`; only the upper closed form of `Dfun89` is in the
  library).  The original `ComposedPointwise113` (=
  `Mint112.ComposedPointwise112` = `Mint111.ComposedPointwise111` =
  `Mint73.ComposedPointwise73 Dfun89`) is retained as an alias
  with `ComposedPointwise113 → OneStep113`.  Per-pair evaluation,
  conditional degree absorption into `Dfun89`, unpack/pack,
  good-fraction and sampling tails on the canonical coins, and
  the Mint54/whole-cube wiring are all discharged around them.
  The whole chain (recursive → sharp → whole-cube assembly / Tilde /
  corrected CAPP) follows from `UniformPointwise113`.

## Tier B open-field list (updated)

1. `UniformPointwise113` (alias `Mint112.PointwiseOnWindow112`) —
   the sole remaining minimal uniformity field on the direct
   AW15 route: existence of the degree-bounded family `P`
   reading `thrBit j x` pointwise on every window-good
   canonical coin (AW15 A3 one-step composed-family pointwise
   correctness at `Dfun89`, with the balanced sample map
   discharged unconditionally in canonical form
   (`canonicalBalanced111`, mint_111) and the subfamily-good
   set exhibited explicitly as
   `WindowGood112 n x (eps/2)` with bad fraction `≤ eps/4`
   (mint_112); per-pair window and reading at `eps/2`
   discharged via Mint88's unrestricted engine (mint_113);
   alias `ComposedPointwise113` = `Mint112.ComposedPointwise112` =
   `Mint111.ComposedPointwise111` =
   `Mint73.ComposedPointwise73 Dfun89`).  The per-pair gate's
   x-dependence (sampled-mean positioning) is the locus of
   the uniformity work.
2. `WindowWidth113` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
4. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
5. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
