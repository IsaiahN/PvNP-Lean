# Loop frontierb3b_mint_125: `UniformPointwise124` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_124.  Mint122 refuted the exact-selector
route completely (the `t = 0` sampled-weight indicator has
degree `≥ s`); Mint123 refuted the single full-range gate
at large `n` and certified every x-independent mixture over
the `t`-quotient insufficient (`≤ 1/2`).  Mint124 exhibited
the surviving selector-free uniform panel family
(`panelFamily124`) with degree `≤ Dfun89` but only a
fractional, `sigmaOf`-relative reading (on
`(¬BandBad) ∩ Bset`, bad fractions positive).  This mint
attacks the single remaining step: upgrading that reading
to exact reading on every window-good canonical coin
(`Mint112.PointwiseOnWindow112`).  It decomposes the
upgrade into two named sub-fields and discharges the
conditional reduction; it does not close the exact
canonical pointwise field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `CoinCanon125` + `BsetCover125`

`lean/FrontierB3bMint125.lean` (`FrontierB3bMint.Mint125`;
imports `FrontierB3bMint124`, `FrontierB3bMint88`; kernel
`EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
# build receipt).

**What was discharged.**

- THE EXACT GAP, DECOMPOSED (new identities):
  `upperBad_eq125` (Mint112's `UpperBad112` is
  definitionally Mint75's `UpperBad75`): both are
  `mean + windowDev ≤ sampledMean`, and `windowDev`
  unfolds to the identical `√10·√(ln 1/ε)/√n`.
  Hence `band_window_identity125`:
  `¬BandBad75 ε ↔ ¬SampleBad73 ε ∧ ¬UpperBad112 ε`, and
  `windowGood_iff125`:
  `WindowGood112 ε r ↔ ¬BandBad75 ε (σOfCanon n r)`.
  So exact window-good canonical reading *is* the
  `ε/2`-band reading over canonical coins — the upgrade
  decomposes into (i) coin-canonization and (ii) Bset
  cover, with no other analytic residue.
- THE UPGRADE REDUCTION (new, discharged):
  `pointwise_of_cover125` / `uniform125_of_bsetCover125`:
  given the canonical panel reading on
  `¬BandBad75 (ε/2) ∩ Bset` with
  `WindowGood112 (ε/2) r → Bset r`, pointwise reading on
  every window-good canonical coin follows by
  `windowGood_iff125` alone.  Also discharged:
  `coinCanon125_of_bsetCover125` (cover drops to
  `CoinCanon125`: canonical coins, `ε/2`-band reading on
  `Bset`, fractions `≤ ε/4`, `≤ (ε/2)/4`,
  `≤ (ε/2)/4` from `canonicalBalanced111`,
  `canonicalUpperBalanced112`, `windowBadQuarter112`;
  the raw panel's `ε/8`-tier fractions are not claimed).
- THE PANEL FAMILY (carried from Mint124):
  `panelFamily125` / `panelFamily_degree125` — one gate
  per `(r, j)`, fixed before `x`, degree `≤ Dfun89`,
  reading `thrBit j x` on `(¬BandBad75) ∩ Bset` over its
  existential `σOf`.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption125` / `degreeBudget125` /
  `degreeAbsorptionChain125` (Mint112 via Mint124), the
  `2·D + r ≤ Dfun89` budget chain.
- INTERPOLATION ENGINE (carried): `interpEngine125`
  (`Mint88.interpEngine88` : `AW15_InterpEngine`).
- MINT54 COMPOSITION (by application):
  `onestep125_of_uniform125`, `composed125_of_uniform125`,
  `canonical125_of_uniform125` (Mint111
  `CanonicalComposed111`), `construction125`,
  `recursive125`, `assemblyVia54_125`,
  `recursive125_of_uniform125`, `assembly125_of_uniform125`,
  panel analogues `onestep125_of_productCoin125`,
  `composed125_of_productCoin125`,
  `recursive125_of_productCoin125`,
  `assembly125_of_productCoin125`, plus the cover
  analogues `recursive125_of_bsetCover125`,
  `assembly125_of_bsetCover125`.
- REFUTATIONS CARRIED (by application):
  `not_perCoinSelector125`, `not_lowDegree125`,
  `not_budget_discharged125` (Mint122),
  `fullRange_overBudget125` / `not_fullRange125`
  (Mint123/Mint124), `mixture_noGo125` (Mint119/Mint124):
  no x-independent mixture over the quotient gates
  certifies the `1 - eps` bar for `eps < 1/4`.
  `mint125_verdict` bundles the conjunction.

**Named sub-fields (not discharged).** `CoinCanon125`
(panel coins may be taken canonical, `σOfCanon`, reading
on the `ε/2`-band at degree `≤ Dfun89 n ε`) and
`BsetCover125` (the subfamily-good set covers every
window-good canonical coin) — together they imply
`UniformPointwise125` (definitionally
`Mint112.PointwiseOnWindow112`), which remains the minimal
uniformity residue, now only via a selector-free direct
uniform family or the canonicalized panel.  Numeric:
`WindowWidth125`.  Panel alias: `ProductCoin125`.
`LowDegreeSelector125`, `PerCoinSelector125`,
`BudgetDischarged125` are NOT open — they are refuted.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-125 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint125.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-125 EXIT=0`, 0 errors, 0 warnings.
- # Dependency oleans: `FrontierB3bMint124.olean` was
  missing (mint-124 built it in place); built first via
  the same wrapper with `lake env lean -R . -o
  .lake\build\lib\lean\FrontierB3bMint124.olean
  FrontierB3bMint124.lean` (`EXIT=0`); all other
  dependencies (mint-118..123, mint-75/mint-88 chains)
  were already present in `.lake/build/lib/lean`.  No
  `.olean` committed; no sister files edited; only
  `lean/FrontierB3bMint125.lean` and this paper created.
- `#print axioms` (37 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_125 attacks
  `UniformPointwise124` via the panel exactness upgrade.
  The gap is decomposed exactly: by `upperBad_eq125` /
  `band_window_identity125`, Mint112's two-sided window
  *is* Mint75's two-sided band at the same parameter, so
  window-good canonical reading is the `ε/2`-band
  canonical reading.  `BsetCover125 → UniformPointwise125`
  is discharged (via `windowGood_iff125`); the Mint54
  chain and degree-absorption budget are fully
  discharged.  The remainder keeps its exact form as two
  named steps: canonize the panel coin
  (`CoinCanon125`) and cover the subfamily-good set
  (`BsetCover125`).

## Tier B open-field list (updated)

1. `CoinCanon125` + `BsetCover125` (⇒ `UniformPointwise125`
   = alias `Mint124.UniformPointwise124` =
   `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Its selector
   route is REFUTED (mint_122), its full-range route is
   refuted (mint_123, `not_fullRange123`), and its
   x-independent certified-mixture route is certified
   `≤ 1/2` (mint_123, `mixture_noGo123`).  The field stays
   open only via a selector-free direct uniform family or
   the canonicalized+covered panel; mint_125 decomposes
   the exact-upgrade step into coin-canonization and
   Bset-cover and discharges the conditional reduction.
   Alias `ComposedPointwise125` =
   `Mint73.ComposedPointwise73 Dfun89`.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin125` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel sufficient
   condition (chain-connected in mint_117–125; mint_124
   exhibits its uniform family explicitly via
   `panelFamily124`, mint_125 decomposes its exactness
   upgrade).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
