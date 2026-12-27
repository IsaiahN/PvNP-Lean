# Loop frontierb3b_mint_126: `CoinCanon125` + `BsetCover125` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_125.  Mint125 decomposed the exactness
upgrade of the Mint124 selector-free uniform panel into
two named steps — coin-canonization (`CoinCanon125`) and
Bset-cover (`BsetCover125`) — discharged the conditional
reduction `BsetCover125 ⇒ UniformPointwise125` via the
band–window identities, and left both fields undischarged.
This mint attacks both fields directly: it exhibits the
canonical coin family, the Bset-cover subfamily, and the
pointwise reading structure within the `Dfun89` budget,
discharges the cover/fraction content unconditionally, and
isolates the exact residue as a single named pointwise
field.  It does not close the pointwise field.  No
P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `Pointwise126`

`lean/FrontierB3bMint126.lean` (`FrontierB3bMint.Mint126`;
imports `FrontierB3bMint125`, `FrontierB3bMint112`,
`FrontierB3bMint88`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`;
0 errors, 0 warnings — see build receipt).

**What was discharged.**

- THE CANONICAL COIN FAMILY (by application): the
  canonical coins `Fin (RrCanon n)` with sample map
  `σOfCanon n` (Mint111); both sampling tails balanced —
  `canonicalLower126` (lower, `≤ ε/4`) and
  `canonicalUpper126` (upper, `≤ ε/4`, via
  `upperBad_eq126` + filter congr) — so the window-good
  fraction over the canonical coins is `≥ 1 − ε/2`
  unconditionally (`canonicalWindowGood126`, Mint112).
- THE BSET-COVER SUBFAMILY (new, discharged):
  `canonCoverSet126 n x ε := WindowGood112 n x (ε/2)`
  covers every window-good canonical coin definitionally;
  `canonCover126` shows cover ∧ bad fraction `≤ ε/4`
  unconditionally (via `windowBadQuarter112`), and
  `canonCoverExists126` gives the existential form
  `BsetCover125`'s Bset field takes.  The cover half of
  both `CoinCanon125` and `BsetCover125` is thereby
  exhibited, not hypothesized.
- THE THREE FRACTION BOUNDS (new, discharged):
  `coinCanonFractions126` — Bset-bad `≤ ε/4`,
  SampleBad at `ε/2` `≤ (ε/2)/4`, UpperBad at `ε/2`
  `≤ (ε/2)/4` — exactly the strength `CoinCanon125`
  claims, on the canonical data.
- THE POIN-WISE EQUIVALENCE (new, discharged):
  `pointwise126_of_bsetCover126` (Mint125 by application)
  and `bsetCover126_of_pointwise126` (new: pointwise
  reading ⇒ cover field — take `Bset := canonCoverSet126`,
  cover definitional, read via `windowGood_iff126`).
  Hence `bsetCover126_iff_pointwise126`:
  `BsetCover126 ↔ Pointwise126`.  The cover field *is*
  the pointwise field — the canonical cover construction
  reduces the two-field residue of mint_125 to one.
- THE PANEL FAMILY (carried): `panelFamily126` /
  `panelFamily_degree126` — one gate per `(r, j)`, fixed
  before `x`, degree `≤ Dfun89`, reading on
  `(¬BandBad75) ∩ Bset` over its existential `σOf`.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption126` / `degreeBudget126` /
  `degreeAbsorptionChain126` (Mint112 via Mint125), the
  `2·D + r ≤ Dfun89` budget chain.
- INTERPOLATION ENGINE (carried): `interpEngine126`
  (`Mint88.interpEngine88` : `AW15_InterpEngine`).
- MINT54 COMPOSITION (by application):
  `onestep126_of_pointwise126`, `canonical126_of_pointwise126`
  (Mint111 `CanonicalComposed111`), `construction126`,
  `recursive126`, `assemblyVia54_126`,
  `recursive126_of_pointwise126`,
  `assembly126_of_pointwise126`, the cover analogues
  `recursive126_of_bsetCover126` /
  `assembly126_of_bsetCover126`, and the panel analogues
  `onestep126_of_productCoin126`,
  `recursive126_of_productCoin126`,
  `assembly126_of_productCoin126`.
- REFUTATIONS CARRIED (by application):
  `not_perCoinSelector126` (Mint116/122),
  `not_fullRange126` (Mint123/Mint124), `mixture_noGo126`
  (Mint119/Mint124): no x-independent mixture over the
  quotient gates certifies the `1 − eps` bar for
  `eps < 1/4`.  `mint126_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `Pointwise126`
(= `Mint112.PointwiseOnWindow112` = `UniformPointwise125`):
a degree-`≤ Dfun89 n ε` family `P` over the canonical
coins reading `thrBit j x` pointwise on every window-good
coin (window at `ε/2`).  By the equivalence above this
is exactly `BsetCover125`; the cover set, the canonical
coins, both tails, the band–window identities, the
degree budget and the Mint54 chain are all discharged,
so the residue is the pointwise gate existence alone.
Its selector route is REFUTED (mint_122), its
full-range route is refuted (mint_123), and its
x-independent certified-mixture route is certified
`≤ 1/2` (mint_123/124) — it stays open only via a
selector-free direct uniform family over the canonical
coins or the canonicalized panel; neither is exhibited
in this loop.  `CoinCanon125`/`BsetCover125` are NOT
discharged as pointwise fields; their cover/fraction
content is discharged as above.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-126 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint126.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-126 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint125.olean` was
  missing (mint-125's `.lean` had no local olean); built
  first via the same wrapper with `lake env lean -R . -o
  .lake\build\lib\lean\FrontierB3bMint125.olean
  FrontierB3bMint125.lean` (`EXIT=0`); all other
  dependencies (mint-124/mint-112/mint-88 chains) were
  already present in `.lake/build/lib/lean`.  No `.olean`
  committed; no sister files edited; only
  `lean/FrontierB3bMint126.lean` and this paper created.
- `#print axioms` (39 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_126 attacks
  `CoinCanon125` + `BsetCover125`.  Outcome: the two-field
  residue collapses to one.  The canonical coin family
  (`Fin (RrCanon n)`, `σOfCanon`), both sampling tails,
  the window-good fraction (`≥ 1 − ε/2`), the explicit
  Bset-cover subfamily (`canonCoverSet126`, bad fraction
  `≤ ε/4`, cover definitional) and all three
  `CoinCanon125` fraction bounds are discharged; the new
  equivalence `BsetCover126 ↔ Pointwise126` shows the
  cover field and the pointwise field are the same claim.
  The degree budget (`2·D + r ≤ Dfun89`) and the full
  Mint54 chain are discharged.  The single remaining step
  is the pointwise gate existence `Pointwise126` (≡
  `Mint112.PointwiseOnWindow112`): a selector-free
  `Dfun89`-bounded family reading `thrBit` on every
  window-good canonical coin.  Selector, full-range and
  certified-mixture routes remain refuted/countered.

## Tier B open-field list (updated)

1. `Pointwise126` (= `BsetCover126` = `BsetCover125` =
   `CoinCanon125`-as-pointwise-field = alias
   `UniformPointwise125` = `Mint112.PointwiseOnWindow112`)
   — the original minimal uniformity field: one
   `Dfun89`-bounded gate per `(r, j)` reading pointwise
   on window-good canonical coins.  Mint_125 decomposed
   the upgrade into coin-canonization + Bset-cover;
   mint_126 exhibits the canonical coins, the Bset-cover
   subfamily and every fraction bound, and proves the
   cover field *is* the pointwise field; the pointwise
   construction itself is the sole survivor.  Its
   selector route is REFUTED (mint_122), its full-range
   route is refuted (mint_123, `not_fullRange123`), and
   its x-independent certified-mixture route is certified
   `≤ 1/2` (mint_123, `mixture_noGo123`).  The field stays
   open only via a selector-free direct uniform family
   over the canonical coins or the canonicalized panel.
   Alias `ComposedPointwise126` =
   `Mint73.ComposedPointwise73 Dfun89`.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel sufficient
   condition (chain-connected in mint_117–126; mint_124
   exhibits its uniform family explicitly via
   `panelFamily124`; mint_125–126 decompose its exactness
   upgrade into canonical coins + cover).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
