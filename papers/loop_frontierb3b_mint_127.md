# Loop frontierb3b_mint_127: `Pointwise126` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126.  Mint126 collapsed the exactness
upgrade into the single field `Pointwise126` (≡
`BsetCover126` ≡ `Mint112.PointwiseOnWindow112`): a
degree-`≤ Dfun89 n ε` family `P` over the canonical coins
reading `thrBit j x` on every window-good coin.  This
mint attacks that gate directly — the per-coin
construction, the degree absorption into `Dfun89`, and
the Mint54 composition — discharges everything around
it, and isolates the exact remaining step as a single
named field, `PerCoinGate127`.  It does not close the
pointwise field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `PerCoinGate127`

`lean/FrontierB3bMint127.lean` (`FrontierB3bMint.Mint127`;
imports `FrontierB3bMint126`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings
— see build receipt).

**What was discharged.**

- THE WINDOW-WEIGHT BAND (new): `windowWeightBand127` —
  on a window-good canonical coin the sampled mean lies
  strictly inside the two-sided band around the true
  mean, directly from `SampleBad73` / `UpperBad112`.  The
  band position is set by the sampled mean
  `(sampleWeight x σ)/s`, which depends on `x`; hence the
  band does **not** yield a per-coin-fixed weight
  window.  This pins the obstruction: any Mint88
  interpolation for a coin moves with `x`, so no
  `x`-independent per-coin window (hence no interpolated
  family) exists in this loop.  Selector route REFUTED
  (Mint116), full-range route REFUTED (Mint123),
  x-independent mixtures `≤ 1/2` (Mint119/123/124).
- THE PER-`x` GATE (by application): `perXGate127` —
  for each fixed window-good `(x, r)`, Mint83's raw
  window + Mint88's unrestricted engine give a gate of
  degree `< r` (width `(r:ℝ) < 2·δ·n + 2`) reading
  `thrBit j x` on `x` (`overshootGoodPair88` via
  `windowGood_iff126`).  `perXGateDegree127` discharges
  the conditional step: width bound
  `2·δ·n + 2 ≤ Dfun89 n ε` ⇒ `Dfun89`-bounded.  The
  per-`x` gate is the wrong shape for `Pointwise126`
  (needs one gate per `(r, j)` for *all* good `x`).
- THE `j > n` ZERO GATE (new): `zeroGateReads127`
  (`thrBit j x = 0` for `n < j`, weight `≤ n`) +
  `zeroGateDeg127`.  Used in the pointwise ⇒ per-coin
  direction.
- THE POIN-WISE ↔ PER-COIN EQUIVALENCE (new):
  `pointwise127_iff_perCoinGate127`, both directions
  discharged — forward by specialization (plus the zero
  gate for `j > n`), backward by classical choice
  assembling the family.  The pointwise field *is* the
  per-coin gate existence — the remaining step, exactly.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption127` / `degreeBudget127` /
  `degreeAbsorptionChain127` (Mint126) — the
  `2·D + r ≤ Dfun89` budget chain; interpolation
  engine `interpEngine127` (Mint88).
- COVER / FRACTION CONTENT (carried): `canonCover127`
  (explicit Bset-cover subfamily, bad fraction `≤ ε/4`),
  `canonicalWindowGood127` (window-good fraction
  `≥ 1 − ε/2`) — Mint126 by application.
- MINT54 COMPOSITION (by application):
  `onestep127_of_pointwise127`, `canonical127_of_pointwise127`
  (Mint111 `CanonicalComposed111`), `construction127`,
  `recursive127`, `assemblyVia54_127`,
  `recursive127_of_pointwise127`,
  `assembly127_of_pointwise127`, and the per-coin
  analogues `recursive127_of_perCoinGate127` /
  `assembly127_of_perCoinGate127`.
- REFUTATIONS CARRIED (by application):
  `not_perCoinSelector127` (Mint116/122),
  `not_fullRange127` (Mint123), `mixture_noGo127`
  (Mint119/124).  `mint127_verdict` bundles the
  conjunction.

**Named sub-field (not discharged).** `PerCoinGate127`:
for every canonical coin `r` and threshold `j`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`pointwise127_iff_perCoinGate127`) to be *exactly*
the pointwise field — so this is the minimal exact
remaining step, not a reformulation of less.  The
per-`x` interpolated gate exists but depends on `x`
through the window position (see `windowWeightBand127`);
the degree budget and Mint54 chain assume the field, not
vice versa.  Numeric spot-check: the raw per-coin window
width `≈ 2·√10·√(ln(2/ε))·√n` also needs a lower bound
on `Dfun89` (open field 2 below), but even with it, no
`x`-independent window exists — the field needs a
selector-free uniform gate per coin, exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-127 -Command "cd lean; lake env
  lean -R . -o .lake/build/lib/lean/FrontierB3bMint127.lean
  FrontierB3bMint127.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-127 EXIT=0`, 0 errors,
  0 warnings.  (No `sorry`/`admit`/`axiom` declarations
  in the file; the only axiom touches are `#print axioms`
  lines.)
- Dependency oleans: `FrontierB3bMint126.olean` was
  missing (mint-126's `.lean` had no local olean);
  built first via the same wrapper with `lake env lean
  -R . -o .lake/build/lib/lean/FrontierB3bMint126.olean
  FrontierB3bMint126.lean` (`EXIT=0`); all other
  dependencies (mint-125/112/88 chains) were already
  present in `.lake/build/lib/lean`.  Built oleans
  (mint-126, mint-127) were copied next to the `.lean`
  files to match the existing mint layout; no `.olean`
  committed; no sister `FrontierB3bMint*.lean` files
  edited; only `lean/FrontierB3bMint127.lean` and this
  paper created.
- `#print axioms` (29 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.  `perCoinGate127_of_pointwise127` and
  `pointwise127_of_perCoinGate127` use the choice axiom
  only through `choose`/`Classical.propDecidable`,
  inside the trio.

## Pathmap addendum

- Tier B open-field list (updated): mint_127 attacks
  `Pointwise126`.  Outcome: the pointwise field is proved
  exactly equivalent to per-coin gate existence
  (`PerCoinGate127`); the window-weight band is
  discharged and pins why no per-coin-fixed interpolated
  window exists (position depends on `x` via the sampled
  mean); per-`x` gates of bounded width exist
  (`perXGate127`) but have the wrong shape; degree
  absorption into `Dfun89` and the Mint54 chain are
  discharged as conditionals on the field.  The single
  remaining step is `PerCoinGate127` — a selector-free
  `Dfun89`-bounded gate per canonical coin reading
  `thrBit` on every window-good `x`.  Selector,
  full-range and x-independent-mixture routes remain
  refuted/countered.

## Tier B open-field list (updated)

1. `PerCoinGate127` (= `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) — the
   minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j` reading
   pointwise on window-good coins.  Mint_126 exhibited
   the coins, cover and fractions; mint_127 proves the
   field *is* per-coin gate existence and that the
   interpolable window position moves with `x` (no
   per-coin-fixed window).  Selector route REFUTED
   (mint_116/122), full-range route REFUTED (mint_123),
   x-independent mixtures `≤ 1/2` (mint_119/123/124).
   Open only via a selector-free direct uniform gate
   per canonical coin (analytic, not a reduction gap).
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs
   a lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n
   log(1/eps))` scale; library has only the upper closed
   form).  Even if closed, the per-`x` gate
   (`perXGate127`) does not yield `PerCoinGate127`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in mint_117–127;
   mint_124 exhibits its uniform family explicitly via
   `panelFamily124`; mint_125–127 decomposed its
   exactness upgrade; residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
