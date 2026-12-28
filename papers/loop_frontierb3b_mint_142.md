# Loop frontierb3b_mint_142: `CoinCanon126` + `BsetCover126` ⇒ pointwise reading — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–141.  Mint124 exhibits the selector-free
panel at fractional coverage (`ε/8 + ε/4 + ε/8 = ε/2`);
mint_125 discharged the band–window identities and
mint_126 exhibited the canonical cover (bad `≤ ε/4`
definitionally) and proved the exact equivalence
`BsetCover126 ↔ Pointwise126`; mint_128–134 narrowed
successively; mint_139 REFUTED the numeric (`WindowWidth`)
lane; mint_140 refuted the import route; mint_141
strengthened the explicit budget to a seven-level `Dfun89`
lower bound.  This mint attempts, one level up, the
exactness upgrade itself:

`CoinCanon126 + BsetCover126 ⇒ pointwise reading`
—the panel's fractional, `σOf`-relative reading upgraded to
exact reading on every window-good canonical coin, at
`Dfun89` budget.

It discharges the wiring but not the upgrade.  No
P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `CanonicalPanel142`

`lean/FrontierB3bMint142.lean` (`FrontierB3bMint.Mint142`;
imports `FrontierB3bMint141`, `FrontierB3bMint126`,
`FrontierB3bMint139`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`;
0 errors, 0 warnings — see build receipt).

**What was discharged.**

- FRACTIONAL-COVERAGE ARITHMETIC (new, in-file):
  `panelFractionSum142` — `ε/8 + ε/4 + ε/8 = ε/2`
  (the panel's three fractional bounds sum exactly);
  `panelFractionPositive142` — the total is `> 0` for
  `0 < ε < 1/4`, so the fractional panel leaves strictly
  positive uncovered mass and cannot by itself be the
  exact (∀-coin) reading; `carrierHalving142` —
  `(ε/2)/4 = ε/8`; `carrierUpgrade142` —
  `ε/4 + (ε/2)/4 + (ε/2)/4 = ε/2` (the canonical cover's
  bad bound plus the two halved tails total the same
  fractional budget).  The fractional sum is recorded
  as a Monty-Hall-style search note only; the exact
  conclusion is kernel-derived below.
- THE CANONICAL COVERAGE + CARRIER (by application):
  `canonicalCoverage142` (window-good fraction
  `≥ 1 − ε/2`), `canonCover142` (cover
  `WindowGood112 · (ε/2)` definitional, bad fraction
  `≤ ε/4`), `coinCanonFractions142` (all three
  `CoinCanon125` fractions: Bset `≤ ε/4`, tails at
  `ε/2` `≤ (ε/2)/4`), `windowGood_iff142` (band–window
  identity, Mint126).
- THE SELECTOR-FREE PANEL (carried):
  `panelFamily142` / `panelFamily_degree142` — the
  uniform family `P r j = ComposedGate74 (A r j) (B r j)
  (G r j)` at degree `≤ Dfun89 n ε`, reading `thrBit j x`
  on `(¬BandBad75) ∩ Bset` over the existential `σOf` on
  `Fin Rr` at parameter `ε`.
- THE REDUCTION (new, in-file):
  `coinCanon142_of_bsetCover142` (Mint126),
  `pointwise142_of_bsetCover142` / `pointwise142_of_pair142`
  — `BsetCover142 ⇒ Pointwise142`, hence the pair
  `CoinCanon142 ∧ BsetCover142` gives the pointwise
  reading; `pointwise142_of_canonicalPanel142` /
  `canonicalPanel142_of_pointwise142` /
  `canonicalPanel142_iff_pointwise142`.  Each direction
  rests only on Mint126's exact equivalence plus the
  band–window identity — no analytic input beyond it.
- THE NAMED SUB-FIELD EQUIVALENCE (new, in-file):
  `canonicalPanel142_of_bsetCover142` /
  `bsetCover142_of_canonicalPanel142` /
  `canonicalPanel142_iff_bsetCover142` — `CanonicalPanel142`
  is exactly the live cover field: forward reuses the
  exhibited `canonCoverSet126` and the `windowBadQuarter112`
  bound (subset argument to get Bset-bad `≤ ε/4`);
  backward drops the fraction clause.
- THE BUDGET REGIME (carried, fixed sliderule):
  `perCoinGate142_of_budget` — wherever
  `n ≤ dfunBound141 n ε` (Mint141's seven-level bound,
  no re-widening of the degree/tolerance budget, the
  `Dfun` numeral, or the window), the full-range gate
  closes the per-coin field.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption142` / `degreeBudget142`.
- MINT54 COMPOSITION (by application):
  `canonical142_of_pointwise142`, `construction142`,
  `recursive142`, `assemblyVia54_142`,
  `onestep142_of_pointwise142`,
  `recursive142_of_pointwise142`,
  `assembly142_of_pointwise142`,
  `sharp142_of_perCoinGate142`,
  `recursive142_of_canonicalPanel142`,
  `assembly142_of_canonicalPanel142`,
  `sharp142_of_canonicalPanel142`,
  `tilde142_of_canonicalPanel142`,
  `synthesis142_of_canonicalPanel142`.
- REFUTATIONS CARRIED: `not_perCoinSelector142`
  (Mint116), `not_fullRange142` (Mint123),
  `not_windowWidth142` (Mint139, exact numeric failing
  term `Mint79.delta79 10 ((1/8)/2) * 10` at `(10,1/8)`).
  `mint142_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `CanonicalPanel142`:
for `10 ≤ n`, `0 < ε < 1/4`, a `Dfun89`-bounded family
`P` over `Fin (RrCanon n)` covering every window-good
canonical coin and reading `thrBit` on every band-good
canonical coin the cover reaches, with the three
canonical fraction bounds.  Proved here
(`canonicalPanel142_iff_pointwise142`) to be *exactly*
the pointwise field — so this is the minimal exact
remaining step, one level up from Mint141's
`RestrictedGate141`.  The fractional panel does not give
it: the exact failing term is

`PanelCoinMismatch142` — the panel-to-canonical transport:
`Fin Rr`-indexed, existential-`σOf`, at-parameter-`ε`
versus `Fin (RrCanon n)`, `σOfCanon`, at-parameter-`ε/2`.
Per the fixed-sliderule constraint this is a NAMED
REFUSAL, not a re-anchoring: this mint widens nothing
(the degree/tolerance budget, the `Dfun` numeral, and
the window are all unchanged), and what remains is the
selector-free uniform gate per canonical coin whose
degree is `≤ Dfun89` uniformly — exhibited nowhere in
this loop.  (Mint139 additionally refuted the numeric
route, Mint140 the import route; Mint142 carries all
three refutations unchanged.)

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-142 -Command "cd PvNP-Lean\lean;
  lake env lean -R . FrontierB3bMint142.lean -o
  FrontierB3bMint142.olean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-142 EXIT=0`, 0 errors,
  0 warnings.  (No `sorry`/`admit`/`axiom` declarations
  in the file; the only axiom touches are `#print axioms`
  lines.)
- Dependency oleans: the `.lake/build` tree carried
  `FrontierB3bMint134.olean` and the `lean/` tree carried
  `FrontierB3bMint126.olean`; `FrontierB3bMint141.olean`
  and `FrontierB3bMint139.olean` were built first, with
  the same command plus `-o <file>.olean`, and copied
  into `.lake/build/lib/lean/` (not committed) — only
  in-repo Mint files.  Only `lean/FrontierB3bMint142.lean`
  and this paper created; no sister `FrontierB3bMint*.lean`
  files edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (42 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_142 attempts
  `CoinCanon126 + BsetCover126 ⇒ pointwise reading`
  (the panel molecule exactness upgrade of Mint124/125/126
  — canonical panel + Bset-cover ⇒ pointwise reading).
  Outcome: the fractional budget is made exact
  (`ε/8 + ε/4 + ε/8 = ε/2`, carrier upgrade
  `ε/4 + (ε/2)/4 + (ε/2)/4 = ε/2`), the `Dfun89`
  absorption is carried at the fixed numeral, the Mint54
  composition is discharged as a conditional on the
  narrowed field, and the residue is re-isolated in
  canonical-panel form as `CanonicalPanel142` (proved
  equivalent to `BsetCover142` and to `Pointwise142`).
  The single remaining step is the panel-to-canonical
  transport `PanelCoinMismatch142` — a selector-free
  `Dfun89`-bounded gate per canonical coin reading
  `thrBit` on every window-good `x` at `1 ≤ j ≤ n`,
  `n ≥ 10`, outside the seven-level budget regime.
  Selector, full-range, numeric-width (Mint139) and
  import (Mint140) routes remain refuted/countered.

## Tier B open-field list (updated)

1. `CanonicalPanel142` (= `BsetCover142` = `CoinCanon142`
   = `Pointwise142` = `Pointwise141` = `Pointwise134` =
   … = `Pointwise126` = `Mint112.PointwiseOnWindow112` =
   `RestrictedGate141` = `PerCoinGate141` = … =
   `RemainingField_Absence_AW15Construction` (Mint140)) —
   the minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j` reading
   pointwise on window-good coins.  Mint_142 discharges it
   wherever `n ≤ dfunBound141 n ε` (Mint141's seven-level
   budget, fixed sliderule), at `j = 0`, at `j > n`, and
   in the wiring `BsetCover ⇒ Pointwise`; the transport
   `PanelCoinMismatch142` (fractional panel at `ε` on
   `Fin Rr` with existential `σOf` ⇒ canonical panel at
   `ε/2` on `Fin (RrCanon n)` with `σOfCanon`) is the
   named refusal.  Mint_140 proved no import inhabitant
   exists in closure(Γ).
2. `WindowWidth125` — numeric degree budget REFUTED at
   `(10,1/8)` by mint_139 (`¬ WindowWidth139`, carried
   as `not_windowWidth142`).
3. `ProductCoin142` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin126` = `ProductCoin124`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117–142; residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
