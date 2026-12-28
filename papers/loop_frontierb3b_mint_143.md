# Loop frontierb3b_mint_143: `CanonicalPanel142` attempt — the panel coin-family mismatch — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–142.  Mint142 named the panel
coin-family mismatch (`PanelCoinMismatch142` — the
fractional panel on `Fin Rr` with existential `σOf` at
parameter `ε` versus the canonical panel on
`Fin (RrCanon n)` with `σOfCanon` at parameter `ε/2`) and
isolated `CanonicalPanel142` (≡ `BsetCover142` ≡
`CoinCanon142` ≡ `Pointwise142` ≡ `RestrictedGate141`) as
the single minimal named sub-field, with fractional
coverage (`ε/8 + ε/4 + ε/8 = ε/2`) recorded as a
Monty-Hall search note only.  This mint attempts
`CanonicalPanel142` one level up: reconcile the two coin
families, with tolerance bookkeeping and pointwise
composition into Mint54's chain.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `CanonicalPanel143`

`lean/FrontierB3bMint143.lean` (`FrontierB3bMint.Mint143`;
imports `FrontierB3bMint142`, `FrontierB3bMint141`,
`FrontierB3bMint126`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`;
0 errors, 0 warnings — see build receipt).

**What was discharged.**

- TOLERANCE BOOKKEEPING (new, in-file): `tolHalf_add143` —
  `ε/2 + ε/2 = ε` (canonical tolerance plus gap is the
  panel tolerance); `tolGap143` — `ε − ε/2 = ε/2`;
  `tolGap_pos143` — the gap is `> 0` for `0 < ε`;
  `tolHalf_lt143` — `ε/2 < ε` for `0 < ε`;
  `carrierHalving143` — `(ε/2)/4 = ε/8` (Mint142);
  `panelFractionSum143` / `panelFractionPositive143` —
  the fractional total is `ε/2`, genuinely positive for
  `0 < ε`, so re-indexing alone cannot yield exact
  reading.  The fractional sum remains a search note only.
- THE COIN-FAMILY MORPHISM (new, in-file, conditional
  transfer): `CoinMorphism143` is the exact data a
  coin-family morphism would need — index map
  `φ : Fin Rr → Fin (RrCanon n)` with `P r j = Q (φ r) j`
  and `σOf r = σOfCanon n (φ r)`.
  `morphism_degree_transfer143` — degree bounds transfer
  to the canonical family on the image coins;
  `morphism_read_transfer143` — the band-good reading
  transfers at the SAME tolerance `ε`.  The transfer
  provably does not move `ε` to `ε/2` and does not clear
  the bad fractions: a morphism of index/sample data does
  not touch the window parameter, so it cannot by itself
  close the canonical panel.
- THE PANEL + CANONICAL COVER (carried): `panelFamily143`
  / `panelFamily_degree143` (Fin `Rr`, existential `σOf`,
  parameter `ε`, fractions `ε/8, ε/4, ε/8`,
  `Dfun89`-bounded); `canonCover143` (cover
  `WindowGood112 · (ε/2)` definitional, bad fraction
  `≤ ε/4` — the canonical carrier, Mint126/142).
- THE EXACT EQUIVALENCE CHAIN (new in-file link, rest by
  application): `canonicalPanel143_iff_bsetCover143`
  (Mint142), `canonicalPanel143_iff_pointwise143`
  (Mint142), `canonicalPanel143_iff_perCoinGate143`
  (via Mint141's `pointwise141_iff_perCoinGate141`),
  `canonicalPanel143_iff_restrictedGate143` (via Mint141
  `restrictedGate141_iff_perCoinGate141`) — so the
  reconciliation, if it existed, would be exactly the
  per-coin/restricted field, no more and no less.
  `coinCanon143_of_bsetCover143`,
  `pointwise143_of_pair143` —
  `CoinCanon143 ∧ BsetCover143 ⇒ Pointwise143`.
- THE BUDGET REGIME (carried, fixed sliderule):
  `perCoinGate143_of_budget` (Mint141's seven-level
  `dfunBound141`), `dfunLower143`, `degreeAbsorption143`
  / `degreeBudget143` at `Dfun89`.
- MINT54 COMPOSITION (by application):
  `construction143`, `recursive143`, `assemblyVia54_143`,
  `onestep143_of_pointwise143`,
  `recursive143_of_canonicalPanel143`,
  `assembly143_of_canonicalPanel143`,
  `sharp143_of_canonicalPanel143`,
  `tilde143_of_canonicalPanel143`,
  `synthesis143_of_canonicalPanel143`.
- REFUTATIONS CARRIED: `not_perCoinSelector143`
  (Mint116), `not_fullRange143` (Mint123),
  `not_windowWidth143` (Mint139).  `mint143_verdict`
  bundles the conjunction.

**Named sub-field (not discharged).** `CanonicalPanel143`
(= `Mint142.CanonicalPanel142`): a `Dfun89`-bounded family
over `Fin (RrCanon n)` covering every window-good
canonical coin and reading `thrBit` on every band-good
canonical coin the cover reaches — proved here to be
*exactly* `BsetCover143`, `Pointwise143`,
`PerCoinGate143` and `RestrictedGate143`.  The isolated
remaining step is the existence of the morphism data
itself, `CoinFamilyMorphism143` (existential form, NOT
discharged); equivalently the transport
`CoinTransport143` (= `PanelCoinMismatch142`).  Per the
fixed-sliderule constraint the tolerance mismatch
(`ε` vs `ε/2`, gap `ε/2 > 0`) is a NAMED REFUSAL, not a
re-anchoring: this mint widens nothing (degree/tolerance
budget, `Dfun` numeral, window unchanged), and the
`ε/2` exact gate per canonical coin is exhibited nowhere
in this loop.  (Mint139 refuted the numeric route,
Mint140 the import route; both carried unchanged.)

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-143 -Command "cd PvNP-Lean\lean;
  lake env lean -R . FrontierB3bMint143.lean -o
  FrontierB3bMint143.olean"` (workdir `decode`) —
  `BUILD-END owner=mint-143 EXIT=0`, 0 errors,
  0 warnings.  (No `sorry`/`admit`/`axiom` declarations
  in the file; the only axiom touches are `#print axioms`
  lines.)
- Dependency oleans: `lean/FrontierB3bMint142.olean` and
  `lean/FrontierB3bMint141.olean` were already present in
  the `lean/` tree; no dependency build needed — only
  in-repo Mint files were used.  Only
  `lean/FrontierB3bMint143.lean` and this paper created;
  no sister `FrontierB3bMint*.lean` files edited
  (pre-existing unrelated modified/untracked files left
  alone); no `.olean` committed.
- `#print axioms` (42 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_143 attempts
  `CanonicalPanel142` (the panel coin-family mismatch:
  `Fin Rr` existential-`σOf` `ε` vs `Fin (RrCanon n)`
  `σOfCanon` `ε/2`).  Outcome: the coin-family morphism
  is formalized exactly (`CoinMorphism143`:
  `φ`, `P r j = Q (φ r) j`, `σOf r = σOfCanon n (φ r)`)
  and its conditional transfer is discharged
  (`morphism_*_transfer143`) — degree and reading
  transfer at the SAME tolerance `ε`, so the morphism
  cannot manufacture `ε/2` or clear the strictly positive
  fractional bad mass (`panelFractionPositive143`).
  Tolerance bookkeeping is exact and irreducible
  (`ε − ε/2 = ε/2 > 0`); the mismatch stays a NAMED
  REFUSAL (`CoinTransport143`), no budget/numeral/window
  re-anchored.  The residue is re-isolated as
  `CanonicalPanel143` (proved equivalent to
  `BsetCover143`, `Pointwise143`, `PerCoinGate143`,
  `RestrictedGate143`); the single remaining step is the
  existence of the morphism data / exact `ε/2` gate per
  canonical coin.  Selector, full-range, numeric-width
  (Mint139) and import (Mint140) routes remain
  refuted/countered.

## Tier B open-field list (updated)

1. `CanonicalPanel143` (= `CanonicalPanel142` =
   `BsetCover143` = `CoinCanon143` = `Pointwise143` =
   `PerCoinGate143` = `RestrictedGate143` = … =
   `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) —
   the minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j` reading
   pointwise on window-good coins at `ε/2`.  Mint_143
   discharges the morphism transfer (at `ε`, unchanged),
   the tolerance bookkeeping, the wiring, and the budget
   regime (`n ≤ dfunBound141 n ε`, fixed sliderule); the
   transport `CoinTransport143` (fractional panel at `ε`
   on `Fin Rr` with existential `σOf` ⇒ canonical panel
   at `ε/2` on `Fin (RrCanon n)` with `σOfCanon`) is the
   named refusal.
2. `WindowWidth125` — numeric degree budget REFUTED at
   `(10,1/8)` by mint_139 (`¬ WindowWidth139`, carried
   as `not_windowWidth143`).
3. `ProductCoin143` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin142` = `ProductCoin126` = `ProductCoin124`) —
   the selector-free panel sufficient condition
   (chain-connected in mint_117–143; residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
