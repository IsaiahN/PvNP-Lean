# Loop frontierb3b_mint_141: `RestrictedGate134` (panel molecule exactness) attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–140.  Mint126 exhibited the canonical
coin coverage (`canonCoverSet126 := WindowGood112 · (ε/2)`,
bad fraction `≤ ε/4` unconditionally) and proved the exact
equivalence `BsetCover126 ↔ Pointwise126`, so Mint125's
two-field residue (`CoinCanon125` + `BsetCover125`) is one
field: the pointwise per-coin gate existence
(`Mint112.PointwiseOnWindow112`).  Mint134 isolated that
field as `RestrictedGate134` (≡ `PerCoinGate134`) and
discharged it at `j = 0`, at `j > n`, below `n = 10`, and
in the explicit six-level budget regime.  This mint
attacks `RestrictedGate134` again, strengthens the
explicit budget to a seven-level bound, re-exhibits the
canonical coverage and the selector-free panel at the
new level, and re-isolates the exact minimal residue.
It does not close the pointwise field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate141`

`lean/FrontierB3bMint141.lean` (`FrontierB3bMint.Mint141`;
imports `FrontierB3bMint134`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**What was discharged.**

- THE SEVEN-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower141` — `dfunBound141 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound141 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ +
  3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
  9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
  27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
  81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
  243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉ +
  729·⌈√((n/1000000)·(ln(1/(((((((ε/4)/4)/4)/4)/4)/4))+30))⌉`
  for `n ≥ 10000000` and Mint134's six-level bound
  below `10000000`, directly from `Mint89.Dfun89_eq_ge`
  six times plus `dfunLower129` at the sub-step
  `((((((n/10)/10)/10)/10)/10)/10,
  ((((((ε/4)/4)/4)/4)/4)/4)` (with
  `((((((n/10)/10)/10)/10)/10)/10 = n/1000000`).
  `dfunBound141_ge_134` records domination over the
  six-level bound; `dfunBound141_ge_sqrt` domination over
  the `√` bound.
- THE SEVEN-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate141_of_budget` — wherever
  `n ≤ dfunBound141 n ε` holds, the full-range gate
  (degree `≤ n`) is `Dfun89`-bounded and witnesses the
  per-coin gate for every coin — a strictly stronger
  checkable sufficient condition than Mint134's
  six-level budget when `n ≥ 10000000`.
  `budget141_le_Dfun` and
  `perCoinGate141_of_budget134` (Mint134's budget
  regime recovered) record the implications.  Also
  `perCoinGate141_of_sqrtBudget` (Mint129's `√`-budget
  recovered from the seven-level bound).
- THE CANONICAL COIN COVERAGE (carried from Mint126):
  `canonicalCoverage141` (window-good fraction
  `≥ 1 − ε/2` over the canonical coins, unconditionally),
  `canonCover141` (the exhibited cover
  `WindowGood112 · (ε/2)`, cover definitional, bad
  fraction `≤ ε/4`), and `coinCanonFractions141`
  (all three `CoinCanon125` fraction bounds: Bset
  `≤ ε/4`, both canonical tails at `ε/2` `≤ (ε/2)/4`).
  This is the `cover = WindowGood112 · (ε/2) → bad ≤ ε/4`
  exhibit required for the CoinCanon126 + BsetCover126
  attempt; by Mint126's exact equivalence it is exactly
  the cover half of both fields.
- THE SELECTOR-FREE PANEL (carried from Mint124/126):
  `panelFamily141` / `panelFamily_degree141` — the
  uniform family `P r j = ComposedGate74 (A r j) (B r j)
  (G r j)` at degree `≤ Dfun89 n ε`, reading `thrBit j x`
  on `(¬BandBad75) ∩ Bset` over the panel's `σOf`.
  Its upgrade to exact reading on every window-good
  canonical coin at `Dfun89` budget is exactly
  `Pointwise141` (≡ `BsetCover141` by Mint126).
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero141` (Mint134/Mint129).
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt141` (Mint134).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate141_base` (Mint134).
- FULL-RANGE GATE (carried): `fullRangeGate141`
  (Mint134/Mint129).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate141`, `windowWeightBand141` (Mint134).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption141` / `degreeBudget141` (Mint134).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate141_iff_perCoinGate141` —
  `RestrictedGate141 ↔ PerCoinGate141`.  The backward
  direction is a case split over the discharged regimes
  (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  seven-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.  The monotone
  bridge `restrictedGate141_of_restrictedGate134`
  records that the seven-level outside-budget
  hypothesis entails Mint134's
  (`dfunBound141_ge_134`), so the seven-level regime
  is a strictly wider discharged region.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise141_iff_perCoinGate141`, both directions
  (Mint134).
- MINT54 COMPOSITION (by application):
  `onestep141_of_pointwise141`,
  `canonical141_of_pointwise141`, `construction141`,
  `recursive141`, `assemblyVia54_141`,
  `recursive141_of_pointwise141`,
  `assembly141_of_pointwise141`,
  `recursive141_of_perCoinGate141`,
  `assembly141_of_perCoinGate141`,
  `sharp141_of_perCoinGate141`,
  `tilde141_of_perCoinGate141`,
  `synthesis141_of_perCoinGate141`, plus
  `sharp141_of_restrictedGate141`,
  `recursive141_of_restrictedGate141`,
  `assembly141_of_restrictedGate141`,
  `tilde141_of_restrictedGate141`,
  `synthesis141_of_restrictedGate141`.
- REFUTATIONS CARRIED: `not_perCoinSelector141`
  (Mint116), `not_fullRange141` (Mint123).
  `mint141_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate141`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound141 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate141_iff_perCoinGate141`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound141 n ε`
(seven-level budget, strengthening Mint134's six-level
budget for `n ≥ 10000000`), at `j = 0`, at `j > n`, and
below `n = 10`.  What remains is the middle thresholds
at large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange141`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand141`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.  Mint139 additionally REFUTED the numeric
lane (`¬ WindowWidth139` at `(10,1/8)`), so the width
bound is not a route to this field either; Mint140
showed the import route refuted (rows (i)–(v) banked,
(vi) genuinely missing).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-141 -Command "cd PvNP-Lean\lean; lake env
  lean -R . FrontierB3bMint141.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-141 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: the `.lake/build` tree was empty;
  built via the wrapper first with the same command on
  `FrontierB3bMint134.lean` (`EXIT=0`, trio axioms,
  not committed) — only in-repo Mint files.  Only
  `lean/FrontierB3bMint141.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (51 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower141`,
  `dfunBound141_ge_134`, `perCoinGate141_of_budget`,
  `restrictedGate141_of_restrictedGate134`,
  `restrictedGate141_of_perCoinGate141` and
  `perCoinGate141_of_restrictedGate141` are proved
  in-file (`Mint89.Dfun89_eq_ge` six times +
  `dfunLower129` at the 6-deep sub-step / case split
  over Mint134's discharged regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_141 attacks
  `RestrictedGate134` (the panel molecule exactness
  upgrade of Mint124/125/126 — canonical panel +
  Bset-cover ⇒ pointwise reading).  Outcome: the
  explicit budget is strengthened to a seven-level
  bound (unrolling six `Dfun89` steps:
  `dfunBound141 ≤ Dfun89`, hence the full-range gate
  closes the per-coin field wherever
  `n ≤ dfunBound141 n ε`, strictly beyond Mint134's
  six-level budget for `n ≥ 10000000`), the canonical
  coin coverage is exhibited (`canonCoverSet126`,
  cover definitional, bad fraction `≤ ε/4`;
  window-good fraction `≥ 1 − ε/2`; three
  `CoinCanon125` fractions), the selector-free panel
  family is carried at degree `≤ Dfun89`, and the
  residue is re-isolated in its exact minimal form
  `RestrictedGate141` (proved equivalent to
  `PerCoinGate141` by a case split over the `j = 0` /
  `j > n` / budget regimes).  The Mint54 composition
  is discharged as a conditional on the narrowed
  field (sharp AW15, Tilde, corrected CAPP).  The
  single remaining step is a selector-free
  `Dfun89`-bounded gate per canonical coin reading
  `thrBit` on every window-good `x` at `1 ≤ j ≤ n`,
  `n ≥ 10`, outside the seven-level budget regime.
  Selector, full-range, numeric-width (Mint139) and
  import (Mint140) routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate141` (= `PerCoinGate141` =
   `PerCoinGate134` = `PerCoinGate133` = `PerCoinGate132`
   = `PerCoinGate131` = `PerCoinGate130` = `PerCoinGate129`
   = `PerCoinGate128` = `PerCoinGate127` = `Pointwise141`
   = `Pointwise134` = `Pointwise133` = `Pointwise132` =
   `Pointwise131` = `Pointwise130` = `Pointwise129`
   = `Pointwise128` = `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover141` =
   `BsetCover126` = `BsetCover125` = alias
   `UniformPointwise125` = `RemainingField_Absence_AW15Construction`
   (Mint140)) — the minimal exact remaining step: one
   `Dfun89`-bounded gate per canonical coin `r` and
   threshold `j` reading pointwise on window-good
   coins.  Mint_141 discharges it at `j = 0`, at
   `j > n`, below `n = 10`, and in the explicit
   seven-level budget regime `n ≤ dfunBound141 n ε`
   (new lower bound `dfunLower141`, strengthening
   Mint134's six-level budget for `n ≥ 10000000`).
   The remaining gate must interpolate where the
   window moves with `x` (mint_127's band) at
   `Dfun89` budget — selector-free and analytic, not
   a reduction gap.  Mint_140 proved no import
   inhabitant exists in closure(Γ).
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   REFUTED at `(10,1/8)` by mint_139
   (`¬ WindowWidth139`).  Even if closed, the per-`x`
   gate (`perXGate141`) does not yield
   `RestrictedGate141`.
3. `ProductCoin141` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin126` = `ProductCoin124`) — the
   selector-free panel sufficient condition
   (chain-connected in mint_117–141; mint_124
   exhibits its uniform family explicitly via
   `panelFamily124`; mint_125–141 decomposed its
   exactness upgrade; residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
