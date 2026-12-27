# Loop frontierb3b_mint_131: `RestrictedGate130` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–130.  Mint130 isolated `RestrictedGate130`
(≡ `PerCoinGate129` ≡ `Pointwise126`) and discharged it at
`j = 0`, at `j > n`, below `n = 10`, and in the explicit
two-level budget regime `n ≤ dfunBound130 n ε`.  This mint
attacks `RestrictedGate130` again, strengthens the explicit
budget to a three-level bound, and re-isolates the exact
minimal residue.  It does not close the pointwise field.
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate131`

`lean/FrontierB3bMint131.lean` (`FrontierB3bMint.Mint131`;
imports `FrontierB3bMint130`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**What was discharged.**

- THE THREE-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower131` — `dfunBound131 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound131 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ +
  3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
  9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉` for `n ≥ 1000`
  and Mint130's two-level bound below `1000`, directly
  from `Mint89.Dfun89_eq_ge` twice plus `dfunLower129`
  at the sub-step `((n/10)/10, (ε/4)/4)` (with
  `(n/10)/10 = n/100`).  `dfunBound131_ge_130` records
  domination over the two-level bound;
  `dfunBound131_ge_sqrt` domination over the `√` bound.
- THE THREE-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate131_of_budget` — wherever
  `n ≤ dfunBound131 n ε` holds, the full-range gate
  (degree `≤ n`) is `Dfun89`-bounded and witnesses the
  per-coin gate for every coin — a strictly stronger
  checkable sufficient condition than Mint130's
  two-level budget when `n ≥ 1000`.  `budget131_le_Dfun`
  and `perCoinGate131_of_budget130` (Mint130's budget
  regime recovered) record the implications.  Also
  `perCoinGate131_of_sqrtBudget` (Mint129's `√`-budget
  recovered from the three-level bound).
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero131` (Mint130/Mint129).
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt131` (Mint130).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate131_base` (Mint130).
- FULL-RANGE GATE (carried): `fullRangeGate131`
  (Mint130/Mint129).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate131`, `windowWeightBand131` (Mint130).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption131` / `degreeBudget131` (Mint130).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate131_iff_perCoinGate131` —
  `RestrictedGate131 ↔ PerCoinGate131`.  The backward
  direction is a case split over the discharged regimes
  (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  three-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.  The monotone
  bridge `restrictedGate131_of_restrictedGate130`
  records that the three-level outside-budget
  hypothesis entails Mint130's
  (`dfunBound131_ge_130`), so the three-level regime
  is a strictly wider discharged region.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise131_iff_perCoinGate131`, both directions
  (Mint130).
- MINT54 COMPOSITION (by application):
  `onestep131_of_pointwise131`,
  `canonical131_of_pointwise131`, `construction131`,
  `recursive131`, `assemblyVia54_131`,
  `recursive131_of_pointwise131`,
  `assembly131_of_pointwise131`,
  `recursive131_of_perCoinGate131`,
  `assembly131_of_perCoinGate131`,
  `sharp131_of_perCoinGate131`,
  `tilde131_of_perCoinGate131`,
  `synthesis131_of_perCoinGate131`, plus
  `sharp131_of_restrictedGate131`,
  `recursive131_of_restrictedGate131`,
  `assembly131_of_restrictedGate131`,
  `tilde131_of_restrictedGate131`,
  `synthesis131_of_restrictedGate131`.
- REFUTATIONS CARRIED: `not_perCoinSelector131`
  (Mint116), `not_fullRange131` (Mint123).
  `mint131_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate131`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound131 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate131_iff_perCoinGate131`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound131 n ε`
(three-level budget, strengthening Mint130's two-level
budget for `n ≥ 1000`), at `j = 0`, at `j > n`, and
below `n = 10`.  What remains is the middle thresholds
at large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange131`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand131`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-131 -Command "cd lean; lake env
  lean -R . FrontierB3bMint131.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-131 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint130.olean` was
  missing; built via the wrapper with
  `lake env lean -R . -o FrontierB3bMint130.olean
  FrontierB3bMint130.lean` (`EXIT=0`, trio axioms) and
  copied into `lean/.lake/build/lib/lean/` (not
  committed; the loose `lean/FrontierB3bMint130.olean`
  build output deleted).  All other dependencies
  (mint-129/128/88/89 chains) were already built.
  Only `lean/FrontierB3bMint131.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (46 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower131`,
  `dfunBound131_ge_130`, `perCoinGate131_of_budget`,
  `restrictedGate131_of_restrictedGate130`,
  `restrictedGate131_of_perCoinGate131` and
  `perCoinGate131_of_restrictedGate131` are proved
  in-file (`Mint89.Dfun89_eq_ge` twice +
  `dfunLower129` at `((n/10)/10, (ε/4)/4)` / case split
  over Mint130's discharged regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_131 attacks
  `RestrictedGate130`.  Outcome: the explicit budget is
  strengthened to a three-level bound (unrolling two
  `Dfun89` steps: `dfunBound131 ≤ Dfun89`, hence the
  full-range gate closes the per-coin field wherever
  `n ≤ dfunBound131 n ε`, strictly beyond Mint130's
  two-level budget for `n ≥ 1000`), and the residue is
  re-isolated in its exact minimal form `RestrictedGate131`
  (proved equivalent to `PerCoinGate131` by a case
  split over the `j = 0` / `j > n` / budget regimes).
  The Mint54 composition is discharged as a
  conditional on the narrowed field (sharp AW15,
  Tilde, corrected CAPP).  The single remaining step
  is a selector-free `Dfun89`-bounded gate per
  canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the three-level budget regime.  Selector and
  full-range routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate131` (= `PerCoinGate131` =
   `PerCoinGate130` = `PerCoinGate129` = `PerCoinGate128`
   = `PerCoinGate127` = `Pointwise131` = `Pointwise130`
   = `Pointwise129` = `Pointwise128` = `Pointwise127` =
   `Pointwise126` = `Mint112.PointwiseOnWindow112` =
   `BsetCover126` = `BsetCover125` = alias
   `UniformPointwise125`) — the minimal exact remaining
   step: one `Dfun89`-bounded gate per canonical coin
   `r` and threshold `j` reading pointwise on
   window-good coins.  Mint_131 discharges it at
   `j = 0`, at `j > n`, below `n = 10`, and in the
   explicit three-level budget regime
   `n ≤ dfunBound131 n ε` (new lower bound
   `dfunLower131`, strengthening Mint130's two-level
   budget for `n ≥ 1000`).  The remaining gate must
   interpolate where the window moves with `x`
   (mint_127's band) at `Dfun89` budget — selector-free
   and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (mint_131's three-level lower bound `dfunLower131`
   now reaches `⌈√(n·(ln(1/ε)+30))⌉ +
   3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
   9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉` for
   `n ≥ 1000`, still below the `2δn + 2` width at
   the usual scale).  Even if closed, the per-`x`
   gate (`perXGate131`) does not yield
   `RestrictedGate131`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–131; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–131 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
