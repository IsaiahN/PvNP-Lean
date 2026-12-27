# Loop frontierb3b_mint_134: `RestrictedGate133` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–133.  Mint133 isolated `RestrictedGate133`
(≡ `PerCoinGate133` ≡ `Pointwise126`) and discharged it at
`j = 0`, at `j > n`, below `n = 10`, and in the explicit
five-level budget regime `n ≤ dfunBound133 n ε`.  This mint
attacks `RestrictedGate133` again, strengthens the explicit
budget to a six-level bound, and re-isolates the exact
minimal residue.  It does not close the pointwise field.
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate134`

`lean/FrontierB3bMint134.lean` (`FrontierB3bMint.Mint134`;
imports `FrontierB3bMint133`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**What was discharged.**

- THE SIX-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower134` — `dfunBound134 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound134 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ +
  3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
  9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
  27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
  81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
  243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉` for
  `n ≥ 1000000` and Mint133's five-level bound below
  `1000000`, directly from `Mint89.Dfun89_eq_ge` five
  times plus `dfunLower129` at the sub-step
  `((((((n/10)/10)/10)/10)/10, (((((ε/4)/4)/4)/4)/4)` (with
  `((((n/10)/10)/10)/10)/10 = n/100000`).  `dfunBound134_ge_133`
  records domination over the five-level bound;
  `dfunBound134_ge_sqrt` domination over the `√` bound.
- THE SIX-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate134_of_budget` — wherever
  `n ≤ dfunBound134 n ε` holds, the full-range gate
  (degree `≤ n`) is `Dfun89`-bounded and witnesses the
  per-coin gate for every coin — a strictly stronger
  checkable sufficient condition than Mint133's
  five-level budget when `n ≥ 1000000`.  `budget134_le_Dfun`
  and `perCoinGate134_of_budget133` (Mint133's budget
  regime recovered) record the implications.  Also
  `perCoinGate134_of_sqrtBudget` (Mint129's `√`-budget
  recovered from the six-level bound).
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero134` (Mint133/Mint129).
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt134` (Mint133).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate134_base` (Mint133).
- FULL-RANGE GATE (carried): `fullRangeGate134`
  (Mint133/Mint129).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate134`, `windowWeightBand134` (Mint133).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption134` / `degreeBudget134` (Mint133).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate134_iff_perCoinGate134` —
  `RestrictedGate134 ↔ PerCoinGate134`.  The backward
  direction is a case split over the discharged regimes
  (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  six-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.  The monotone
  bridge `restrictedGate134_of_restrictedGate133`
  records that the six-level outside-budget
  hypothesis entails Mint133's
  (`dfunBound134_ge_133`), so the six-level regime
  is a strictly wider discharged region.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise134_iff_perCoinGate134`, both directions
  (Mint133).
- MINT54 COMPOSITION (by application):
  `onestep134_of_pointwise134`,
  `canonical134_of_pointwise134`, `construction134`,
  `recursive134`, `assemblyVia54_134`,
  `recursive134_of_pointwise134`,
  `assembly134_of_pointwise134`,
  `recursive134_of_perCoinGate134`,
  `assembly134_of_perCoinGate134`,
  `sharp134_of_perCoinGate134`,
  `tilde134_of_perCoinGate134`,
  `synthesis134_of_perCoinGate134`, plus
  `sharp134_of_restrictedGate134`,
  `recursive134_of_restrictedGate134`,
  `assembly134_of_restrictedGate134`,
  `tilde134_of_restrictedGate134`,
  `synthesis134_of_restrictedGate134`.
- REFUTATIONS CARRIED: `not_perCoinSelector134`
  (Mint116), `not_fullRange134` (Mint123).
  `mint134_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate134`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound134 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate134_iff_perCoinGate134`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound134 n ε`
(six-level budget, strengthening Mint133's five-level
budget for `n ≥ 1000000`), at `j = 0`, at `j > n`, and
below `n = 10`.  What remains is the middle thresholds
at large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange134`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand134`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-134 -Command "cd lean; lake env
  lean -R . FrontierB3bMint134.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-134 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `lean/.lake/build/lib/lean/FrontierB3bMint133.olean`
  was missing; built via the wrapper with
  `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint133.olean
  FrontierB3bMint133.lean` (`EXIT=0`, trio axioms, not
  committed).  All other dependencies
  (mint-132/131/130/129/128/88/89 chains) were already built.
  Only `lean/FrontierB3bMint134.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (46 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower134`,
  `dfunBound134_ge_133`, `perCoinGate134_of_budget`,
  `restrictedGate134_of_restrictedGate133`,
  `restrictedGate134_of_perCoinGate134` and
  `perCoinGate134_of_restrictedGate134` are proved
  in-file (`Mint89.Dfun89_eq_ge` five times +
  `dfunLower129` at
  `((((((n/10)/10)/10)/10)/10, (((((ε/4)/4)/4)/4)/4)` / case split
  over Mint133's discharged regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_134 attacks
  `RestrictedGate133`.  Outcome: the explicit budget is
  strengthened to a six-level bound (unrolling five
  `Dfun89` steps: `dfunBound134 ≤ Dfun89`, hence the
  full-range gate closes the per-coin field wherever
  `n ≤ dfunBound134 n ε`, strictly beyond Mint133's
  five-level budget for `n ≥ 1000000`), and the residue is
  re-isolated in its exact minimal form `RestrictedGate134`
  (proved equivalent to `PerCoinGate134` by a case
  split over the `j = 0` / `j > n` / budget regimes).
  The Mint54 composition is discharged as a
  conditional on the narrowed field (sharp AW15,
  Tilde, corrected CAPP).  The single remaining step
  is a selector-free `Dfun89`-bounded gate per
  canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the six-level budget regime.  Selector and
  full-range routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate134` (= `PerCoinGate134` =
   `PerCoinGate133` = `PerCoinGate132` =
   `PerCoinGate131` = `PerCoinGate130` =
   `PerCoinGate129` = `PerCoinGate128` = `PerCoinGate127` =
   `Pointwise134` = `Pointwise133` = `Pointwise132` =
   `Pointwise131` = `Pointwise130` = `Pointwise129` = `Pointwise128` =
   `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) — the
   minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j`
   reading pointwise on window-good coins.  Mint_134
   discharges it at `j = 0`, at `j > n`, below `n = 10`,
   and in the explicit six-level budget regime
   `n ≤ dfunBound134 n ε` (new lower bound
   `dfunLower134`, strengthening Mint133's five-level
   budget for `n ≥ 1000000`).  The remaining gate must
   interpolate where the window moves with `x`
   (mint_127's band) at `Dfun89` budget — selector-free
   and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (mint_134's six-level lower bound `dfunLower134`
   now reaches `⌈√(n·(ln(1/ε)+30))⌉ +
   3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
   9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
   27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
   81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
   243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉`
   for `n ≥ 1000000`, still below the `2δn + 2` width
   at the usual scale).  Even if closed, the per-`x`
   gate (`perXGate134`) does not yield
   `RestrictedGate134`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–134; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–134 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
