# Loop frontierb3b_mint_133: `RestrictedGate132` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–132.  Mint132 isolated `RestrictedGate132`
(≡ `PerCoinGate132` ≡ `Pointwise126`) and discharged it at
`j = 0`, at `j > n`, below `n = 10`, and in the explicit
four-level budget regime `n ≤ dfunBound132 n ε`.  This mint
attacks `RestrictedGate132` again, strengthens the explicit
budget to a five-level bound, and re-isolates the exact
minimal residue.  It does not close the pointwise field.
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate133`

`lean/FrontierB3bMint133.lean` (`FrontierB3bMint.Mint133`;
imports `FrontierB3bMint132`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**What was discharged.**

- THE FIVE-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower133` — `dfunBound133 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound133 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ +
  3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
  9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
  27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
  81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉` for
  `n ≥ 100000` and Mint132's four-level bound below
  `100000`, directly from `Mint89.Dfun89_eq_ge` four
  times plus `dfunLower129` at the sub-step
  `((((n/10)/10)/10)/10, (((ε/4)/4)/4)/4)` (with
  `(((n/10)/10)/10)/10 = n/10000`).  `dfunBound133_ge_132`
  records domination over the four-level bound;
  `dfunBound133_ge_sqrt` domination over the `√` bound.
- THE FIVE-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate133_of_budget` — wherever
  `n ≤ dfunBound133 n ε` holds, the full-range gate
  (degree `≤ n`) is `Dfun89`-bounded and witnesses the
  per-coin gate for every coin — a strictly stronger
  checkable sufficient condition than Mint132's
  four-level budget when `n ≥ 100000`.  `budget133_le_Dfun`
  and `perCoinGate133_of_budget132` (Mint132's budget
  regime recovered) record the implications.  Also
  `perCoinGate133_of_sqrtBudget` (Mint129's `√`-budget
  recovered from the five-level bound).
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero133` (Mint132/Mint129).
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt133` (Mint132).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate133_base` (Mint132).
- FULL-RANGE GATE (carried): `fullRangeGate133`
  (Mint132/Mint129).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate133`, `windowWeightBand133` (Mint132).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption133` / `degreeBudget133` (Mint132).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate133_iff_perCoinGate133` —
  `RestrictedGate133 ↔ PerCoinGate133`.  The backward
  direction is a case split over the discharged regimes
  (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  five-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.  The monotone
  bridge `restrictedGate133_of_restrictedGate132`
  records that the five-level outside-budget
  hypothesis entails Mint132's
  (`dfunBound133_ge_132`), so the five-level regime
  is a strictly wider discharged region.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise133_iff_perCoinGate133`, both directions
  (Mint132).
- MINT54 COMPOSITION (by application):
  `onestep133_of_pointwise133`,
  `canonical133_of_pointwise133`, `construction133`,
  `recursive133`, `assemblyVia54_133`,
  `recursive133_of_pointwise133`,
  `assembly133_of_pointwise133`,
  `recursive133_of_perCoinGate133`,
  `assembly133_of_perCoinGate133`,
  `sharp133_of_perCoinGate133`,
  `tilde133_of_perCoinGate133`,
  `synthesis133_of_perCoinGate133`, plus
  `sharp133_of_restrictedGate133`,
  `recursive133_of_restrictedGate133`,
  `assembly133_of_restrictedGate133`,
  `tilde133_of_restrictedGate133`,
  `synthesis133_of_restrictedGate133`.
- REFUTATIONS CARRIED: `not_perCoinSelector133`
  (Mint116), `not_fullRange133` (Mint123).
  `mint133_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate133`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound133 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate133_iff_perCoinGate133`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound133 n ε`
(five-level budget, strengthening Mint132's four-level
budget for `n ≥ 100000`), at `j = 0`, at `j > n`, and
below `n = 10`.  What remains is the middle thresholds
at large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange133`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand133`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-133 -Command "cd lean; lake env
  lean -R . FrontierB3bMint133.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-133 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint132.olean` was
  missing; built via the wrapper with
  `lake env lean -R . -o FrontierB3bMint132.olean
  FrontierB3bMint132.lean` (`EXIT=0`, trio axioms) and
  copied into `lean/.lake/build/lib/lean/` (not
  committed; the loose `lean/FrontierB3bMint132.olean`
  build output deleted).  All other dependencies
  (mint-131/130/129/128/88/89 chains) were already built.
  Only `lean/FrontierB3bMint133.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (46 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower133`,
  `dfunBound133_ge_132`, `perCoinGate133_of_budget`,
  `restrictedGate133_of_restrictedGate132`,
  `restrictedGate133_of_perCoinGate133` and
  `perCoinGate133_of_restrictedGate133` are proved
  in-file (`Mint89.Dfun89_eq_ge` four times +
  `dfunLower129` at
  `((((n/10)/10)/10)/10, (((ε/4)/4)/4)/4)` / case split
  over Mint132's discharged regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_133 attacks
  `RestrictedGate132`.  Outcome: the explicit budget is
  strengthened to a five-level bound (unrolling four
  `Dfun89` steps: `dfunBound133 ≤ Dfun89`, hence the
  full-range gate closes the per-coin field wherever
  `n ≤ dfunBound133 n ε`, strictly beyond Mint132's
  four-level budget for `n ≥ 100000`), and the residue is
  re-isolated in its exact minimal form `RestrictedGate133`
  (proved equivalent to `PerCoinGate133` by a case
  split over the `j = 0` / `j > n` / budget regimes).
  The Mint54 composition is discharged as a
  conditional on the narrowed field (sharp AW15,
  Tilde, corrected CAPP).  The single remaining step
  is a selector-free `Dfun89`-bounded gate per
  canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the five-level budget regime.  Selector and
  full-range routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate133` (= `PerCoinGate133` =
   `PerCoinGate132` = `PerCoinGate131` =
   `PerCoinGate130` = `PerCoinGate129` =
   `PerCoinGate128` = `PerCoinGate127` =
   `Pointwise133` = `Pointwise132` = `Pointwise131` =
   `Pointwise130` = `Pointwise129` = `Pointwise128` =
   `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) — the
   minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j`
   reading pointwise on window-good coins.  Mint_133
   discharges it at `j = 0`, at `j > n`, below `n = 10`,
   and in the explicit five-level budget regime
   `n ≤ dfunBound133 n ε` (new lower bound
   `dfunLower133`, strengthening Mint132's four-level
   budget for `n ≥ 100000`).  The remaining gate must
   interpolate where the window moves with `x`
   (mint_127's band) at `Dfun89` budget — selector-free
   and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (mint_133's five-level lower bound `dfunLower133`
   now reaches `⌈√(n·(ln(1/ε)+30))⌉ +
   3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
   9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
   27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
   81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`
   for `n ≥ 100000`, still below the `2δn + 2` width
   at the usual scale).  Even if closed, the per-`x`
   gate (`perXGate133`) does not yield
   `RestrictedGate133`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–133; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–133 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
