# Loop frontierb3b_mint_132: `RestrictedGate131` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–131.  Mint131 isolated `RestrictedGate131`
(≡ `PerCoinGate131` ≡ `Pointwise126`) and discharged it at
`j = 0`, at `j > n`, below `n = 10`, and in the explicit
three-level budget regime `n ≤ dfunBound131 n ε`.  This mint
attacks `RestrictedGate131` again, strengthens the explicit
budget to a four-level bound, and re-isolates the exact
minimal residue.  It does not close the pointwise field.
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate132`

`lean/FrontierB3bMint132.lean` (`FrontierB3bMint.Mint132`;
imports `FrontierB3bMint131`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**What was discharged.**

- THE FOUR-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower132` — `dfunBound132 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound132 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ +
  3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
  9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
  27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉` for
  `n ≥ 10000` and Mint131's three-level bound below
  `10000`, directly from `Mint89.Dfun89_eq_ge` three
  times plus `dfunLower129` at the sub-step
  `(((n/10)/10)/10, ((ε/4)/4)/4)` (with
  `((n/10)/10)/10 = n/1000`).  `dfunBound132_ge_131`
  records domination over the three-level bound;
  `dfunBound132_ge_sqrt` domination over the `√` bound.
- THE FOUR-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate132_of_budget` — wherever
  `n ≤ dfunBound132 n ε` holds, the full-range gate
  (degree `≤ n`) is `Dfun89`-bounded and witnesses the
  per-coin gate for every coin — a strictly stronger
  checkable sufficient condition than Mint131's
  three-level budget when `n ≥ 10000`.  `budget132_le_Dfun`
  and `perCoinGate132_of_budget131` (Mint131's budget
  regime recovered) record the implications.  Also
  `perCoinGate132_of_sqrtBudget` (Mint129's `√`-budget
  recovered from the four-level bound).
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero132` (Mint131/Mint129).
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt132` (Mint131).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate132_base` (Mint131).
- FULL-RANGE GATE (carried): `fullRangeGate132`
  (Mint131/Mint129).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate132`, `windowWeightBand132` (Mint131).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption132` / `degreeBudget132` (Mint131).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate132_iff_perCoinGate132` —
  `RestrictedGate132 ↔ PerCoinGate132`.  The backward
  direction is a case split over the discharged regimes
  (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  four-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.  The monotone
  bridge `restrictedGate132_of_restrictedGate131`
  records that the four-level outside-budget
  hypothesis entails Mint131's
  (`dfunBound132_ge_131`), so the four-level regime
  is a strictly wider discharged region.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise132_iff_perCoinGate132`, both directions
  (Mint131).
- MINT54 COMPOSITION (by application):
  `onestep132_of_pointwise132`,
  `canonical132_of_pointwise132`, `construction132`,
  `recursive132`, `assemblyVia54_132`,
  `recursive132_of_pointwise132`,
  `assembly132_of_pointwise132`,
  `recursive132_of_perCoinGate132`,
  `assembly132_of_perCoinGate132`,
  `sharp132_of_perCoinGate132`,
  `tilde132_of_perCoinGate132`,
  `synthesis132_of_perCoinGate132`, plus
  `sharp132_of_restrictedGate132`,
  `recursive132_of_restrictedGate132`,
  `assembly132_of_restrictedGate132`,
  `tilde132_of_restrictedGate132`,
  `synthesis132_of_restrictedGate132`.
- REFUTATIONS CARRIED: `not_perCoinSelector132`
  (Mint116), `not_fullRange132` (Mint123).
  `mint132_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate132`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound132 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate132_iff_perCoinGate132`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound132 n ε`
(four-level budget, strengthening Mint131's three-level
budget for `n ≥ 10000`), at `j = 0`, at `j > n`, and
below `n = 10`.  What remains is the middle thresholds
at large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange132`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand132`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-132 -Command "cd lean; lake env
  lean -R . FrontierB3bMint132.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-132 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint131.olean` was
  missing; built via the wrapper with
  `lake env lean -R . -o FrontierB3bMint131.olean
  FrontierB3bMint131.lean` (`EXIT=0`, trio axioms) and
  copied into `lean/.lake/build/lib/lean/` (not
  committed; the loose `lean/FrontierB3bMint131.olean`
  build output deleted).  All other dependencies
  (mint-130/129/128/88/89 chains) were already built.
  Only `lean/FrontierB3bMint132.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited (pre-existing unrelated untracked/modified
  files left alone); no `.olean` committed.
- `#print axioms` (46 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower132`,
  `dfunBound132_ge_131`, `perCoinGate132_of_budget`,
  `restrictedGate132_of_restrictedGate131`,
  `restrictedGate132_of_perCoinGate132` and
  `perCoinGate132_of_restrictedGate132` are proved
  in-file (`Mint89.Dfun89_eq_ge` three times +
  `dfunLower129` at `(((n/10)/10)/10, ((ε/4)/4)/4)` /
  case split over Mint131's discharged regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_132 attacks
  `RestrictedGate131`.  Outcome: the explicit budget is
  strengthened to a four-level bound (unrolling three
  `Dfun89` steps: `dfunBound132 ≤ Dfun89`, hence the
  full-range gate closes the per-coin field wherever
  `n ≤ dfunBound132 n ε`, strictly beyond Mint131's
  three-level budget for `n ≥ 10000`), and the residue is
  re-isolated in its exact minimal form `RestrictedGate132`
  (proved equivalent to `PerCoinGate132` by a case
  split over the `j = 0` / `j > n` / budget regimes).
  The Mint54 composition is discharged as a
  conditional on the narrowed field (sharp AW15,
  Tilde, corrected CAPP).  The single remaining step
  is a selector-free `Dfun89`-bounded gate per
  canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the four-level budget regime.  Selector and
  full-range routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate132` (= `PerCoinGate132` =
   `PerCoinGate131` = `PerCoinGate130` = `PerCoinGate129`
   = `PerCoinGate128` = `PerCoinGate127` =
   `Pointwise132` = `Pointwise131` = `Pointwise130` =
   `Pointwise129` = `Pointwise128` = `Pointwise127` =
   `Pointwise126` = `Mint112.PointwiseOnWindow112` =
   `BsetCover126` = `BsetCover125` = alias
   `UniformPointwise125`) — the minimal exact remaining
   step: one `Dfun89`-bounded gate per canonical coin
   `r` and threshold `j` reading pointwise on
   window-good coins.  Mint_132 discharges it at
   `j = 0`, at `j > n`, below `n = 10`, and in the
   explicit four-level budget regime
   `n ≤ dfunBound132 n ε` (new lower bound
   `dfunLower132`, strengthening Mint131's three-level
   budget for `n ≥ 10000`).  The remaining gate must
   interpolate where the window moves with `x`
   (mint_127's band) at `Dfun89` budget — selector-free
   and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (mint_132's four-level lower bound `dfunLower132`
   now reaches `⌈√(n·(ln(1/ε)+30))⌉ +
   3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
   9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
   27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉` for
   `n ≥ 10000`, still below the `2δn + 2` width at
   the usual scale).  Even if closed, the per-`x`
   gate (`perXGate132`) does not yield
   `RestrictedGate132`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–132; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–132 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
