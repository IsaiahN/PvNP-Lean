# Loop frontierb3b_mint_130: `PerCoinGate129` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–129.  Mint129 isolated `PerCoinGate129`
(≡ `PerCoinGate128` ≡ `Pointwise126`) and discharged it at
`j = 0`, at `j > n`, below `n = 10`, and in the explicit
`√`-budget regime `n ≤ ⌈√(n·(ln(1/ε)+30))⌉`.  This mint
attacks `PerCoinGate129` again, strengthens the explicit
budget to a two-level bound, and narrows the residue to
its exact minimal form.  It does not close the pointwise
field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate130`

`lean/FrontierB3bMint130.lean` (`FrontierB3bMint.Mint130`;
imports `FrontierB3bMint129`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings
— see build receipt).

**What was discharged.**

- THE TWO-LEVEL `Dfun89` LOWER BOUND (new, in-file):
  `dfunLower130` — `dfunBound130 n ε ≤ Dfun89 n ε` for
  `n ≥ 10`, where `dfunBound130 n ε` is
  `⌈√(n·(ln(1/ε)+30))⌉ + 3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉`
  for `n ≥ 100` and the single-level bound below `100`,
  directly from `Mint89.Dfun89_eq_ge` plus
  `dfunLower129` at the sub-step `(n/10, ε/4)`.
  `dfunBound130_ge_sqrt` records domination over the
  `√` bound.  The library previously had only the
  single-level lower bound.
- THE TWO-LEVEL BUDGET REGIME (new, in-file):
  `perCoinGate130_of_budget` — wherever
  `n ≤ dfunBound130 n ε` holds, the full-range gate
  (degree `≤ n`, Mint128/Mint88 unrestricted engine)
  is `Dfun89`-bounded and witnesses the per-coin gate
  for every coin — a strictly stronger checkable
  sufficient condition than Mint129's `√`-budget when
  `n ≥ 100`.  `fullRangeBudget130_of_bound` and
  `perCoinGate130_of_sqrtBudget` (recovered from the
  two-level bound) record the implications.
- THE `j = 0` CONSTANT GATE (carried):
  `perCoinGate_at_zero130` (Mint129) — degree `0`,
  every coin, every `(n, ε)`.
- THE `j > n` ZERO GATE (carried):
  `perCoinGate_at_gt130` (Mint129).
- THE BASE REGIME `n < 10` (carried):
  `perCoinGate130_base` (Mint129).
- FULL-RANGE GATE (carried): `fullRangeGate130`
  (Mint129/Mint128).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate130`, `windowWeightBand130` (Mint129) —
  the per-`x` window position still moves with `x`
  through the sampled mean, so it does not meet the
  per-coin shape.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption130` / `degreeBudget130` (Mint129).
- THE NARROWED-RESIDUE EQUIVALENCE (new, in-file):
  `restrictedGate130_iff_perCoinGate130` —
  `RestrictedGate130 ↔ PerCoinGate130`.  The backward
  direction is a case split over the discharged
  regimes (`j = 0`; `n < j`; `1 ≤ j ≤ n` inside the
  two-level budget; `1 ≤ j ≤ n` outside it, where the
  restricted field itself applies), so the narrowed
  field is *exactly* the per-coin field.
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (carried):
  `pointwise130_iff_perCoinGate130`, both directions
  (Mint129).
- MINT54 COMPOSITION (by application, extended):
  `onestep130_of_pointwise130`,
  `canonical130_of_pointwise130`, `construction130`,
  `recursive130`, `assemblyVia54_130`,
  `recursive130_of_pointwise130`,
  `assembly130_of_pointwise130`,
  `recursive130_of_perCoinGate130`,
  `assembly130_of_perCoinGate130`,
  `sharp130_of_perCoinGate130`,
  `tilde130_of_perCoinGate130`,
  `synthesis130_of_perCoinGate130`, plus — new —
  `sharp130_of_restrictedGate130`,
  `recursive130_of_restrictedGate130`,
  `assembly130_of_restrictedGate130`,
  `tilde130_of_restrictedGate130`,
  `synthesis130_of_restrictedGate130`.
- REFUTATIONS CARRIED: `not_perCoinSelector130`
  (Mint116), `not_fullRange130` (Mint123).
  `mint130_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate130`:
for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound130 n ε < n`,
every canonical coin `r` and every `1 ≤ j ≤ n`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Proved
here (`restrictedGate130_iff_perCoinGate130`) to be
*exactly* the per-coin field — so this is the minimal
exact remaining step, not a reformulation of less.  This
mint discharges it wherever `n ≤ dfunBound130 n ε`
(two-level budget, strengthening Mint129's `√`-budget
for `n ≥ 100`), at `j = 0`, at `j > n`, and below
`n = 10`.  What remains is the middle thresholds at
large `n`, *outside* the strengthened budget: the
full-range gate overshoots there (`not_fullRange130`),
and the per-`x` interpolated gate depends on `x`
through the window position (see `windowWeightBand130`).
The residue needs a selector-free uniform gate per coin
whose degree is `≤ Dfun89` uniformly — exhibited nowhere
in this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-130 -Command "cd lean; lake env
  lean -R . FrontierB3bMint130.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-130 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint129.olean` was
  missing; built via the wrapper with
  `lake env lean -R . -o FrontierB3bMint129.olean
  FrontierB3bMint129.lean` (`EXIT=0`, trio axioms) and
  copied into `lean/.lake/build/lib/lean/` (not
  committed).  All other dependencies (mint-128/88/89
  chains) were already built.  Only
  `lean/FrontierB3bMint130.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited; no `.olean` committed.
- `#print axioms` (44 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `dfunLower130`,
  `perCoinGate130_of_budget`,
  `restrictedGate130_of_perCoinGate130` and
  `perCoinGate130_of_restrictedGate130` are proved
  in-file (`Mint89.Dfun89_eq_ge` + `dfunLower129` at
  `(n/10, ε/4)` / case split over Mint129's discharged
  regimes).

## Pathmap addendum

- Tier B open-field list (updated): mint_130 attacks
  `PerCoinGate129`.  Outcome: the explicit budget is
  strengthened to a two-level bound (unrolling one
  `Dfun89` step: `dfunBound130 ≤ Dfun89`, hence the
  full-range gate closes the per-coin field wherever
  `n ≤ dfunBound130 n ε`, strictly beyond Mint129's
  `√`-budget for `n ≥ 100`), and the residue is
  narrowed to its exact minimal form `RestrictedGate130`
  (proved equivalent to `PerCoinGate129` by a case
  split over the `j = 0` / `j > n` / budget regimes).
  The Mint54 composition is discharged as a
  conditional on the narrowed field (sharp AW15,
  Tilde, corrected CAPP).  The single remaining step
  is a selector-free `Dfun89`-bounded gate per
  canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the two-level budget regime.  Selector and
  full-range routes remain refuted/countered.

## Tier B open-field list (updated)

1. `RestrictedGate130` (= `PerCoinGate129` =
   `PerCoinGate128` = `PerCoinGate127` = `Pointwise129`
   = `Pointwise128` = `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) —
   the minimal exact remaining step: one
   `Dfun89`-bounded gate per canonical coin `r` and
   threshold `j` reading pointwise on window-good
   coins.  Mint_130 discharges it at `j = 0`, at
   `j > n`, below `n = 10`, and in the explicit
   two-level budget regime `n ≤ dfunBound130 n ε`
   (new lower bound `dfunLower130`, strengthening
   Mint129's `√`-budget for `n ≥ 100`).  The
   remaining gate must interpolate where the window
   moves with `x` (mint_127's band) at `Dfun89`
   budget — selector-free and analytic, not a
   reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (mint_130's two-level lower bound `dfunLower130`
   now reaches `⌈√(n·(ln(1/ε)+30))⌉ +
   3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉` for `n ≥ 100`,
   still below the `2δn + 2` width at the usual
   scale).  Even if closed, the per-`x` gate
   (`perXGate130`) does not yield `RestrictedGate130`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–130; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–130 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
