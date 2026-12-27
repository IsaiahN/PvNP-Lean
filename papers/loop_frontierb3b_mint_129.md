# Loop frontierb3b_mint_129: `PerCoinGate128` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–128.  Mint128 exhibited the full-range
gate (degree `≤ n`, reading `thrBit` on every `x`) and
closed the per-coin field wherever the abstract budget
hypothesis `n ≤ Dfun89 n ε` is given.  This mint attacks
`PerCoinGate128` again, discharges three more unconditional
regimes plus the explicit numeric form of the full-range
close, and isolates the exact remaining step as a single
named field, `PerCoinGate129` (≡ `PerCoinGate128` ≡
`PerCoinGate127` ≡ `Pointwise126`).  It does not close
the pointwise field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `PerCoinGate129`

`lean/FrontierB3bMint129.lean` (`FrontierB3bMint.Mint129`;
imports `FrontierB3bMint128`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings
— see build receipt).

**What was discharged.**

- THE `j = 0` CONSTANT GATE (new, in-file):
  `perCoinGate_at_zero129` — `thrBit 0 x = 1` on every
  `x` (`0 ≤ weight x`), read by the degree-`0`
  constant-`1` gate `⟨{∅}⟩`, `Dfun89`-bounded for every
  coin `r`, every `(n, ε)`, on every window-good `x`.
  Dual to Mint128's `j > n` zero gate.
- THE `j > n` ZERO GATE (by application):
  `perCoinGate_at_gt129` — `thrBit j x = 0` for `n < j`,
  read by the zero gate, `Dfun89`-bounded per coin
  (Mint128).
- THE `Dfun89` LOWER BOUND + EXPLICIT `√`-BUDGET REGIME
  (new, in-file): `dfunLower129` —
  `⌈√(n·(ln(1/ε)+30))⌉ ≤ Dfun89 n ε` for `n ≥ 10`,
  directly from `Dfun89`'s defining equation
  (`Mint89.Dfun89_eq_ge`; the library previously had
  only the upper closed form `degreeBudget129`).
  Hence `perCoinGate129_of_sqrtBudget`: wherever the
  concrete inequality `n ≤ ⌈√(n·(ln(1/ε)+30))⌉`
  holds, the full-range gate (degree `≤ n`) is
  `Dfun89`-bounded and witnesses the per-coin gate
  for every coin — Mint128's abstract budget hypothesis
  with a checkable sufficient condition.
  `fullRangeBudget129_of_sqrt` records the
  implication.
- THE BASE REGIME `n < 10` (new, in-file):
  `perCoinGate129_base` — for `0 < n < 10`,
  `Dfun89 n ε = n` (`Mint89.Dfun89_eq_lt`), so the
  full-range gate is `Dfun89`-bounded and reads
  `thrBit` on every window-good `x` for every coin.
  The per-coin gate is fully discharged below `n = 10`.
- FULL-RANGE GATE + CONDITIONAL CLOSE (carried):
  `fullRangeGate129`, `perCoinGate129_of_fullRange`
  (Mint128).
- PER-`x` GATE + WINDOW-WEIGHT BAND (carried):
  `perXGate129`, `windowWeightBand129` (Mint128) —
  the per-`x` window position still moves with `x`
  through the sampled mean, so it does not meet the
  per-coin shape.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption129` / `degreeBudget129` (Mint128).
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (by application):
  `pointwise129_iff_perCoinGate129`, both directions
  (Mint128).
- MINT54 COMPOSITION (by application, extended):
  `onestep129_of_pointwise129`,
  `canonical129_of_pointwise129`,
  `construction129`, `recursive129`,
  `assemblyVia54_129`, `recursive129_of_pointwise129`,
  `assembly129_of_pointwise129`,
  `recursive129_of_perCoinGate129`,
  `assembly129_of_perCoinGate129`, plus — new at the
  per-coin field — `sharp129_of_perCoinGate129` (sharp
  AW15 bound, via Mint73), `tilde129_of_perCoinGate129`
  (Mint27 Tilde engine, via Mint54) and
  `synthesis129_of_perCoinGate129` (Mint32 corrected
  CAPP, via Mint54).
- REFUTATIONS CARRIED: `not_perCoinSelector129`
  (Mint116), `not_fullRange129` (Mint123).
  `mint129_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `PerCoinGate129`
(= `Mint128.PerCoinGate128`): for every canonical coin
`r` and threshold `j`, a gate of degree `≤ Dfun89 n ε`
reading `thrBit j x` on every window-good `x` for that
coin (window at `ε/2`).  Proved here
(`pointwise129_iff_perCoinGate129`) to be *exactly* the
pointwise field — so this is the minimal exact remaining
step, not a reformulation of less.  This mint discharges
it at `j = 0`, at `j > n`, below `n = 10`, and wherever
`n ≤ ⌈√(n·(ln(1/ε)+30))⌉`.  What remains is
`1 ≤ j ≤ n`, `n ≥ 10`, outside the `√`-budget regime:
the full-range gate overshoots the budget there
(`not_fullRange129`), and the per-`x` interpolated gate
depends on `x` through the window position (see
`windowWeightBand129`).  The degree budget and Mint54
chain assume the field, not vice versa.  The residue
needs a selector-free uniform gate per coin whose
degree is `≤ Dfun89` uniformly — exhibited nowhere in
this loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-129 -Command "cd lean; lake env
  lean -R . FrontierB3bMint129.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-129 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint128.olean` was
  missing; built via the wrapper with
  `lake env lean -R . -o FrontierB3bMint128.olean
  FrontierB3bMint128.lean` (`EXIT=0`, trio axioms) and
  copied into `lean/.lake/build/lib/lean/` (not
  committed).  All other dependencies (mint-127/88/89
  chains) were already built.  Only
  `lean/FrontierB3bMint129.lean` and this paper
  created; no sister `FrontierB3bMint*.lean` files
  edited; no `.olean` committed.
- `#print axioms` (33 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  `perCoinGate_at_zero129`,
  `dfunLower129`, `perCoinGate129_of_sqrtBudget`
  and `perCoinGate129_base` are proved in-file
  (constants / `Mint89.Dfun89_eq_ge` /
  `Mint89.Dfun89_eq_lt` + Mint128 full-range gate).

## Pathmap addendum

- Tier B open-field list (updated): mint_129 attacks
  `PerCoinGate128`.  Outcome: three unconditional
  regimes discharged in-file (the `j = 0` constant
  gate at degree `0`; the `j > n` zero gate; the base
  regime `n < 10` where `Dfun89 n ε = n` exactly) and
  the full-range close made explicit — a new lower
  bound `⌈√(n·(ln(1/ε)+30))⌉ ≤ Dfun89 n ε` gives a
  concrete sufficient condition
  `n ≤ ⌈√(n·(ln(1/ε)+30))⌉` for the per-coin gate.
  The Mint54 composition is discharged as a
  conditional on the field, now including the sharp
  AW15 bound and corrected CAPP.  The single
  remaining step is a selector-free `Dfun89`-bounded
  gate per canonical coin reading `thrBit` on every
  window-good `x` at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the `√`-budget regime.  Selector and full-range
  routes remain refuted/countered.

## Tier B open-field list (updated)

1. `PerCoinGate129` (= `PerCoinGate128` =
   `PerCoinGate127` = `Pointwise129` = `Pointwise128`
   = `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) —
   the minimal exact remaining step: one
   `Dfun89`-bounded gate per canonical coin `r` and
   threshold `j` reading pointwise on window-good
   coins.  Mint_129 discharges it at `j = 0`, at
   `j > n`, below `n = 10`, and in the explicit
   `√`-budget regime `n ≤ ⌈√(n·(ln(1/ε)+30))⌉`
   (new lower bound `dfunLower129`).  The remaining
   gate must interpolate where the window moves
   with `x` (mint_127's band) at `Dfun89` budget —
   selector-free and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`
   (needs a lower bound on `Dfun89` at the `≈ 6.3 *
   sqrt(n log(1/eps))` scale; mint_129 supplies the
   matching lower bound `⌈√(n·(ln(1/ε)+30))⌉ ≤
   Dfun89 n ε` (`dfunLower129`) but it is below the
   `2δn + 2` width at the usual scale).  Even if
   closed, the per-`x` gate (`perXGate129`) does
   not yield `PerCoinGate129`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in
   mint_117–129; mint_124 exhibits its uniform
   family explicitly via `panelFamily124`;
   mint_125–129 decomposed its exactness upgrade;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
