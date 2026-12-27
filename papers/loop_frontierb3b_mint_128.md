# Loop frontierb3b_mint_128: `PerCoinGate127` attack — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_126–127.  Mint127 reduced `Pointwise126`
to the exact equivalent `PerCoinGate127`: one
`Dfun89`-bounded gate per canonical coin reading `thrBit`
on every window-good `x` (window at `ε/2`).  This mint
attacks that gate directly — the per-coin construction,
the degree absorption into `Dfun89`, and the Mint54
composition — discharges the full-range construction
together with its degree obstruction, and isolates the
exact remaining step as a single named field,
`PerCoinGate128` (≡ `PerCoinGate127` ≡ `Pointwise126`).
It does not close the pointwise field.  No P=NP/P!=NP
claim.

## Verdict: PARTIAL with named sub-field `PerCoinGate128`

`lean/FrontierB3bMint128.lean` (`FrontierB3bMint.Mint128`;
imports `FrontierB3bMint127`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings
— see build receipt).

**What was discharged.**

- THE FULL-RANGE GATE (new, in-file): `fullRangeGate128`
  — for every `n > 0` and threshold `j`, Mint88's
  unrestricted engine (`interpUnrestricted88`) over the
  full window `[0, n+1)` gives a gate of degree `≤ n`
  reading `thrBit j x` on *every* `x` (the window
  contains every weight since `weight x ≤ n` —
  `Mint78.weight_le78`).  In particular the same gate
  serves every canonical coin `r`: it is a fortiori a
  per-coin gate, with no window-good hypothesis needed.
  `fullRangeDegree128` records the degree bound.
- THE CONDITIONAL CLOSE (new): `perCoinGate128_of_fullRange`
  — at any `(n, ε)` with `n ≤ Dfun89 n ε`, the
  full-range gate has degree `≤ Dfun89 n ε` and reads
  `thrBit` on every `x`, hence witnesses the per-coin
  gate at that `(n, ε)` for every coin `r`.  This is the
  exact point where the `Dfun89` budget bites.
- THE DEGREE OBSTRUCTION (by application): the
  full-range gate has degree bound `n`, and
  `not_fullRange128` (Mint123) refutes
  `∀ n ε, 10 ≤ n → 0 < ε → ε < 1/4 → n ≤ Dfun89 n ε`.
  So the full-range route overshoots the budget in
  general; and the per-`x` gate (`perXGate128`, the
  Mint83 raw window + Mint88 engine, degree `< w` with
  `(w:ℝ) < 2·δ·n + 2`, `Dfun89`-bounded when the width
  bound holds — `perXGateDegree128`) cannot fix this:
  its window position moves with `x` through the
  sampled mean (`windowWeightBand128`, Mint127).  The
  window-weight band is discharged and pins why no
  per-coin-fixed interpolated window exists in this
  loop.  Selector route REFUTED (Mint116), every
  `x`-independent mixture `≤ 1/2` (Mint119/124).
- THE `j > n` ZERO GATE (by application):
  `zeroGateReads128` + `zeroGateDeg128` (Mint127).
- THE POINTWISE ↔ PER-COIN EQUIVALENCE (by application):
  `pointwise128_iff_perCoinGate128`, both directions
  discharged (`perCoinGate128_of_pointwise128` /
  `pointwise128_of_perCoinGate128`, Mint127).
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption128` / `degreeBudget128` /
  `degreeAbsorptionChain128` (Mint127), interpolation
  engine `interpEngine128` (Mint88).
- COVER / FRACTION CONTENT (carried): `canonCover128`
  (explicit Bset-cover subfamily, bad fraction
  `≤ ε/4`), `canonicalWindowGood128` (window-good
  fraction `≥ 1 − ε/2`) — Mint127 by application.
- MINT54 COMPOSITION (by application):
  `onestep128_of_pointwise128`, `canonical128_of_pointwise128`
  (Mint111 `CanonicalComposed111`), `construction128`,
  `recursive128`, `assemblyVia54_128`,
  `recursive128_of_pointwise128`,
  `assembly128_of_pointwise128`, and the per-coin
  analogues `recursive128_of_perCoinGate128` /
  `assembly128_of_perCoinGate128`.
- REFUTATIONS CARRIED: `not_perCoinSelector128`
  (Mint116), `not_fullRange128` (Mint123),
  `mixture_noGo128` (Mint119/124).  `mint128_verdict`
  bundles the conjunction.

**Named sub-field (not discharged).** `PerCoinGate128`
(= `Mint127.PerCoinGate127`): for every canonical coin
`r` and threshold `j`, a gate of degree `≤ Dfun89 n ε`
reading `thrBit j x` on every window-good `x` for that
coin (window at `ε/2`).  Proved here
(`pointwise128_iff_perCoinGate128`) to be *exactly* the
pointwise field — so this is the minimal exact remaining
step, not a reformulation of less.  The full-range gate
exists but typically exceeds the `Dfun89` budget
(`not_fullRange128`), and the per-`x` interpolated gate
depends on `x` through the window position (see
`windowWeightBand128`); the degree budget and Mint54
chain assume the field, not vice versa.  The residue
needs a selector-free uniform gate per coin whose degree
is `≤ Dfun89` uniformly — exhibited nowhere in this
loop.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-128 -Command "cd lean; lake env
  lean -R . FrontierB3bMint128.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-128 EXIT=0`,
  0 errors, 0 warnings (after renaming the verdict
  statement's unused binders).  (No `sorry`/`admit`/
  `axiom` declarations in the file; the only axiom
  touches are `#print axioms` lines.)
- Dependency oleans: `FrontierB3bMint127.olean` was
  already present next to `lean/FrontierB3bMint127.lean`
  (201944 bytes); all other dependencies (mint-126/112/88
  chains) were already built, so no dependency rebuild
  was needed.  Only `lean/FrontierB3bMint128.lean` and
  this paper created; no sister `FrontierB3bMint*.lean`
  files edited; no `.olean` committed.
- `#print axioms` (33 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.  `fullRangeGate128` is proved in-file
  from Mint88's unrestricted engine + `Mint78.weight_le78`
  (axioms within the trio only).

## Pathmap addendum

- Tier B open-field list (updated): mint_128 attacks
  `PerCoinGate127`.  Outcome: the full-range
  interpolation is exhibited in-file — one gate of
  degree `≤ n` reading `thrBit` on every `x` (hence on
  every window-good coin), closing the per-coin field
  wherever `n ≤ Dfun89 n ε` — but Mint123 refutes that
  inequality in general, and the per-`x` gate cannot
  fix the `x`-dependence of the window position
  (`windowWeightBand128`).  The pointwise field remains
  exactly equivalent to per-coin gate existence
  (`PerCoinGate128`); degree absorption into `Dfun89`
  and the Mint54 chain are discharged as conditionals
  on it.  The single remaining step is a selector-free
  `Dfun89`-bounded gate per canonical coin reading
  `thrBit` on every window-good `x`.  Selector,
  full-range and x-independent-mixture routes remain
  refuted/countered.

## Tier B open-field list (updated)

1. `PerCoinGate128` (= `PerCoinGate127` = `Pointwise128`
   = `Pointwise127` = `Pointwise126` =
   `Mint112.PointwiseOnWindow112` = `BsetCover126` =
   `BsetCover125` = alias `UniformPointwise125`) — the
   minimal exact remaining step: one `Dfun89`-bounded
   gate per canonical coin `r` and threshold `j` reading
   pointwise on window-good coins.  Mint_128 exhibits
   the full-range per-coin gate (degree `≤ n`) and its
   conditional close wherever `n ≤ Dfun89 n ε`, but
   refutes the general budget (`not_fullRange128`).  The
   remaining gate must interpolate where the window
   moves with `x` (mint_127's band) at `Dfun89` budget —
   selector-free and analytic, not a reduction gap.
2. `WindowWidth125` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs
   a lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n
   log(1/eps))` scale; library has only the upper closed
   form).  Even if closed, the per-`x` gate
   (`perXGate128`) does not yield `PerCoinGate128`.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (chain-connected in mint_117–128;
   mint_124 exhibits its uniform family explicitly via
   `panelFamily124`; mint_125–128 decomposed its
   exactness upgrade; residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
