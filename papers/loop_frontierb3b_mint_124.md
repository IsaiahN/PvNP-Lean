# Loop frontierb3b_mint_124: `UniformPointwise123` attack on the selector-free panel track — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_123.  Mint122 refuted the exact-selector
route completely (the `t = 0` sampled-weight indicator has
degree `≥ s`); Mint123 refuted the single full-range gate
at large `n` and certified every x-independent mixture over
the `t`-quotient insufficient (`≤ 1/2`).  The remaining live
selector-free track is the panel `ProductCoin123 =
Mint75.ProductCoin75 Dfun89`.  This mint exhibits that
selector-free uniform family explicitly and wires its degree
accounting into the Mint54 chain; it does not close the
exact canonical pointwise field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `UniformPointwise124`

`lean/FrontierB3bMint124.lean` (`FrontierB3bMint.Mint124`;
imports `FrontierB3bMint123`, `FrontierB3bMint75`; kernel
`EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE SELECTOR-FREE UNIFORM PANEL FAMILY (conditioned on
  `ProductCoin124`, discharged as an explicit construction):
  `panelFamily124` takes the panel witnesses
  `A, B, G, sigmaOf` and exhibits
  `P r j = Mint74.ComposedGate74 (A r j) (B r j) (G r j)`.
  The family is one gate per `(r, j)`, fixed before `x`; it
  uses no sampled-weight selector indexed by `t` and no
  probability mass on `Fin (s+1)`.  On every admissible
  `(n, eps)` it has `DegreeBound ≤ Dfun89 n eps`
  (`panelFamily_degree124`, via Mint75's composed-gate
  degree bound), and it reads `thrBit j x` on every
  two-sided-good coin that lies in the exhibited
  subfamily-good set `Bset` (Mint74 `perStep_correct74` /
  `near_fires74`).  The fractions are carried unchanged:
  `Bset`-bad `≤ eps/8`, sampled-bad `≤ eps/4`,
  upper-bad `≤ eps/8`.
- THE EXACT GAP (isolated, not discharged): the panel
  family reads on `(¬BandBad) ∩ Bset`, with bad fractions,
  over its existential coin map `sigmaOf`.
  `UniformPointwise124` (definitionally
  `Mint112.PointwiseOnWindow112`) demands exact reading on
  every window-good canonical coin, over `sigmaOfCanon`,
  with no bad fraction.  Upgrading the fractional,
  `sigmaOf`-relative reading to the exact canonical
  reading is the single minimal remaining step.
- DEGREE ABSORPTION INTO `Dfun89` (by application):
  `degreeAbsorption124` / `degreeBudget124` /
  `degreeAbsorptionChain124` (Mint112 via Mint123), the
  `2·D + r ≤ Dfun89` budget chain; the panel composed
  gates are already `Dfun89`-bounded
  (`panelFamily_degree124`).
- MINT54 COMPOSITION (by application):
  `onestep124_of_uniform124`, `composed124_of_uniform124`,
  `canonical124_of_uniform124` (Mint111
  `CanonicalComposed111`), `construction124`,
  `recursive124`, `assemblyVia54_124`,
  `recursive124_of_uniform124`, `assembly124_of_uniform124`,
  plus the panel analogues
  `onestep124_of_productCoin124`,
  `composed124_of_productCoin124`,
  `recursive124_of_productCoin124`,
  `assembly124_of_productCoin124`.
- REFUTATIONS CARRIED (by application):
  `not_perCoinSelector124`, `not_lowDegree124`,
  `not_budget_discharged124` (Mint122), `dfun_lt_s124` /
  `fullRange_overBudget124` / `not_fullRange124`
  (Mint123), and the certified-mixture no-go
  `minProb_le124` / `twoAtom_min124` / `mixture_noGo124`
  (Mint119/Mint123): no x-independent mixture over the
  quotient gates certifies the `1 - eps` bar for
  `eps < 1/4`.
  `mint124_verdict` bundles the conjunction.

**Named sub-fields (not discharged).** `UniformPointwise124`
(definitionally `Mint112.PointwiseOnWindow112`) remains the
minimal uniformity residue, now only via a selector-free
direct uniform family (neither selector, full-range, nor
certified mixture) or via the panel.  Numeric:
`WindowWidth124`.  Panel alias: `ProductCoin124`.
`LowDegreeSelector124`, `PerCoinSelector124`,
`BudgetDischarged124` are NOT open — they are refuted.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-124 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint124.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-124 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint123.olean` was missing,
  so it was built first via the same wrapper with
  `lake env lean -R . -o .lake\build\lib\lean\FrontierB3bMint123.olean
  FrontierB3bMint123.lean` (`EXIT=0`); all other
  dependencies (mint-75/mint-88/mint-122 chain) were
  already present.  No `.olean` committed; no sister files
  edited; only `lean/FrontierB3bMint124.lean` and this paper
  created (other untracked/modified files left alone).
- `#print axioms` (32 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as `choice`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_124 attacks
  `UniformPointwise123` on the last live selector-free
  track.  The explicit panel family `panelFamily124` is
  discharged conditionally on `ProductCoin124`: one gate
  per `(r, j)`, fixed before `x`, no `t`-selector, no
  mixture, degree `≤ Dfun89`, pointwise on
  two-sided-good coins in `Bset`.  The Mint54 chain from
  both the panel and the minimal remainder is fully
  discharged, as is the degree-absorption budget.  The
  remainder keeps its exact form: upgrade the panel's
  fractional `sigmaOf`-relative reading to exact reading
  on every window-good canonical coin
  (`UniformPointwise124`).

## Tier B open-field list (updated)

1. `UniformPointwise124` (alias `Mint123.UniformPointwise123`
   = `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Its selector
   route is REFUTED (mint_122), its full-range route is
   refuted (mint_123, `not_fullRange123`), and its
   x-independent certified-mixture route is certified
   `≤ 1/2` (mint_123, `mixture_noGo123`).  The field stays
   open only via a selector-free direct uniform family
   (neither full-range nor quotient-mixture) or via
   `ProductCoin124`; mint_124 exhibits the panel family in
   fractional form and isolates the exact-upgrade step.
   Alias `ComposedPointwise124` =
   `Mint73.ComposedPointwise73 Dfun89`.
2. `WindowWidth124` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin124` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin123`) — the selector-free panel sufficient
   condition (chain-connected in mint_117–124; mint_124
   exhibits its uniform family explicitly via
   `panelFamily124`).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
