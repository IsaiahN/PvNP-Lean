# Loop frontierb3b_mint_123: `UniformPointwise122` attack on selector-free tracks only — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_122.  Mint122 refuted the selector route
completely: any gate computing the sampled-weight indicator
at `t = 0` exactly on all `x`, with an injective sample map,
has degree `≥ s` (`selector_degree_ge122`); at `(10^9, 1/5)`
any exact selector has `Dsel ≥ s = 10^8` while the budget
forces `Dsel ≤ Dfun89 ≤ 7.4·10^7`.  The deterministic
`selector * slice` gate over the `t`-quotient cannot reach
`Dfun89` at large `n`.  This mint attacks the remaining
`UniformPointwise122` (= `Mint112.PointwiseOnWindow112`,
the uniform pointwise reading with P fixed before x) on
selector-free tracks only.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `UniformPointwise123`

`lean/FrontierB3bMint123.lean` (`FrontierB3bMint.Mint123`;
imports `FrontierB3bMint122`, `FrontierB3bMint75`,
`FrontierB3bMint88`; kernel `EXIT=0`, 0 `sorryAx`, trio
axioms only: `propext`, `Classical.choice`, `Quot.sound`;
0 errors, 0 warnings).

**What was discharged.**

- TRACK 1 — SINGLE FULL-RANGE GATE MODULO `Dfun89`
  (discharged as implication + budget refutation):
  `uniformFamilyDegreeN123` (Mint122, by application) is a
  uniform family at degree `n`, fixed before `x`, reading
  `thrBit` on every canonical coin.
  `degreeBound_mono123` (NEW) is degree monotonicity
  (`s.card ≤ D → ≤ D'` for `D ≤ D'`).
  `uniform_of_fullRange123` (NEW implication): if
  `n ≤ Dfun89 n eps` for every admissible `(n, eps)`, the
  full-range family absorbs into `Dfun89` and gives
  `UniformPointwise123`.
  `fullRange_overBudget123` + `not_fullRange123` (NEW):
  that hypothesis is FALSE — at `(10^9, 1/5)`,
  `Dfun89 < 10^8 << 10^9` by `Mint121.dfun_lt_s121`
  (`dfun_lt_s123`), so a degree-`n` gate exceeds the
  budget.  Uniformity, if it holds, is NOT the
  full-range gate.
- TRACK 2 — QUOTIENT-GATE MIXTURE OVER `t` (discharged as
  quotient construction + conditional absorption + certified
  no-go): `quotientGate123` (Mint119 `tGate119`) depends
  only on `(n, eps, t, j)`; `quotientGate_degree123`
  (`DegreeBound ≤ swinW117`), `quotientGate_slice123` /
  `quotientGate_correct123` (reads `thrBit` on window-good
  `x` with `sampleWeight = t`), `sampledWindow_engine123`
  (Mint119 via Mint88's unrestricted engine, no `k+r≤n`
  hypothesis), `quotient_absorbed123` (under
  `WindowWidth123`, `Dfun89`-bounded per slice).
  `minProb_le123` / `twoAtom_min123` (Mint119, by
  application) and `mixture_noGo123` (Mint119
  `tDistribution_noGo119`, by application): every
  x-independent probability mass on `{0,…,s}` has a certified
  atom `≤ 1/2` at an extreme, realized window-good at a cube
  extreme — no x-independent mixture certifies the `1−eps`
  bar for `eps < 1/4`.  Removing `t` needs x-dependent
  selection (refuted) or a new direct gate.
- TRACK 3 — PANEL REDUCTION `ProductCoin117` (discharged as
  reduction): `ProductCoin123 = Mint75.ProductCoin75 Dfun89`
  implies `OneStep123` (`onestep123_of_productCoin123`,
  via Mint75/Mint117), recursive construction
  (`recursive123_of_productCoin123`) and whole-cube assembly
  (`assembly123_of_productCoin123`).
  `degreeAbsorption123` / `degreeBudget123` /
  `degreeAbsorptionChain123` (Mint112, by application):
  the `2·D+r ≤ Dfun89` absorption chain into the budget.
  Mint54 composition (by application):
  `onestep123_of_uniform123`, `composed123_of_uniform123`,
  `canonical123_of_uniform123` (Mint111
  `CanonicalComposed111`), `construction123`,
  `recursive123`, `assemblyVia54_123`,
  `recursive123_of_uniform123`, `assembly123_of_uniform123`.
  Selector refutations carried: `not_perCoinSelector123`,
  `not_budget_discharged123`, `not_lowDegree123`.
  `mint123_verdict` bundles the conjunction.

**Named sub-fields (not discharged).** `UniformPointwise123`
(definitionally `Mint112.PointwiseOnWindow112`) remains the
minimal uniformity residue, now only via selector-free,
non-full-range, non-certified-mixture direct gates (or via
the panel).  Numeric: `WindowWidth123`.  Panel alias:
`ProductCoin123`.  `LowDegreeSelector123`,
`PerCoinSelector123`, `BudgetDischarged123` are NOT open —
they are refuted.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-123 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint123.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-123 EXIT=0`, 0 errors, 0 warnings
  (after renaming unused binders in `mint123_verdict`).
- Dependency oleans: present in
  `.lake/build/lib/lean/` (mint-75/mint-88/mint-122 chain);
  no new dependency olean build needed.  No `.olean`
  committed; no sister files edited; only
  `lean/FrontierB3bMint123.lean` and this paper created
  (other untracked/modified files, e.g.
  `lean/FrontierB3bMint41.lean`, `*.olean`, left alone).
- `#print axioms` (36 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_123 attacks
  `UniformPointwise122` on selector-free tracks only.
  Track 1 (single full-range gate): conditional absorption
  discharged (`uniform_of_fullRange123`), budget refuted
  (`not_fullRange123` at `(10^9, 1/5)` — the full-range
  gate cannot be the witness).  Track 2 (quotient mixture):
  quotient gates + per-slice `Dfun89` absorption discharged;
  certified mixture `≤ 1/2` (`mixture_noGo123`) — no
  x-independent mixture certifies `1−eps`.  Track 3 (panel):
  `ProductCoin123 → OneStep123 →` Mint54 chain discharged
  as reductions.  The minimal residue `UniformPointwise123`
  survives only as a direct (non-selector, non-full-range,
  non-certified-mixture) uniform family or via the panel;
  degree absorption and the Mint54 chain from it are fully
  discharged.

## Tier B open-field list (updated)

1. `UniformPointwise123` (alias `Mint122.UniformPointwise122`
   = `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Its selector
   route is REFUTED (mint_122), its full-range route is
   refuted (mint_123, `not_fullRange123`), and its
   x-independent certified-mixture route is certified
   `≤ 1/2` (mint_123, `mixture_noGo123`).  The field stays
   open only via a selector-free direct uniform family
   (neither full-range nor quotient-mixture) or via
   `ProductCoin123`.  Alias `ComposedPointwise123` =
   `Mint73.ComposedPointwise73 Dfun89`.
2. `WindowWidth123` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin123` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin117`) — the selector-free panel sufficient
   condition (chain-connected in mint_117–123).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
