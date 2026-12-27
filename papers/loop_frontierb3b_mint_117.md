# Loop frontierb3b_mint_117: `UniformPointwise116` attack (non-selector route: sampled-weight quotient + panel reduction; minimal remainder unchanged) — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_116
(`UniformPointwise116` = `Mint115.UniformPointwise115` =
`Mint114.UniformPointwise114` = `Mint112.PointwiseOnWindow112`:
the degree-bounded `P`, fixed BEFORE `x`, reading `thrBit`
pointwise on every window-good canonical coin, window at
`eps/2`).  Mint116 REFUTED the catalog-route selector
(`PerCoinSelector115`): both cube extremes are window-good, so
any per-coin window covering all window-good weights has width
`> n`, contradicting `Dfun89` at `n = 10^7`, `eps = 1/5`.
This mint attacks `UniformPointwise116` by the non-selector
route (sampled-weight quotient + panel reduction).  No P=NP/P!=NP
claim.

## Verdict: PARTIAL with named sub-field `UniformPointwise117` (plus numeric `WindowWidth117` and panel alias `ProductCoin117`)

`lean/FrontierB3bMint117.lean` (`FrontierB3bMint.Mint117`;
imports `FrontierB3bMint116`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE REFUTATION CARRIED (`not_perCoinSelector117`,
  `not_largeDfun117`) — by application to Mint116: the
  catalog-route selector is false, and the full-range
  sufficient condition (`∀ n eps, n+1 ≤ Dfun89 n eps`, which
  would discharge uniformity via the degree-`n` gate,
  `uniform_of_large_Dfun117` during the build) never fires
  because it fails at `(10^7, 1/5)`.  Hence uniformity, if it
  holds at `Dfun89`, is NOT the full-range gate.  Selector
  sufficiency (`uniform117_of_selector117`,
  `selectedGate_reads117`) and conditional `Dfun89`
  absorption under `WindowWidth117` (`perPairAbsorbed117`)
  are discharged by application.
- THE SAMPLED-WEIGHT QUOTIENT (`swinK117`, `swinW117`,
  `sampledWindowContains117`, `sampledCatalog117`) — NEW:
  the Mint83 per-pair window is positioned from the sampled
  mean `(sampleWeight x σ)/s` alone.  Hence, for fixed coin
  `r` and fixed sampled weight `t`, the window
  `(⌊(t/s − δ)·n⌋₊, ⌈(t/s + δ)·n⌉ − ⌊(t/s − δ)·n⌋₊)` is
  `x`-independent yet contains the weight of every
  window-good `x` with `sampleWeight = t`, with positive
  width and the raw `2δn + 2` bound (strict band
  inequalities put the weight strictly between the floor
  and the ceiling).  Plugging this fixed window into
  Mint115's `catalogGate115` gives a gate depending only on
  `(n, eps, r, t, j)` of degree `≤ swinW117 n eps t`
  reading `thrBit` on all such `x`.  The residual
  `x`-dependence of the per-pair gate is therefore EXACTLY
  the sampled weight `t ∈ {0, …, s}`, `s = ceilDiv10 n`.
  Removing `t` — one gate per `(r, j)` — is the named field
  `UniformPointwise117`, now pinpointed: the surviving
  quotient is `s+1 ≈ n/10` values of `t`.
- THE PANEL REDUCTION (`ProductCoin117`,
  `onestep117_of_productCoin117`,
  `recursive117_of_productCoin117`,
  `assembly117_of_productCoin117`) — DISCHARGED by
  application to Mint75: the selector-free panel
  (`Mint75.ProductCoin75 Dfun89`: fixed `A, B, G` families,
  selector band + interpolator reading on good coins, whose
  balancedness parts are separately discharged by Mint111
  `canonicalBalanced111` and Mint112 `windowBadQuarter112`)
  implies `OneStep117`, hence the Mint54 chain.  This is the
  mixture/panel route as a named, chain-connected sufficient
  condition.
- THE CHAIN (`canonical117_of_uniform117`,
  `construction117`, `recursive117`, `assemblyVia54_117`,
  `recursive117_of_uniform117`,
  `assembly117_of_uniform117`, `uniformFamilyDegreeN117`,
  iff/reduction lemmas) — DISCHARGED by application to
  Mint116.

**Named sub-fields (not discharged).** Minimal remainder:
`UniformPointwise117` (definitionally `Mint116.UniformPointwise116`;
the t-selection at `Dfun89` — now exactly the sampled-weight
quotient).  Numeric: `WindowWidth117`.  Panel alias:
`ProductCoin117` = `Mint75.ProductCoin75 Dfun89`.  A naive
mixture realizing the panel by summing `t`-indicators times
catalog gates has degree `≤ s + width`, which exceeds the
`Dfun89` budget for large `n` (not formalized as a lower
bound; recorded here as the reason the naive mixture is not
the attack).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-117 -Command "cd PvNP-Lean\lean; lake env lean
  -o FrontierB3bMint117.olean -R . FrontierB3bMint117.lean"` —
  `BUILD-END owner=mint-117 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: the `FrontierB3bMint{A,B,·}`,
  `FrontierB3bMint25..116` chain oleans were rebuilt in
  ascending order via the wrapper
  (`lake env lean -o FrontierB3bMintX.olean -R .
  FrontierB3bMintX.lean`, all `EXIT=0`) and `FrontierB3bMint117.olean`
  likewise produced.  `FrontierB3bMint41.lean` was skipped:
  its working-tree version is an in-progress edit importing
  `Cslib.Foundations.Data.BitString` (unresolved) and nothing
  in the chain imports it (verified), so the closure is
  unaffected; the file was left untouched.  No `.olean`
  committed; no sister files edited; only
  `lean/FrontierB3bMint117.lean` created.
- `#print axioms` (25 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_117 attacks
  `UniformPointwise116` by the non-selector route and
  discharges the sampled-weight quotient — the Mint83 window
  is positioned from the sampled weight alone, so per coin
  there is one fixed catalog gate per sampled weight
  `t ∈ {0,…,s}` (degree `≤ swinW117`, the raw `2δn+2`
  window width) reading `thrBit` on every window-good `x`
  with that sampled weight.  The residual `x`-dependence is
  exactly `t`; removing it uniformly at `Dfun89` is the
  single named field `UniformPointwise117`.  The full-range
  sufficient condition is refuted as a route
  (`n+1 ≤ Dfun89` fails at `(10^7, 1/5)`), the catalog-route
  selector stays refuted, and the selector-free panel
  (`ProductCoin117` = `Mint75.ProductCoin75 Dfun89`) is
  chain-connected as an alternative sufficient condition.
  The whole chain (recursive → sharp → whole-cube assembly)
  follows from `UniformPointwise117` and from `ProductCoin117`.
- Also (chain from product coin): `ProductCoin117 → OneStep117
  → Mint46.AW15_RecursiveConstruction →
  Mint72.SharpProbabilisticConstruction72 →
  Mint42.RemainingField_WholeCubeAssembly`.

## Tier B open-field list (updated)

1. `UniformPointwise117` (alias `Mint116.UniformPointwise116` =
   `Mint115.UniformPointwise115` =
   `Mint114.UniformPointwise114` =
   `Mint113.UniformPointwise113` =
   `Mint112.PointwiseOnWindow112`) — the sole remaining
   minimal uniformity field on the direct AW15 route: existence
   of the degree-bounded family `P` reading `thrBit j x`
   pointwise on every window-good canonical coin.  Per-pair
   window and reading at `eps/2` discharged (mint_113); the
   uniform per-window catalog, per-pair wiring, and degree-`n`
   uniform family discharged (mint_114); the catalog as a
   function with selector sufficiency and `Dfun89` absorption
   discharged (mint_115); the catalog-route per-coin selector
   REFUTED (mint_116: both extremes window-good ⇒ width
   `≥ n+1` vs `Dfun89` closed form); the sampled-weight
   quotient discharged (mint_117: per coin, one fixed catalog
   gate per sampled weight `t ∈ {0,…,s}`, degree `≤` the raw
   window width, reading on all window-good `x` with that
   sampled weight).  What remains: a single gate per `(r, j)`
   — i.e. eliminating `t` — at degree `≤ Dfun89 n eps`
   (alias `ComposedPointwise117` = `Mint73.ComposedPointwise73
   Dfun89`).
2. `WindowWidth117` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin117` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117; its `A/B/G` band+reading clauses on canonical
   coins are the panel form of the uniformity core).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
