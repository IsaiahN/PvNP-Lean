# Loop frontierb3b_mint_118: `UniformPointwise117` attack (removing the sampled-weight dependence: the t-quotient discharged, the naive mixture certified insufficient) — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_117
(`UniformPointwise117` = `Mint116.UniformPointwise116` =
`Mint112.PointwiseOnWindow112`: the degree-bounded `P`,
fixed BEFORE `x`, reading `thrBit` pointwise on every
window-good canonical coin, window at `eps/2`).  Mint117
discharged the sampled-weight quotient: per coin, one fixed
catalog gate per sampled weight `t ∈ {0,…,s}`, `s =
ceilDiv10 n`, of degree `≤ swinW117` reading `thrBit` on
every window-good `x` with `sampleWeight = t`.  This mint
attacks `UniformPointwise117` by removing `t` — a family
`P` fixed before `(r, t)` as well as `x`, or a distribution
over catalog gates whose mixture reads `thrBit` pointwise
within the `Dfun89` budget.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `UniformPointwise118` (plus numeric `WindowWidth118` and panel alias `ProductCoin118`)

`lean/FrontierB3bMint118.lean` (`FrontierB3bMint.Mint118`;
imports `FrontierB3bMint117`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE t-QUOTIENT WIRING (`tGate118`, `tGate_slice118`,
  `quotient_correct118`, `sampleWeight_le118`) — NEW: the
  quotient gate (Mint115's `catalogGate115` at Mint117's
  sampled-weight window `(swinK117, swinW117)`) is a
  function of `(n, eps, t, j)` ALONE — not even of `r` —
  of `DegreeBound ≤ swinW117 n eps t` reading `thrBit`
  on every window-good `x` with `sampleWeight = t`; at
  `t = sampleWeight x σ_r` it reads on every window-good
  `(x, r)`.  The quotient's range is finite:
  `sampleWeight x σ ≤ s = ceilDiv10 n` (each summand is
  `0` or `1`, so the sum is `≤ ∑ 1 = s`), hence the
  residual `x`-dependence is exactly the `s+1`-element
  quotient `{0,…,s}`.
- THE UNIFORM-MIXTURE NO-GO (`tMixture_card118`,
  `tMixture_insufficient118`) — NEW: enlarging the coin
  space to `RrCanon n × (s+1)`, the witness set certified
  for a given `x` by the quotient slice (`t =
  sampleWeight x σ_r`) has card EXACTLY `RrCanon n` — one
  `t` per `r` (the filter is the image of the injective
  `r ↦ (r, ⟨sampleWeight, _⟩)`) — hence certified fraction
  `1/(s+1) ≤ 1/2 < 1 − eps` for `eps < 1/4`.  The naive
  uniform mixture over `t` is therefore certified
  insufficient for the `1 − eps` pointwise bar via this
  family: the distribution route is killed as a certificate,
  not merely doubted.
- DEGREE ABSORPTION (`tGate_absorbed118`) — DISCHARGED,
  conditional: under `WindowWidth118`, the quotient
  degree fits `Dfun89` — the sampled width bound is
  strict, `(swinW : ℝ) < 2δn + 2 ≤ Dfun89`, so
  `swinW ≤ Dfun89` in `Nat` and the quotient gate is
  `Dfun89`-bounded (for a window-good witness, discharging
  the width-bound access).  Per-pair absorption is carried
  by application to Mint117.
- THE CHAIN (`canonical118_of_uniform118`,
  `construction118`, `recursive118`, `assemblyVia54_118`,
  `recursive118_of_uniform118`,
  `assembly118_of_uniform118`, `uniformFamilyDegreeN118`,
  iff/reduction lemmas, `onestep118_of_productCoin118` and
  the panel implications) — DISCHARGED by application to
  Mint117.  The catalog-route selector stays refuted
  (`not_perCoinSelector118`).

**Named sub-fields (not discharged).** Minimal remainder:
`UniformPointwise118` (definitionally
`Mint117.UniformPointwise117`) — one gate per `(r, j)` at
degree `≤ Dfun89` reading pointwise on window-good coins:
eliminating `t` from the quotient family above.  Numeric:
`WindowWidth118`.  Panel alias: `ProductCoin118` =
`Mint75.ProductCoin75 Dfun89`.  A non-naive mixture
indicator-weighted beyond the uniform enlargement is not
formalized here; the certified fraction of the naive
enlargement (`1/(s+1)`) is the precise blocker found.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-118 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint118.lean"` — `BUILD-END owner=mint-118
  EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint117.olean` was missing
  from `.lake/build/lib/lean` and was rebuilt first via the
  wrapper (`lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint117.olean
  FrontierB3bMint117.lean`, `EXIT=0`); all earlier Mint
  oleans (through `FrontierB3bMint116.olean`) already
  existed.  `FrontierB3bMint118.olean` likewise produced.
  No `.olean` committed; no sister files edited; only
  `lean/FrontierB3bMint118.lean` and this paper created.
- `#print axioms` (27 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_118 attacks
  `UniformPointwise117` by removing the sampled weight `t`
  and discharges the t-quotient — a quotient gate of
  `(n, eps, t, j)` alone (not even `r`), degree
  `≤ swinW117`, reading on every window-good `x` with
  `sampleWeight = t`, with finite range `t ≤ s`; under
  `WindowWidth118` it is `Dfun89`-bounded.  The naive
  uniform mixture over `(r, t)` is certified insufficient
  (witness card exactly `RrCanon n`, fraction `1/(s+1) ≤
  1/2 < 1 − eps`).  The single remaining uniformity step —
  one `Dfun89`-bounded gate per `(r, j)` — is the named
  field `UniformPointwise118`.  The full-range sufficient
  condition stays refuted as a route, the catalog-route
  selector stays refuted, and the selector-free panel
  (`ProductCoin118` = `Mint75.ProductCoin75 Dfun89`) is
  chain-connected as an alternative sufficient condition.
  The whole chain (recursive → sharp → whole-cube assembly)
  follows from `UniformPointwise118` and from
  `ProductCoin118`.
- Also (chain from product coin): `ProductCoin118 → OneStep118
  → Mint46.AW15_RecursiveConstruction →
  Mint72.SharpProbabilisticConstruction72 →
  Mint42.RemainingField_WholeCubeAssembly`.

## Tier B open-field list (updated)

1. `UniformPointwise118` (alias `Mint117.UniformPointwise117` =
   `Mint116.UniformPointwise116` =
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
   sampled weight); the t-quotient discharged and the naive
   uniform mixture certified insufficient (mint_118: quotient
   gate of `(n, eps, t, j)` alone, finite range `t ≤ s`,
   `Dfun89` absorption under `WindowWidth118`, naive-enlargement
   fraction `1/(s+1) ≤ 1/2 < 1 − eps`).  What remains: a single
   gate per `(r, j)` at degree `≤ Dfun89 n eps` (alias
   `ComposedPointwise118` = `Mint73.ComposedPointwise73 Dfun89`).
2. `WindowWidth118` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin118` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117/118; its `A/B/G` band+reading clauses on canonical
   coins are the panel form of the uniformity core).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
