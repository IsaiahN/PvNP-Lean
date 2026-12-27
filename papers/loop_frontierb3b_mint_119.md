# Loop frontierb3b_mint_119: `UniformPointwise118` attack (removing the sampled-weight dependence: the arbitrary-distribution no-go over the t-quotient) — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_118
(`UniformPointwise118` = `Mint117.UniformPointwise117` =
`Mint112.PointwiseOnWindow112`: the degree-bounded `P`,
fixed BEFORE `x`, reading `thrBit` pointwise on every
window-good canonical coin, window at `eps/2`).  Mint118
discharged the t-quotient: the quotient gate `tGate118 n eps t j`
is a function of `(n, eps, t, j)` alone, degree `≤ swinW117`,
reading `thrBit` on every window-good `x` with
`sampleWeight = t`, and certified the UNIFORM mixture over the
enlarged `(r,t)` coin space insufficient (witness card exactly
`RrCanon n`, certified fraction `1/(s+1) ≤ 1/2 < 1 − eps`).
This mint attacks the removal of `t` on the distribution route
by strengthening the no-go to EVERY x-independent distribution
over the t-quotient, and adds an unrestricted-engine witness
for the quotient slice.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `UniformPointwise119` (plus numeric `WindowWidth119` and panel alias `ProductCoin119`)

`lean/FrontierB3bMint119.lean` (`FrontierB3bMint.Mint119`;
imports `FrontierB3bMint118`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE t-QUOTIENT WIRING (`tGate119`, `tGate_degree119`,
  `tGate_slice119`, `quotient_correct119`,
  `sampleWeight_le119`) — CARRIED by application to Mint118:
  the quotient gate of `(n, eps, t, j)` alone, reading on
  every window-good `x` with `sampleWeight = t`, correct at
  `t = sampleWeight x σ_r`, finite range `t ≤ s`.
- THE UNRESTRICTED-ENGINE READING (`sampledWindow_engine119`)
  — NEW: the sampled window of every quotient slice is read
  by Mint88's unrestricted engine (`interpUnrestricted88`,
  no `k + r ≤ n` hypothesis) at degree `< swinW117` — an
  alternative witness to the slice reading.
- THE ARBITRARY-DISTRIBUTION NO-GO (`ProbMass119`,
  `minProb_le119`, `twoAtom_min119`,
  `tDistribution_noGo119`) — NEW: for every probability mass
  `μ` on `Fin (s+1)` (`s = ceilDiv10 n`) — uniform or not —
  there is a window-good cube extreme `x` (all-false or
  all-true; both window-good on every coin by Mint116) whose
  certified quotient atom `μ t` at `t = sampleWeight x σ_r`
  satisfies `μ t ≤ 1/2 < 1 − eps`.  The general atom bound
  (`minProb_le119`: some atom `≤ 1/(s+1)`, so the uniform
  member is minimax-optimal) and the two-extreme-atom bound
  (`twoAtom_min119`: some extreme atom `≤ 1/2`, since
  `μ 0 + μ s ≤ 1`) are the pigeonhole core; the witness
  step uses Mint116's `sampleWeight_false116` /
  `sampleWeight_true116` and `windowGood_false116` /
  `windowGood_true116`.  Mint118's `tMixture_*118` killed
  only the uniform member; this mint kills the distribution
  route over the quotient family in full generality.
- DEGREE ABSORPTION (`tGate_absorbed119`,
  `perPairAbsorbed119`) — DISCHARGED, conditional: under
  `WindowWidth119` the quotient degree fits `Dfun89` (by
  Mint118 application).
- THE CHAIN (`canonical119_of_uniform119`,
  `construction119`, `recursive119`, `assemblyVia54_119`,
  `recursive119_of_uniform119`,
  `assembly119_of_uniform119`, `uniformFamilyDegreeN119`,
  iff/reduction lemmas, `onestep119_of_productCoin119` and
  the panel implications) — DISCHARGED by application to
  Mint118.  The catalog-route selector stays refuted
  (`not_perCoinSelector119`).

**Named sub-fields (not discharged).** Minimal remainder:
`UniformPointwise119` (definitionally
`Mint118.UniformPointwise118`) — one gate per `(r, j)` at
degree `≤ Dfun89` reading pointwise on window-good coins:
eliminating `t` from the quotient family above, now with the
distribution-over-quotient route certified insufficient for
every reweighting, not just uniform.  Numeric:
`WindowWidth119`.  Panel alias: `ProductCoin119` =
`Mint75.ProductCoin75 Dfun89`.  A single gate per `(r, j)`
outside the quotient/catalog families (the panel shape) is
not formalized here.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-119 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint119.lean"` — `BUILD-END owner=mint-119
  EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint118.olean` was missing
  from `.lake/build/lib/lean` and was rebuilt first via the
  wrapper (`lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint118.olean
  FrontierB3bMint118.lean`, `EXIT=0`); all earlier Mint
  oleans (through `FrontierB3bMint117.olean`) already
  existed.  `FrontierB3bMint119.olean` likewise produced.
  No `.olean` committed; no sister files edited; only
  `lean/FrontierB3bMint119.lean` and this paper created.
- `#print axioms` (28 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_119 attacks
  `UniformPointwise118` by removing the sampled weight `t`
  and discharges the arbitrary-distribution no-go over the
  t-quotient — for EVERY x-independent probability mass `μ`
  on `{0,…,s}` there is a window-good cube extreme whose
  certified quotient atom is `≤ 1/2 < 1 − eps` (general atom
  `≤ 1/(s+1)`; two-extreme-atom `≤ 1/2` via the cube
  extremes, both window-good on every coin).  The uniform
  mixture killed in mint_118 was the minimax-optimal member
  of a dead class.  The quotient slice is alternatively
  witnessed by Mint88's unrestricted engine at degree
  `< swinW117`.  The single remaining uniformity step — one
  `Dfun89`-bounded gate per `(r, j)` outside the quotient
  families — is the named field `UniformPointwise119`.  The
  full-range sufficient condition stays refuted as a route,
  the catalog-route selector stays refuted, and the
  selector-free panel (`ProductCoin119` =
  `Mint75.ProductCoin75 Dfun89`) is chain-connected as an
  alternative sufficient condition.  The whole chain
  (recursive → sharp → whole-cube assembly) follows from
  `UniformPointwise119` and from `ProductCoin119`.
- Also (chain from product coin): `ProductCoin119 → OneStep119
  → Mint46.AW15_RecursiveConstruction →
  Mint72.SharpProbabilisticConstruction72 →
  Mint42.RemainingField_WholeCubeAssembly`.

## Tier B open-field list (updated)

1. `UniformPointwise119` (alias `Mint118.UniformPointwise118` =
   `Mint117.UniformPointwise117` =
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
   fraction `1/(s+1) ≤ 1/2 < 1 − eps`); the distribution route
   over the quotient certified insufficient for EVERY
   x-independent reweighting (mint_119: general atom
   `≤ 1/(s+1)`, two-extreme-atom `≤ 1/2` at a window-good cube
   extreme, unrestricted-engine slice witness).  What remains:
   a single gate per `(r, j)` at degree `≤ Dfun89 n eps`
   outside the quotient families (alias
   `ComposedPointwise119` = `Mint73.ComposedPointwise73 Dfun89`),
   panel-shaped.
2. `WindowWidth119` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin119` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117/118/119; its `A/B/G` band+reading clauses on
   canonical coins are the panel form of the uniformity core).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
