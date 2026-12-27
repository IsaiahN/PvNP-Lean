# Loop frontierb3b_mint_120: `UniformPointwise119` attack (the deterministic, x-dependent selector route over the t-quotient) — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_119 (`UniformPointwise119` =
`Mint118.UniformPointwise118` = `Mint112.PointwiseOnWindow112`:
one `Dfun89`-bounded gate per `(r, j)`, fixed before `x`,
reading `thrBit` pointwise on every window-good canonical
coin, window at `eps/2`).  Mint119 certified the
distribution route over the t-quotient dead for every
reweighting (`tDistribution_noGo119`): any x-INDEPENDENT
mass on the quotient has an atom `≤ 1/2` at a window-good
cube extreme.  This mint attacks uniformity on the
deterministic route, which that no-go does not touch: the
quotient coordinate `t` is selected by the gate itself as a
function of `x`, not drawn from an x-independent
distribution.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `LowDegreeSelector120` (selector form of the residue) and `UniformPointwise120` (plus numeric `WindowWidth120` and panel alias `ProductCoin120`)

`lean/FrontierB3bMint120.lean` (`FrontierB3bMint.Mint120`;
imports `FrontierB3bMint119`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE SAMPLED-WEIGHT SELECTOR (`sampleSelector120`,
  `selector_eval120`, `selector_degree120`) — NEW: the exact
  indicator of `sampleWeight x σ_r = t` as a `PolyF2Gate`,
  built as Mint27's literal substitution (`gateSubstLit`,
  along `i ↦ (σ_r i, ·)`) of the exact indicator polynomial
  (`indicatorPoly`) of `[∑ i, b i = t]` on the sampled bits.
  Evaluates to `1` iff `sampleWeight = t`, else `0`, at
  degree `≤ s = ceilDiv10 n` (indicator degree `≤ |Fin s|`,
  substitution degree-preserving).
- THE DETERMINISTIC UNIFORM GATE (`swinSup120`,
  `tGate_supDegree120`, `uniformGate120`,
  `uniformGate_degree120`, `uniformGate_reads120`) — NEW:
  the finite sum (Mint27 `gateFinSum`) over `t ∈ Fin (s+1)`
  of `selector_t * tGate119 n eps t j` (`gateMul`).  A
  single gate per `(r, j)`, fixed before `x`.  Exactly one
  summand fires at any `x` (the one at
  `t = sampleWeight x σ_r`), so the sum reads `thrBit j x`
  on every window-good `(x, r)` (via Mint119
  `quotient_correct119`) — the pointwise reading
  `UniformPointwise120` asks for, escaping Mint119's no-go
  because the quotient coordinate is x-dependent.  Degree
  `≤ s + swinSup120 n eps`, where `swinSup120` is the sup
  of the slice widths: the selector degree `s ≈ n/10` is
  the explicit, visible cost of the escape.
- THE DEGREE OBSTRUCTION, ISOLATED (`LowDegreeSelector120`,
  `uniformPointwise120_of_selector120`) — NEW reduction: a
  selector family of degree `Dsel` with
  `Dsel + swinSup120 n eps ≤ Dfun89 n eps` gives
  `UniformPointwise120` by the same single-firing sum, now
  inside the `Dfun89` budget.  The discharged selector has
  `Dsel = s`; the budget inequality
  `s + swinSup120 ≤ Dfun89` is NOT discharged.  That
  inequality, in selector form, is the minimal remaining
  field; `UniformPointwise120` itself is retained as the
  original minimal field.
- THE CHAIN (`onestep120_of_selector120`,
  `recursive120_of_selector120`, `assembly120_of_selector120`,
  `construction120`, `assemblyVia54_120`,
  `uniformFamilyDegreeN120`, iff/reduction lemmas,
  `onestep120_of_productCoin120`) — DISCHARGED by
  application to Mint119.  The catalog-route selector stays
  refuted (`not_perCoinSelector120`).

**Named sub-fields (not discharged).** Minimal remainders:
`LowDegreeSelector120` — a sampled-weight selector of
degree `Dsel` leaving room for the slices inside `Dfun89`
(the selector-degree form of the uniformity core; implies
`UniformPointwise120`, hence the whole Mint54 chain); and
`UniformPointwise120` (definitionally
`Mint119.UniformPointwise119`) — one `Dfun89`-bounded gate
per `(r, j)` outside the quotient families.  Numeric:
`WindowWidth120`.  Panel alias: `ProductCoin120` =
`Mint75.ProductCoin75 Dfun89`.  A differently-shaped
coin-quotient (e.g. quotient by the sampled-bit vector
rather than its weight) fares no better in degree: its
selector is the same indicator polynomial at degree `s`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-120 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint120.lean"` — `BUILD-END owner=mint-120
  EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: all Mint oleans through
  `FrontierB3bMint119.olean` already existed; no rebuild
  needed.  No `.olean` committed; no sister files edited;
  only `lean/FrontierB3bMint120.lean` and this paper
  created (the pre-existing `lean/FrontierB3bMint41.lean`
  modification and other untracked sister files were left
  alone).
- `#print axioms` (20 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_120 attacks
  `UniformPointwise119` by the deterministic, x-dependent
  selector route over the t-quotient — the route Mint119's
  arbitrary-distribution no-go does not cover, since it
  assumed an x-independent mass on the quotient.  The
  sampled-weight selector is exhibited exactly
  (`sampleSelector120`: indicator of `sampleWeight = t` via
  literal substitution of `indicatorPoly`, degree `≤ s`),
  and the deterministic uniform gate
  `uniformGate120 = ∑_t selector_t * tGate119_t` reads
  `thrBit` pointwise on every window-good coin at degree
  `≤ s + swinSup120` — one gate per `(r, j)`, fixed before
  `x`, outside the quotient families.  What keeps it out of
  the `Dfun89` budget is exactly the selector degree:
  uniformity at `Dfun89` is now equivalent (sufficient
  direction discharged) to a low-degree sampled-weight
  selector (`LowDegreeSelector120`,
  `uniformPointwise120_of_selector120`), i.e. to the
  numeric inequality `Dsel + swinSup120 ≤ Dfun89` for some
  selector degree `Dsel` — not discharged.  The
  distribution-over-quotient route stays dead for every
  reweighting (mint_119), the catalog-route selector stays
  refuted, and the selector-free panel (`ProductCoin120` =
  `Mint75.ProductCoin75 Dfun89`) is chain-connected as an
  alternative sufficient condition.  The whole chain
  (recursive → sharp → whole-cube assembly) follows from
  `LowDegreeSelector120` and from `UniformPointwise120`.
- Also (chain from selector): `LowDegreeSelector120 →
  UniformPointwise120 → OneStep120 →
  Mint46.AW15_RecursiveConstruction →
  Mint72.SharpProbabilisticConstruction72 →
  Mint42.RemainingField_WholeCubeAssembly`.

## Tier B open-field list (updated)

1. `LowDegreeSelector120` — the selector form of the
   uniformity residue: a sampled-weight selector family, per
   `(n, eps)`, of degree `Dsel` with
   `Dsel + swinSup120 n eps ≤ Dfun89 n eps` (`swinSup120` =
   sup of the Mint117 slice widths over the quotient;
   discharged selector has `Dsel = s = ceilDiv10 n`, and
   `s + swinSup120 ≤ Dfun89` is not discharged).  Implies
   `UniformPointwise120` (this mint,
   `uniformPointwise120_of_selector120`), hence `OneStep120`
   and the whole Mint54 chain.
2. `UniformPointwise120` (alias `Mint119.UniformPointwise119` =
   `Mint118.UniformPointwise118` =
   `Mint117.UniformPointwise117` =
   `Mint116.UniformPointwise116` =
   `Mint115.UniformPointwise115` =
   `Mint114.UniformPointwise114` =
   `Mint113.UniformPointwise113` =
   `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Deterministic
   uniform gate exhibited at degree `≤ s + swinSup120`
   (mint_120, `uniformGate120`/`uniformGate_reads120`),
   escaping mint_119's x-independent-distribution no-go;
   the `Dfun89` budget is the named selector residue above.
   Earlier discharge chain unchanged (mint_113–119: window
   and reading, catalog, selector refutation, t-quotient,
   naive-mixture and arbitrary-distribution no-gos, engine
   witness).  Alias `ComposedPointwise120` =
   `Mint73.ComposedPointwise73 Dfun89`.
3. `WindowWidth120` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
4. `ProductCoin120` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117–120).
5. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
6. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
7. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
