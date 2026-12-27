# Loop frontierb3b_mint_112: `ComposedPointwise111` attack (explicit window-good B discharged) — PARTIAL, one minimal named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_111
(`ComposedPointwise111` = `Mint111.ComposedPointwise111` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint111's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with minimal named sub-field `PointwiseOnWindow112`

`lean/FrontierB3bMint112.lean` (`FrontierB3bMint.Mint112`;
imports `FrontierB3bMint111, FrontierB3bMint65`; kernel `EXIT=0`,
0 `sorryAx`, trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE UPPER SAMPLING TAIL ON THE CANONICAL COINS (`UpperBad112`,
  `canonicalUpperBalanced112`) — NEW in this mint, with real
  (non-application) content: Mint111 discharged only the lower
  (SampleBad) tail on the canonical coins (`σOfCanon`); this
  mint discharges the upper tail on the same coins (fraction
  `≤ ε/4` for every `x`, `n ≥ 10`, `0 < ε < 1/4`) by transporting
  the filter card along `finFunctionFinEquiv`
  (`Finset.card_image_of_injective`) and applying Mint65's
  `sampling_upper65`.  The two-sided window is now discharged
  on the canonical coin space.
- THE WINDOW-GOOD FRACTION ON THE CANONICAL COINS
  (`WindowGood112`, `canonicalWindowGood112`) — NEW in this mint:
  the fraction of canonical coins with sampled mean in the
  two-sided window (`¬SampleBad ∧ ¬UpperBad`) is `≥ 1 − ε/2`,
  proved by an explicit union-bound subset argument
  (window-bad ⊆ lower-bad ∪ upper-bad, `Finset.card_union_le`,
  division by the positive coin count, complement identity).
  No existential choice.
- THE EXPLICIT SUBFAMILY-GOOD SET (`windowBadQuarter112`) — NEW
  in this mint: taking `B := WindowGood112 · · (ε/2)` (an
  explicit named predicate over the canonical coins) gives bad
  fraction `≤ ε/4` unconditionally (two tails at `ε/2`, each
  `≤ ε/8`, union `≤ ε/4` by `canonicalWindowGood112` at `ε/2`).
  The `B` existential of `ComposedPointwise111` is eliminated:
  `B` is exhibited, not hypothesized.
- THE MINIMAL NAMED REMAINDER (`PointwiseOnWindow112`, NOT
  discharged): the existence of the degree-`≤ Dfun89 n ε`
  family `P` reading `thrBit j x` pointwise on every
  window-good canonical coin (window at `ε/2`).  With `σOf`
  (Mint111) and `B` (this mint) both exhibited, this is the
  exact residue: `canonical112_of_pointwise112` proves it
  already implies `CanonicalComposed111` (Mint111, hence
  `ComposedPointwise112` → `OneStep112` and the Mint54 chain:
  `composed112_of_pointwise112`, `onestep112_of_pointwise112`,
  `recursive112_of_pointwise112`, `construction112_of_pointwise112`,
  `assembly112_of_pointwise112`).  The original alias field
  `ComposedPointwise112` (= `ComposedPointwise111` =
  `Mint73.ComposedPointwise73 Dfun89`) is retained with its
  reduction `onestep112_of_composed112`.  The converse
  (`ComposedPointwise111 ⇒ PointwiseOnWindow112`) is NOT
  asserted anywhere: transferring an arbitrary witness family
  to the canonical coins is itself analytic work.
- THE UNPACK + PACK ROUNDTRIP (`composedUnpack112`,
  `composedPack112`, `unpackPackRoundtrip112`,
  `onestep112_of_unpack112`, `onestep112_of_packData112`),
  THE PER-COIN COMPOSED EVALUATION (`perCoinSelectorEval112`,
  `perCoinComposedGoodPair112`), THE GOOD-FRACTION BOUND
  (`goodFractionBound112`, `unionBound112`,
  `goodFractionOnestep112`, `unionBadFraction112`,
  `fullClosure112`, `samplingTail112`, `samplingTailUpper112`),
  THE DEGREE ABSORPTION INTO `Dfun89` (`degreeAbsorption112`,
  `degreeBudget112`, `degreeAbsorptionChain112`, background
  `tollOverflow112`), THE COMPOSITION INTO `OneStep89`
  (`onestep112_of_composed112`), THE THREADING
  (`construction112`, `recursive112`, `assemblyVia54_112`):
  all by application to Mint111 counterparts.

**Named sub-fields (not discharged).** Minimal:
`PointwiseOnWindow112` (degree-bounded `P` reading `thrBit`
pointwise on every window-good canonical coin — the analytic
core with `σOf` and `B` both eliminated).  Original alias:
`ComposedPointwise112` (= `ComposedPointwise111` =
`Mint73.ComposedPointwise73 Dfun89`), which `PointwiseOnWindow112`
implies.  The gate-level evaluation, union bound, degree
absorption, both sampling tails on the canonical coins, the
window-good fraction and the explicit `B` are discharged;
existence of the composed family over the whole cube is the
irreducible analytic core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-112 -Command "cd lean; lake env lean -R .
  FrontierB3bMint112.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-112 EXIT=0`, 0 errors, 0 warnings
  (one intermediate iterate: `push_neg` at a non-¬∃ hypothesis
  and `Finset.card_filter_add_card_filter_not` misapplication,
  both repaired; final build clean).
- Dependency olean: `lean/.lake/build/lib/lean/`
  `FrontierB3bMint111.olean` was missing and was built in-repo
  via the wrapper `cd lean; lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint111.olean
  FrontierB3bMint111.lean` (`EXIT=0`, trio axioms; deps
  `...Mint110.olean` already present; no `.olean` committed;
  sister files not edited).
- `#print axioms` (29 theorems, incl. the 6 new ones):
  trio (`propext`, `Classical.choice`, `Quot.sound`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_112 attacks
  `ComposedPointwise111` and discharges a new piece around it:
  the two-sided window is now discharged on the canonical
  coins (`canonicalUpperBalanced112` — upper tail by
  `finFunctionFinEquiv` transport + Mint65 `sampling_upper65`;
  `canonicalWindowGood112` — window-good fraction `≥ 1 − ε/2`
  by an explicit union-bound subset argument), and the
  subfamily-good set is eliminated as an existential
  (`windowBadQuarter112`: `B := WindowGood112 · · (ε/2)` has
  bad fraction `≤ ε/4` unconditionally).  The sole remaining
  named field is `PointwiseOnWindow112` (degree-bounded `P`
  reading `thrBit` pointwise on every window-good canonical
  coin), discharged-sufficient for `CanonicalComposed111` →
  `ComposedPointwise112` → `OneStep112` and the full Mint54
  chain (converse not asserted).  The original
  `ComposedPointwise112` (= `Mint111.ComposedPointwise111` =
  `Mint73.ComposedPointwise73 Dfun89`) is retained as an alias
  with `ComposedPointwise112 → OneStep112`.  Per-coin composed
  evaluation, good-fraction union bound with two-sided `ε/4`
  tails, `≥ 1 − ε` closure, `≤ ε` bad-fraction closure, degree
  absorption into `Dfun89` with the `400·√(n·(L+30))` envelope,
  composition into `OneStep89`, and Mint54/whole-cube wiring
  are all discharged around it.  The whole chain
  (recursive → sharp → whole-cube assembly / Tilde / corrected
  CAPP) follows from that single field.

## Tier B open-field list (updated)

1. `PointwiseOnWindow112` — the sole remaining minimal field
   on the direct AW15 route: existence of the degree-bounded
   composed family `P` reading `thrBit j x` pointwise on every
   window-good canonical coin (AW15 §3 one-step
   composed-family pointwise correctness at `Dfun89`, with the
   balanced sample map discharged unconditionally in canonical
   form (`canonicalBalanced111`, mint_111) and the
   subfamily-good set exhibited explicitly as
   `WindowGood112 · · (ε/2)` with bad fraction `≤ ε/4`
   (mint_112); alias `ComposedPointwise112` =
   `Mint111.ComposedPointwise111` =
   `Mint73.ComposedPointwise73 Dfun89`).  Per-coin evaluation,
   good-fraction bound, degree absorption, closures,
   unpack/pack roundtrip, bare pack-data sufficiency and full
   chain, composition into `OneStep89`, and Mint54/whole-cube
   wiring discharged (mint_112).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
