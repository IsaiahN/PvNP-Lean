# Loop frontierb3b_mint_111: `ComposedPointwise110` attack (canonical balanced sample map discharged) — PARTIAL, one named sub-field

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 §3 recursive/sharp
construction), the last direct-AW15 named field per mint_110
(`ComposedPointwise110` = `Mint110.ComposedPointwise110` =
`Mint73.ComposedPointwise73 Dfun89`, making Mint110's `OneStep89`
= `Mint72.OneStep72 Dfun89`).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ComposedPointwise111`

`lean/FrontierB3bMint111.lean` (`FrontierB3bMint.Mint111`;
imports `FrontierB3bMint110, FrontierB3bMint73,
FrontierB3bMint65, FrontierB3bMint61`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE CANONICAL BALANCED SAMPLE MAP (`RrCanon`, `σOfCanon`,
  `RrCanon_pos`, `canonicalBalanced111`) — NEW in this mint,
  with real (non-application) content: the coin space is fixed
  once and for all to be the full sample space itself
  (`RrCanon n = n ^ ceilDiv10 n` coins, `σOfCanon n` the
  canonical enumeration of samples by `finFunctionFinEquiv.symm`),
  and `canonicalBalanced111` proves, unconditionally, that the
  sampling-bad fraction over this coin space is `≤ ε/4` for
  every `x` (`n ≥ 10`, `0 < ε < 1/4`).  Proof: transport the
  filter card along `finFunctionFinEquiv` (`Finset.card_image_of_injective`)
  and apply Mint73's `sampleWindow73` (Mint57's sampling
  concentration).  The `σOf`-existential component of
  `ComposedPointwise110` is therefore available with no choice
  left: the balanced sample map is exhibited, not hypothesized.
- THE SUFFICIENT CANONICAL FORM (`CanonicalComposed111` —
  named, NOT discharged, new this mint): existence of the
  degree-`≤ Dfun89 n ε` family `P` and the subfamily-good sets
  `B` (both `ε/4` bad fractions + the pointwise reading on
  `(¬SampleBad) ∩ B`) with the canonical `σOfCanon` above —
  i.e. the analytic core with the `σOf` freedom removed.
  `composed111_of_canonical111` proves this canonical form
  already implies `ComposedPointwise111` (pack via
  `composedPack111`, the sampling conjunct by
  `canonicalBalanced111`), and hence `onestep111_of_canonical111`
  → `OneStep111` and the Mint54 chain
  (`recursive111_of_canonical111`, `construction111_of_canonical111`,
  `assembly111_of_canonical111`).  The converse
  (`ComposedPointwise110 ⇒ CanonicalComposed111`) is NOT
  asserted anywhere in the file: the canonical sample map is a
  specific distribution-preserving choice, and transferring an
  arbitrary witness sample map to it is itself analytic work.
  What is discharged is exact: the whole one-step step follows
  from the existence of `P` and `B` for this one explicit
  sample map.
- THE UNPACK + PACK ROUNDTRIP (`composedUnpack111`,
  `composedPack111`, `unpackPackRoundtrip111`,
  `onestep111_of_unpack111`): Mint110 counterparts by
  application — the named field made explicit as the exact
  existential, and currently known to be equivalent to it with
  the unpack data already sufficient for `OneStep111`.
- BARE PACK-DATA SUFFICIENCY (all three:
  `onestep111_of_packData111`, `recursive111_of_packData111`,
  `construction111_of_packData111`,
  `assembly111_of_packData111`): the bare explicit data
  (no named field assumed) implies the one-step field and
  the full Mint54 chain — Mint110 counterparts by application.
- THE PER-COIN COMPOSED EVALUATION
  (`perCoinSelectorEval111`, `perCoinComposedGoodPair111`),
  THE GOOD-FRACTION BOUND (`goodFractionBound111`,
  `unionBound111`, `goodFractionOnestep111`,
  `unionBadFraction111`, `samplingTail111`,
  `samplingTailUpper111`, `twoSideClosure111`,
  `composedClosure111`, `fullClosure111`), THE DEGREE
  ABSORPTION INTO `Dfun89` (`degreeAbsorption111`,
  `degreeBudget111`, `degreeAbsorptionChain111`,
  `perCoinEnvelopeChain111`, background `tollOverflow111`),
  THE COMPOSITION INTO `OneStep89`
  (`onestep111_of_composed111`), THE THREADING
  (`construction111`, `recursive111`, `assemblyVia54_111`):
  all by application to Mint110 counterparts; "`≥ 1 − ε`"
  closure, `≤ ε` bad-fraction closure, two `ε/4` tails,
  `2D + r ≤ Dfun89 n ε` with the `400·√(n·(L+30))` envelope.

**Named sub-field (not discharged).** `ComposedPointwise111`
= Mint110's `ComposedPointwise110` (= Mint110.ComposedPointwise110,
Mint73's `ComposedPointwise73 Dfun89`)
— now with `σOf` explicitly supplied by `σOfCanon` (balanced
unconditionally, `canonicalBalanced111`): the residue is the
existence of the degree-bounded composed family `P` and the
subfamily-good sets `B` with the pointwise reading over the
whole cube.  Formally packaged as the two discharges
`ComposedPointwise111 → OneStep111` and
`CanonicalComposed111 → OneStep111` (the latter sufficient, not
equivalent — see above).  The gate-level evaluation, union
bound, degree absorption are discharged; existence of the
composed family/subfamily-good threading over the whole cube
is the irreducible analytic core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-111 -Command "cd lean; lake env lean -R .
  FrontierB3bMint111.lean"` (workdir PvNP-Lean) —
  `BUILD-END owner=mint-111 EXIT=0`, 0 errors, 0 warnings
  (one intermediate iterate: `RrCanon` needed
  `noncomputable abbrev` and the card transport needed
  `happly` rewriting; both repaired, final build clean).
- Dependency oleans: `lean/.lake/build/lib/lean/`
  `FrontierB3bMint110.olean` was missing and was built in-repo
  via the wrapper
  `cd lean; lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint110.olean
  FrontierB3bMint110.lean` (`EXIT=0`, trio axioms; deps
  `...Mint109.olean` already present; no `.olean`
  committed; sister files not edited).
- `#print axioms` (32 theorems, incl. the 5 new canonical
  ones): trio (`propext`, `Classical.choice`, `Quot.sound`);
  no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_111 attacks
  `ComposedPointwise110` and discharges a new piece around it:
  the balanced sample map is now exhibited unconditionally
  (`RrCanon`/`σOfCanon`/`canonicalBalanced111`, via
  `finFunctionFinEquiv` + Mint73 `sampleWindow73`), and the
  core is re-isolated in canonical form as
  `CanonicalComposed111` (degree-bounded `P` + subfamily-good
  `B` for that one explicit sample map), which is discharged-
  sufficient for `OneStep111` and the full Mint54 chain
  (converse not asserted).  The sole remaining named field is
  `ComposedPointwise111` (= Mint110's `ComposedPointwise110`
  = Mint73's `ComposedPointwise73 Dfun89`), closed under the
  exact unpack/pack roundtrip and the bare-pack-data
  sufficiency inherited from mint_110.  Per-coin composed
  evaluation, good-fraction union bound with two-sided `ε/4`
  tails, `≥ 1 − ε` closure, `≤ ε` bad-fraction closure,
  degree absorption into `Dfun89` with the `400·√(n·(L+30))`
  envelope, composition into `OneStep89`, and Mint54/whole-cube
  wiring are all discharged around it.  The whole chain
  (recursive → sharp → whole-cube assembly / Tilde / corrected
  CAPP) follows from that single field.

## Tier B open-field list (updated)

1. `ComposedPointwise111` (= `Mint110.ComposedPointwise110` =
   `Mint73.ComposedPointwise73 Dfun89`) — the sole remaining
   field on the direct AW15 route: AW15 §3 one-step
   composed-family pointwise correctness (balanced sample map
   + subfamily-good set + exact reading over the whole cube)
   at `Dfun89`.  The balanced sample map is now discharged
   unconditionally in canonical form (`canonicalBalanced111`)
   and the core re-isolated as `CanonicalComposed111`
   (sufficient, converse not asserted); per-coin evaluation,
   good-fraction bound, degree absorption, closures,
   unpack/pack roundtrip, bare pack-data sufficiency and full
   chain, composition into `OneStep89`, and Mint54/whole-cube
   wiring discharged (mint_111).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
