# Loop frontier_tierc_5: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, sharp index: `SharpPHardCircuitCountP` wiring both directions, dischargeability calibrated: PARTIAL with one named sub-field

DECIDES: whether TierC4's single remaining step,
`SharpPHardCircuitCountP P := ¬ P admCircuit` (the settled #P-hardness
fact for the circuit-count exhibit `admCircuit`, Tier C EXACT arm),
can be discharged, and if not, what its exact remaining shape is.
HOURS: one separate Lean file (`lean/FrontierTierC5.lean`, namespace
`FrontierTierC.TierC5`, importing only in-repo `FrontierTierC4` →
TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot
(owner tierc-5). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-4 (binary-honest runtime model `runtimeOfClass P`
exhibited, honest + adequate; hardness bridge `tiedCount_runtime_iff`
and `tiedHardness_of_not_poly` discharged; `BitLenPoly admCircuit`
discharged (binary counting ≤ n+1); whole hardness reduced to the
single named field `SharpPHardCircuitCountP P`, consumed into
`genuine_instance` / `trichotomy_runtime`; toy hardness shown to be a
unary-scale artifact). The question this loop answers: can the field
itself be inhabited, and what exactly does its occupancy mean?
ANALOGUE: Mint56's critique of `Tc0OpenHyp` and the tierc-1/2/3/4
critiques of the exact field run a sixth time — Mint56's
`ExactCountingIsHardField` is contradictory as stated (TierC5 proves
it: `est := adm` itself witnesses the exactness premise), so any
hardness route through the ungated field is vacuous, and the gated
`¬ P admCircuit` is the only non-vacuous form.
LIMIT: no P=NP, no P!=NP claim. The settled #P-hardness of circuit
counting (Valiant 1979 / #SAT) and the Turing-machine class
identification are named cited fields, never inhabited here.

## Result: PARTIAL (field wired both directions into `CircuitCountTiedHardness` / `trichotomy_tied`; dischargeability calibrated: the field is inhabited only relative to a degenerate class, so the irreducible residue is the joint identification of `P`)

### 1. The field and its two faces (discharged)

`SharpPHardCircuitCountP P := ¬ P admCircuit` (alias of TierC4's
field, `sharpP_iff_tierc4` by `Iff.rfl`).

* FORWARD (consumption): `sharpP_imp_tiedHardness` — `SharpP` gives
  `TiedExactHardness admCircuit K (runtimeOfClass P)` for every `K`
  (TierC4 `tiedHardness_of_sharpP`); hence
  `circuitCountTiedHardness_of_sharpP` wires the field into TierC3's
  minimal sub-field `CircuitCountTiedHardness admCircuit K` with
  witness the binary runtime model; `consume_chain_of_sharpP` carries
  the cited Mint56 `CnfCountingReductionChain` at the same site;
  `trichotomy_of_sharpP` composes through TierC3 `trichotomy_tied`
  (genuine instance + `RAND_ADD_COUNT ε` + `DET_ADD_COUNT admCircuit K`)
  into the TierC2 restricted trichotomy over `PolyTimeClass
  (runtimeOfClass P) K`.
* BACKWARD (reflection): `admCircuit_bitLen_le` re-derives a pointwise
  bit-length bound at exponent 1 (from TierC4 `admCircuit_floor_le`,
  not from the existential `BitLenPoly` whose witness exponent is
  unpinned), so the padding `1 ≤ K` closes:
  `tiedHardness_imp_sharpP` and hence the discharged iff
  `sharpP_iff_tiedHardness` — for the exhibit, `SharpP` is EXACTLY
  tied hardness at every `1 ≤ K`. The hypothesis is the whole
  content, isolated at a sharp index; nothing else remains.

### 2. Mint56 link: the ungated field is empty (discharged)

`exactField_false` — Mint56's `ExactCountingIsHardField adm` is
contradictory for every `adm` (`est := adm`, `K = 0`, exactness by
`rfl`). Hence `exactField_imp_sharpP` discharges (by ex falso) the
implication into the named field, and
`mint56_trichotomy_of_exactField` keeps the Mint56 trichotomy
consumption site available. Moral: hardness must be gated a
computability class; `SharpPHardCircuitCountP` is that gated form.

### 3. Calibration: inhabitation is relative to `P` (discharged)

`PEmpty := fun _ => False` satisfies the field AND
`BinaryRuntimeAdequate` AND tied hardness AND the full trichotomy
composition (`sharpP_empty`, `adequate_empty`, `tiedHardness_empty`
(the `2^n` branch kills every poly bound), `tierc5_verdict`). So the
field alone is trivially inhabited by a degenerate class: its content
is entirely the identification of `P` with the genuine poly-time TM
class — which is why it cannot be discharged absolutely in this loop
(indeed anywhere short of settling #P-hardness itself). Conversely
`not_sharpP_singleton` shows the field is a real restriction on the
space of classes (the singleton containing `admCircuit` fails it) —
neither a tautology nor a contradiction. The irreducible named
sub-field is the joint: "`P` is the genuine poly-time class" ∧
`SharpPHardCircuitCountP P` — i.e. the settled #P-hardness of circuit
counting (Valiant 1979 / #SAT), cited never inhabited.

## Build receipt

* Dependency oleans already present (`FrontierTierC4.olean` chain
  through Mint56/Mint45/Shadow unchanged); only the new file compiled.
* `... -Mode Run -Owner tierc-5 -Command "cd lean; lake env lean -R .
  FrontierTierC5.lean"` (run from `PvNP-Lean/`) → `BUILD-END
  owner=tierc-5 EXIT=0`, 0 errors, 0 `sorryAx`.
* `... -o .lake/build/lib/lean/FrontierTierC5.olean FrontierTierC5.lean`
  → `BUILD-END owner=tierc-5 EXIT=0`.
* `#print axioms` for all 16 items (`sharpP_iff_tierc4` …
  `tierc5_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL, with one named sub-field. The hypothesis field
`SharpPHardCircuitCountP P := ¬ P admCircuit` is wired both
directions into `CircuitCountTiedHardness` / `trichotomy_tied`
(forward consumption for every `K`, backward reflection as a
discharged iff for `1 ≤ K`); Mint56's ungated field is proved
contradictory (`exactField_false`) and its implication into the
named field is discharged; dischargeability is calibrated (empty
class inhabits the field vacuously, singleton class fails it), so
the sole remaining step is the joint identification of `P` with the
genuine poly-time TM class together with the settled #P-hardness of
circuit counting. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — **REFUTED as stated
  (tierc-1; re-proved tierc-5)**: `mint56_exactField_refuted` /
  `exactField_false`; Mint56 `Trichotomy` uninhabitable
  (`mint56_trichotomy_uninhabitable`). CLOSED as a statement.
* `RemainingField_ExactDepth3Hardness adm K` (TierC1 gated
  `ExactCountingHardCore`) — **REFUTED as stated (tierc-2, second
  refutation)**: `tierc1_remainingField_refuted` /
  `exactPolyCount_trivial`; TierC1 `TrichotomyGated` uninhabitable;
  wiring vacuous. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness adm K P` (TierC2 restricted
  hardness over a class `P`) — **SUPERSEDED (tierc-3)**: model is now
  the tied-cost model (`TiedExactHardness` ⟺ restricted hardness over
  `PolyTimeClass`); residual field TierC3's
  `RemainingField_PolyTimeExactHardness adm K tiedCost`.
* `CircuitCountTiedHardness adm K` — **PARTIAL→(tierc-5, sharpened)**:
  TierC4 exhibited the genuine instance (`runtimeOfClass P`,
  `admCircuit_bitLenPoly`, bridge, wiring); TierC5 pins the exact
  remaining field `SharpPHardCircuitCountP P := ¬ P admCircuit` —
  iff to tied hardness at every `1 ≤ K` (`sharpP_iff_tiedHardness`) —
  and proves the field cannot be discharged absolutely (empty class
  inhabits it vacuously: `sharpP_empty`; singleton fails it:
  `not_sharpP_singleton`). The irreducible residue is the JOINT:
  `P` = genuine poly-time TM class ∧ settled #P-hardness of circuit
  counting (Valiant 1979 / #SAT), cited never inhabited. Toy
  instance (`admAll`/`toyCost`, unary scale) remains only model
  logic.
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyRestricted` / `trichotomy_of_sharpP`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the
  restricted trichotomy via `rand_add_count_of_hoeffding`).
* `BinaryRuntimeAdequate P` — class identification, STILL NAMED
  (tierc-4, confirmed tierc-5): part of the joint residue above.

Pathmap addendum (this room): Tier C's exact arm is PARTIAL at the
sharp index of settled mathematics: `SharpPHardCircuitCountP` is
iff to tied hardness of the circuit-count exhibit at every `1 ≤ K`,
Mint56's ungated field is proved empty, and empty-/singleton-class
calibration shows the field's content is solely the identification
of `P` with the genuine poly-time TM class. The joint (#P-hardness
of circuit counting + class identification) is the only open leaf;
nothing else in the exact arm remains undischarged in this loop; no
P=NP/P!=NP claim.
