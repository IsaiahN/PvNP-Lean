# WATSON loop bridgespectra_01 - circuit betas: size, steps, consumed

QUESTION: For the three candidate concrete betas on circuits,
does attainability hold or does separation hold, for
(B-size) beta = circuit size, (B-steps) beta = evaluation steps
to halt (TM2-steps analogue), and (B-consumed) beta = gates
evaluated on the empty-oracle run (consumed analogue)?
Effect terms: the bridge verdict accelerates regardless of the
instantiation room final choice of beta. If a beta is
breaking-attainable, no barrier shape can rest on unattainment
at that beta, and the pump side of the bridge fires. If a beta
separates, the separation side fires and names the exact pair a
barrier shape would need. If RichPad-style richness held, the
barrier would be empty wholesale (RichPad to empty); if
separation holds, the shape transfer (separated to shape) is
the live route. Each beta is priced separately below, with the
transfer that would fire stated per beta. No P=NP or P!=NP
claim, no circuit lower bound claim.

DOMAIN CENSUS (per object, never averaged):
- D1 B-size: actors circuits of each size K (const/input leaves,
  NOT/AND/OR, oracle leaf, oracle-of, lazy IF), assignments, and
  the size fiber; currency queries at empty versus queries under
  an oracle inside one size fiber; anchors `queries_le_size`,
  `exists_empty_size_queries`, `size_attainableBreaking`,
  `size_not_separated`, `size_not_spectrumRich`,
  `size_not_richPadC`.
- D2 B-steps: actors the run-measured pair (steps under the same
  oracle, queries under that oracle), NOT step padding, oracle
  chain query pump; currency steps-to-halt against queries on
  one run; anchors `queries_le_steps`, `steps_pos`,
  `exists_empty_steps`, `steps_attainableBreaking`,
  `steps_empty_region`.
- D3 B-consumed: actors the frozen empty-run step count as
  beta, lazy IF branching, the witness `branchCirc`; currency
  empty steps frozen at 3 against oracle queries 6; anchors
  `branchCirc_empty_steps`, `branchCirc_oracle_queries`,
  `consumed_separated`, `consumed_not_attainableBreaking`,
  `consumed_not_richPadC`.
- D4 generic transfer: actors the replayed frozen-clock
  boundary for any beta `kappa` on circuit objects, and the
  circuit RichPadC condition; currency separation versus
  breaking attainability, spectrum-richness versus full
  attainability; anchors
  `attainableBreaking_iff_not_separatedC`,
  `spectrumRich_iff_attainableC`,
  `richPadC_imp_attainableBreaking`.
- D5 finite spectra probe: actors an explicit list of 13 small
  circuits and 2 assignments; currency list membership only;
  anchors `size_spectrum_probe`, `consumed_spectrum_probe`,
  `steps_probe`. Labelled probe throughout: the list is not
  claimed exhaustive, and no load-bearing claim rests on it.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in codeclock_01 and
richness_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/clock_grouping_coverage.md` (read in full): the
  attainability map, code-only G1 decided by separation,
  TM2 steps and consumed in G4/G5. Prediction used here:
  size behaves as a code-only clock, steps as a run measure,
  consumed as the singleton execution-sensitive clock.
  Corroborated per beta below, with the size verdict split
  breaking versus full exactly as the map predicts possible.
- `lean/CodeClockShadow.lean` (read in full): replayed iff
  theorems `attainableBreaking_iff_not_separated` and
  `spectrumRich_iff_attainable`, pump and middle-clock pattern.
  Prediction: both proofs are evaluator-independent and replay
  verbatim for circuit frozen clocks. Corroborated by
  `attainableBreaking_iff_not_separatedC` and
  `spectrumRich_iff_attainableC` in this loop file.
- `lean/RichnessShadow.lean` (read in full): RichPad, padded
  pump derivation, schema endpoint, size clock failing RichPad.
  Prediction: circuit RichPadC (NOT-padded pump) implies
  breaking attainability and fails for size and consumed,
  for different reasons. Corroborated below.
- `lean/SlotIIAtom.lean` sections 36 to 38 (targeted reads):
  TM-BETA slot form (section 36), size-clock candidate
  (section 37), consumed-clock machinery with `clockFun` and
  `evalB2_queries_le_consumed` and the (4,16) loop pair
  (section 38). Prediction: frozen consumed beta separates by
  branching while run-measured steps do not, because the
  frozen coordinate cannot move with the branch. Corroborated
  by `branchCirc` below.
- `papers/loop_tm2slot_01.md` and `papers/loop_codeclock_01.md`
  (read in full): TM2 steps projection and pump derivation,
  and the code-only boundary record. Prediction: steps attain
  by padding, size splits breaking from full. Corroborated.
- Sister bridge-instantiation file: `lean/` was listed at loop
  start and again before commit; `lean/BridgeInstShadow.lean`
  was not in tree at either check, so it was not opened and
  nothing here adopts its datatype. This loop defines its own
  minimal compatible circuit datatype and evaluator, attributed
  as a local stand-in in the Lean header. If the sister file
  lands with a different evaluator (both-branch IF, fuel cap,
  DAG sharing), the B-consumed witness must be rechecked under
  it; see the named experiment in the verdict. Sources not
  opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per beta, kernel-checked in
`lean/BridgeSpectraShadow.lean`, `lake env lean` from `lean/`,
EXIT=0, 0 sorryAx, no native_decide anywhere in the file, every
`#print axioms` line the standard trio or Classical.choice):

- (B-size) BREAKING-ATTAINABLE, NOT SEPARATED, NOT
  FULL-ATTAINABLE. Theorem: at every oracle, queries are at
  most size (`queries_le_size`, induction on the circuit), and
  every count `q <= K` with `K >= 1` is attained at the empty
  oracle by a size-K circuit (oracle chain padded with NOTs,
  `exists_empty_size_queries`). Hence every oracle-attained
  count at size K has an empty fiber witness
  (`size_attainableBreaking`), and by the replayed code-only
  iff no separation exists (`size_not_separated`, via
  `attainableBreaking_iff_not_separatedC`). Full attainability
  fails: spectrum-richness would need count 2 at K = 1
  (`size_not_spectrumRich`). This is the CodeClockShadow
  middle-clock split in circuit form. RichPadC is false for
  size (`size_not_richPadC`: a 2-query padded pump cannot sit
  in the size-1 fiber), so RichPadC is sufficient not
  necessary, exactly as for the OCode size clock.
  Transfer that fires: the code-only iff (separated to shape
  does NOT fire, there is no separation), and the direct
  gadget breaking derivation, which is the pump side of the
  RichPad-to-empty transfer in breaking form. Literal full
  RichPadC-to-empty does not fire for B-size because RichPadC
  itself is false; the breaking-form pump argument is what
  empties any barrier resting on size-beta unattainment.

- (B-steps) BREAKING-ATTAINABLE, DERIVED, NO GAP AT ANY SIZE.
  Theorem: every oracle pair (steps, queries) on one run lies
  in the region `1 <= t`, `q <= t` (`steps_pos`,
  `queries_le_steps`), and every pair in that region is
  attained at the empty oracle by an oracle chain padded with
  NOTs to exactly t steps (`exists_empty_steps`). Hence every
  oracle steps-pair is empty-attained
  (`steps_attainableBreaking`), and no empty pair lies outside
  the region (`steps_empty_region`). Honest mapping note:
  B-steps beta is measured on the run itself, so it is not a
  frozen clock `kappa(p)` and RichPad does not literally
  apply; the derivation above is the TM2-steps padding
  argument (analogue of the pop/chain pump in
  loop_tm2slot_01), stated directly rather than through
  RichPadC. If a future instantiation instead froze steps at
  the empty run, that is B-consumed below, not B-steps, and
  the verdict flips.
  Transfer that fires: the step-padding derivation, i.e. the
  TM2 form of RichPad-to-empty. Separated-to-shape does not
  fire: no separation is available at this beta. A barrier
  shape resting on steps-beta unattainment is empty.

- (B-consumed) SEPARATED AT WITNESS PAIR (3, 6), NEITHER
  BREAKING NOR FULLY ATTAINABLE. Kernel witness:
  `branchCirc` is a lazy IF on oracle leaf 0, then-branch
  `oracleChain 4` (5 queries), else-branch a constant. Empty
  run: consumed beta 3, queries 1
  (`branchCirc_empty_steps`, `branchCirc_empty_queries`).
  Always-true oracle: queries 6 at the same frozen beta 3
  (`branchCirc_oracle_queries`). Every circuit with empty
  steps 3 has empty queries at most 3 (`queries_le_steps` at
  the empty oracle), so (3, 6) is oracle-attained and
  empty-unattainable in its fiber (`consumed_separated`).
  By the replayed iff, breaking and full attainability both
  fail (`consumed_not_attainableBreaking`,
  `consumed_not_attainable`), and RichPadC for the consumed
  kappa is false (`consumed_not_richPadC`, by contrapositive
  of `richPadC_imp_attainableBreaking`; directly, a padded
  pump with 6 empty queries has empty steps at least 6 and
  cannot sit in the beta-3 fiber).
  Transfer that fires: separated-to-shape. The separation
  theorem supplies exactly the unattained oracle pair a
  barrier shape needs at B-consumed; this loop does not build
  the barrier (no Qb, slot, or algCost is claimed here), only
  the attainability failure it would rest on. RichPad-to-empty
  does not fire: RichPadC is false at this beta.
  Finite probe (PROBE label, explicit 13-circuit list only):
  consumed fiber 3 over the list contains (3,1) and (3,3) and
  not (3,6) (`consumed_spectrum_probe`); the theorem bound is
  what proves (3,6) absent from the whole fiber. Size-fiber
  probe likewise (`size_spectrum_probe`).

Scope limits and named next experiment: verdicts are for the
local evaluator defined in `BridgeSpectraShadow.lean` (tree
circuits, lazy IF, steps = evaluated nodes, size = nodes,
oracle count = evaluated oracle gates). Named experiment
beyond this loop: re-run the `branchCirc` witness under the
sister instantiation evaluator if and when
`BridgeInstShadow.lean` lands, specifically if its IF
evaluates both branches, its steps count distinct shared
gates once (DAG), or its beta is capped by fuel; any of those
changes the consumed fiber bound and the witness must be
rechecked, while the B-size chain gadget and B-steps NOT
padding use only always-evaluated gates and are robust to the
IF choice. No filler claimed; no P=NP/P!=NP claim; no circuit
lower bound.

Closures searched: size-fiber spectra for all K and q <= K
(gadget, all sizes), steps-pair region for all t and q <= t
(gadget, all sizes), consumed separation at (3,6) with a
general fiber bound, replayed frozen-clock iffs, RichPadC
sufficiency and its failure at size and consumed, finite
spectra over the explicit small list. Not searched this loop:
sister evaluator variants (file not in tree), DAG circuits,
fuel-capped step counts, barrier slot construction at any
beta.
