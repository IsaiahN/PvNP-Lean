# WATSON loop slotii integration 01 - port section 35 (no_tmBarrierSlot) into SlotIIAtom

QUESTION: Can the item 1 simultaneous impossibility (kernel-checked
in the shadow) be carried by `lean/SlotIIAtom.lean` itself, scoped
to what it actually proves, without claiming slot (ii) impossible
in general?
Effect terms: the main proof file gains a self-contained pump
section, so readers of the definitions in sections 10-12 meet the
emptiness of `TMBarrierSlot` as defined in the same file, with the
modelling choices and the extra axiom named at the point of the
proof rather than in a neighbouring shadow room. If the port had
broken the build beyond quick name fixes, the instruction was to
restore the file to HEAD and report, so a green build here is the
deciding evidence for keeping the port.

DOMAIN CENSUS (per object, never averaged; ordered upstream first):
- D1 spec versus modelling: actors the RUN 1607 conjunction and
  one-Q lines and the single `fuel` field of `TMCodeSlot`;
  currency spec constraint versus formalization choice; anchor
  `record/TETHER_VPVNP_TRANSFER_RECORD.md:24457,24460,24467` and
  the section 35 header in `lean/SlotIIAtom.lean`.
- D2 the defined object: actors `TMBarrierSlot` with fields
  `tm_consistent`, `universalProofTM`, `breakRel`,
  `cost_nonconstant`; currency cost pinned to the single fuel;
  anchor sections 10-12 of `lean/SlotIIAtom.lean` (`TMBarrierSlot`
  at the structure, `tm_code_all` in its namespace).
- D3 pump spectrum: actors `pumpCode q` at the empty oracle and
  the breaking evaluation named by `tmCost_mem`; currency every
  query count `q` attained at cost `(fuel, q)`; anchor
  `pump_eval`, `pump_tmCost`, `tmCost_zero`, `tmCost_mem`.
- D4 generalized clocks: actors the schema clocks and preds of
  `CandidateCoverageShadow` and its evasion instance; currency
  attainability A4, an extra axiom absent from D2; anchor
  `Attainable`, `schema_pump_imp`, `evasionBarrier`,
  `evasion_not_attainable` (loop item1_07).
- D5 behaviour grade: actors the stipulated behaviour functions
  of the shadow toy; currency stipulation versus machine
  computation; anchor `engineeredCodeBarrierSlot` in
  `lean/CandidateShadow.lean`, deliberately not ported.

TETHER (primary, verbatim canonical text, quoted before verdicts):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a wrong atom above starting from primitives."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Reading: D2 emptiness is underivable inside the
single-fuel definition (Fig 8 scope sentence: the proof says
nothing about any particular wider atom, here any slot (ii)
formalization with other clocks); the port improves the existing
shadow instrument instead of describing a new one (Fig 6 :32);
and the sought shape is bound as an ordinary term with its scope
written on it, so it stays refusable (Fig 5 :65-66).

WORLD (secondary, only in-tree sources actually opened this loop):
- `lean/CandidateShadow.lean` (whole file): the source of the
  port. Prediction: `pumpCode` attains `(k + 1, q)` at input 0
  and fuel `k + 1`, and `tmCost_mem` pins every cost to the fuel
  coordinate, so the succ-fuel case contradicts `breakRel` and
  the zero-fuel case contradicts `cost_nonconstant`.
  Corroborated by the kernel proofs as ported.
- `lean/SlotIIAtom.lean` header, sections 10-12, the end of
  section 34 and the single audit block (read this loop):
  prediction: none of `pumpCode`, `pump_eval`, `pump_tmCost`,
  `tmCost_zero`, `tmCost_mem`, `no_tmBarrierSlot` existed in the
  main namespace, so the port needs no renames. Corroborated by
  inventory grep before editing (only `TMBarrierSlot` and
  `tm_code_all` matched) and by the green build after.
- `lean/CandidateCoverageShadow.lean` lines 1-160 and the loop
  item1_07 record: prediction: the generalized pump needs A4
  attainability as an extra axiom, and a simultaneous
  machine-computed evasion violates A4 only. Corroborated by
  `schema_pump_imp` (conditional on A4) and
  `evasion_not_attainable`; this is why section 35 claims only
  the single-fuel definition empty.
- `record/TETHER_VPVNP_TRANSFER_RECORD.md` lines 24457, 24460,
  24467 (read this loop): RUN 1607 conjunction, the one-Q
  statement at 24460, and not-filled-by-staging at 24467.
  Prediction: simultaneity and one Q are spec, the single fuel
  is not in these lines. Corroborates the section 35 header
  scoping; the lines decide, this record corroborates.
- `papers/loop_slotii_subgaps_watson_item1_03.md` and
  `papers/loop_slotii_subgaps_watson_item1_07.md` (read this
  loop): prior scoping rulings (single fuel is a modelling
  choice; phase forms are spec-changes; A4 extra). Carried, not
  re-derived.
- Build output this loop: prediction was a clean port with
  zero proof drift. Corroborated by `lake build SlotIIAtom`
  EXIT=0 run twice, 0 sorryAx in output, and the five new
  theorems each printing the standard trio
  `[propext, Classical.choice, Quot.sound]`.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D2/D3 PORTED: section 35 of `lean/SlotIIAtom.lean` now carries
  `pumpCode`, `pump_eval`, `pump_tmCost`, `tmCost_zero`,
  `tmCost_mem` and `no_tmBarrierSlot : ¬ Nonempty TMBarrierSlot`,
  inserted before the single audit block, with `#print axioms`
  lines folded into that block and the header and audit range
  comments updated to sections 11-35. Statements and proofs are
  the shadow's, unchanged in meaning; the only adaptations are
  the main namespace (no `open`, no shadow namespace), the
  section-scoped header and docstrings, and nothing else.
- Scope held exactly: section 35 says the single fuel is our TM
  formalization choice, simultaneity and one Q are RUN 1607 spec
  (record :24457, :24460, :24467), A4 attainability is the extra
  axiom every pump needs with the item1_07 evasion as separating
  model, and the claim is only that `TMBarrierSlot` as defined
  is empty. No claim that slot (ii) in general is impossible.
- D5 NOT PORTED: `engineeredCodeBarrierSlot` stays in
  `lean/CandidateShadow.lean` as a labelled toy behaviour-grade
  inhabitant, cross-referenced in the section 35 header.
- D4 unchanged and named: generalized clock regimes stay
  conditional on A4 in the shadow rooms; phase variants remain
  spec-changes elsewhere.
- `docs/slot_ii_atom.html` not edited this loop (attainability
  room owns it this pass).
- No filler existence claimed, no claim about P vs NP, and no
  circuit lower bound, anywhere in this port.

REMAINING (named, not evaded):
- Attainability classes: which independently motivated clock
  regularities derive A4 and are themselves forced, per class
  (size clocks separate at clock=size per item1_08; other
  classes open). The pump in every regime tested needs A4 or a
  named regularity that derives it.
- Universal TM2 to OCode bridge: section 32 stays conditional
  (`TM2SimByOCode` hypothesis); no universal translation is
  claimed by section 35 or by this loop.
- Phase variants (V1 per-code clocks, V2 staged fuels, V3
  subclass restriction) remain spec-change territory in the
  shadow files, untouched by this integration.

Closures searched: name collisions in the main namespace (none
for the ported names), the shadow proofs line by line, the RUN
1607/1610/1617 record lines, and the A4 evasion file. Not
searched this loop: attainability classes beyond the cited
item1_08 result, and any TM2-grade evaluator as a schema
instance.
