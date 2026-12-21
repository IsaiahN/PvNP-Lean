# WATSON loop slotii integration 03 - port candidate N3 (section 37) and N4 consumed (section 38)

QUESTION: Can candidates N3 and N4, labelled FILLER-UNDER-
EXTENDED-SPEC in loop_labelling_watson_03, be carried by
`lean/SlotIIAtom.lean` itself, N3 directly at TM-BETA (section
36) and N4 under its P-N4* consumed-cost clause, without
touching the sister shadow rooms or the strict single-fuel
emptiness of section 35?
Effect terms: the main file then holds all three EXT-G
candidates beside the definitions they widen (N2 in section 36,
N3 in section 37, N4 in section 38), each with its exact
labelling scope attached at the point of the instance. Split
commits per section were instructed: section 37 landed first
(`070c0b91`, green), and section 38 was to be reported blocked
with the exact error rather than committed red if its port
broke beyond mechanical adaptation. It did not.

DOMAIN CENSUS (per object, never averaged; ordered upstream first):
- D1 adoption provenance: actors EXT-G/TM-BETA/P-N3*/P-N4*
  sentences and the unchanged RUN 1607/1610/1617 lines;
  currency premises supplied by adoption versus derived;
  anchor `papers/loop_labelling_watson_03.md` section 3
  (P-N3* line 37, P-N4* line 38) and sections 4-5.
- D2 N3 beta class: actors `sizeClock p = codeSize p.1` as the
  one beta on both sides, `sizeQb`; currency syntactic size as
  bits; anchor section 37 `candidateN3Beta` in
  `lean/SlotIIAtom.lean`.
- D3 N3 spectrum: actors generated size-4 table at inputs
  below 4, guard-exhausted inputs at or above 4; currency
  empty-oracle attainment of `(4, 4)`; anchor `size4_all_ok`,
  `size4_empty_ne`, `tmCost_guard`, `witness_oracle_cost`.
- D4 N4 consumed class: actors `evalB2` replica, `clockFun`
  (empty-oracle consumed steps frozen as bits), `costFun`
  (evalB2 queries as actions); currency consumed steps versus
  allotted fuel; anchor section 38 `ConsumedBetaSlot` clause
  and `candidateN4Consumed`.
- D5 algebraic sides: actors `AEvalnQ` (section 36 machinery,
  N3 `algCostSizeEv`) and `evalB2A` (N4 `algCostCons`) with
  bool-embed lemmas; currency value-2 algebraic answers;
  anchor `AEvalnQ_atStar_size4`, `evalB2A_bool_embed`,
  `algCostCons_atLoop`.
- D6 neighbours: actors section 35 single-fuel class and the
  read-only sister shadows; currency constant-beta versus
  chosen/computed beta; anchor `no_tmBarrierSlot` and the
  sister files in WORLD.

TETHER (primary, verbatim canonical text, quoted before verdicts
as recorded in `papers/loop_labelling_watson_03.md` lines 20-22,
read in the section 36 pass and re-read here via section 3):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Reading: each port improves the running shadow
instrument into the main file rather than describing a new one
(Fig 6 :32); the premises stay honestly adoption-supplied, not
RUN-derived (Fig 8 :40-42); and both instances are bound as
ordinary terms with their EXT-G scope written on them (Fig 5
:65-66). N4 additionally shows the Fig 8 distinction inside the
model itself: allotted fuel is the budget, consumed steps are
what the clock reads.

WORLD (secondary, only in-tree sources actually opened this loop):
- `lean/CandidateAttainShadow.lean`: N3 segments (`sizeClock`,
  `witnessCode`/`witnessPair`/`witness_oracle_cost`, `sizeQb`,
  `sizeEvasionBase` universal/two/nonconstant proofs,
  `sizeEvasionBarrier` break/bounded proofs, `size4_all_ok` +
  `size4_empty_ne` kernel chunk, `tmCost_guard`, and
  `candidateN3` with `sizeWitnessPair`/`algCostSizeEv`/
  `AEvalnQ_atStar_size4`); N4 segments (`evalB2`,
  `evalB2_queries_le_consumed`, `fuelOf`/`budgetOf`/`clockFun`/
  `costFun`, `costFun_empty_queries_le_clock`,
  `evalB2_consumed_pos`, `clockFun_pos`, loop witness
  `loopCode`/`loopPair`/`loopClock`/`loop_oracle_cost`,
  `costFun_empty_ne`, `evalB2A` + `evalB2A_bool_embed`,
  `algCostCons` + bool, `qBCons`, `AtLoop` witness,
  `candidateN4` and its `ConsumedSlot18`/`ConsumedBarrier18`
  shapes). Prediction: no replayed name collides in the main
  namespace (inventory grep: zero hits), the size-4 chunk is
  kernel `decide +kernel` with no compiled-evaluation token,
  and both candidate chains print the standard trio.
  Corroborated by grep and by the audit prints below.
- `lean/SlotIIAtom.lean` section 36 (own port, re-read this
  loop): `TMBetaSlot`/`TMBetaBarrierSlot` fields and the
  replayed machinery (`codeSize`, `evalB`/`costB_eq_tmCost`,
  generated table with `exactList`, `AEvalnQ` with
  `AEvalnQ_bool_embed`, `AtStar`, section 35 `tmCost_mem`).
  Prediction: N3 needs only the size-4 chunk and `tmCost_guard`
  beyond section 36; N4 needs the evalB2 chain on top.
  Corroborated by the two green builds.
- `lean/ConsumedCandidateShadow.lean` (read-only; `evalB2A`,
  `evalB2A_bool_embed`, `consBarrierMultiMachine` located by
  grep and read at the located segments): prediction: its
  evalB2A chain is the same machinery `candidateN4` was built
  on in CandidateAttainShadow, so the AttainShadow segments
  are the faithful replay source for `candidateN4`'s exact
  cost defs. Corroborated: `algCostCons`/`evalB2A_bool_embed`
  text matches in purpose and shape; AttainShadow versions
  replayed, ConsumedCandidateShadow not edited.
- `lean/SquaredBoundShadow.lean` and
  `lean/BothCollapseShadow.lean`: not opened beyond their
  headers/grep presence this loop; not edited (sister rooms
  live there read-only for this room).
- `papers/loop_labelling_watson_03.md` section 3 (read this
  loop): P-N3* and P-N4* sentences verbatim, TM-BETA clause,
  and the section 5 verdicts used for labelling scope.
- Build output this loop: section 37 first build EXIT=1 on one
  mechanical drift (redundant `rfl` in `costA_bool`, rw closes
  the goal in the main file; removed). Section 38 first build
  EXIT=1 on an ordering bug in my assembly (structures
  referencing `costFun` before its replayed definition;
  machinery moved before the structures). Both rebuilt
  EXIT=0; final verification build twice EXIT=0, output grepped
  0 errors / 0 sorryAx, and `SlotIIAtom.lean` grepped clean of
  the compiled-evaluation token.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D2/D3/D5 (N3) PORTED, commit `070c0b91`: section 37
  `candidateN3Beta : TMBetaBarrierSlot`, per field: `beta :=
  sizeClock` (`fun p => codeSize p.1`, exact shadow form);
  `oracleCost` via `tmCost` at beta (`tm_consistent_beta` by
  `rfl`); `universalProofTM` by size-4 completeness
  (`size4_all_ok`, `decide +kernel`, axioms `[propext]` only)
  plus guard exhaustion (`tmCost_guard`); `algCost :=
  algCostSizeEv` via section 36 `AEvalnQ` (`costA_bool` by
  bool-embed, one redundant trailing `rfl` dropped);
  `Qb := sizeQb` false-set `{(0, 1), (4, 4)}`, `f := (0, 1)`,
  hf trio; two codes and nonconstant cost at clocks 4 vs 1;
  `breakRel` at `witnessPair` attaining `(4, 4)`
  (`witness_oracle_cost`); `breakAlg` by `AtStar`
  (`AEvalnQ_atStar_size4`); `boundedViolators` at `N = 9`.
- D4/D5 (N4) PORTED: section 38 defines `ConsumedBetaSlot`
  (TMBeta-mirrored fields, no free beta field;
  `tm_consistent_consumed : oracleCost O p = costFun
  (fun n => O (OCode.query, n)) p`, header states the exact
  `costFun`/`clockFun` defs and NOT tmCost-at-beta) and
  `ConsumedBetaBarrierSlot`, then `candidateN4Consumed`, per
  field: `oracleCost` the projected `costFun` (`rfl` clause);
  `universalProofTM` by queries-at-most-consumed
  (`costFun_empty_queries_le_clock` via
  `evalB2_queries_le_consumed`, plus `clockFun_pos`, combined
  as `costFun_empty_ne`); `algCost := algCostCons` via
  `evalB2A` (`costA_bool` by `algCostCons_bool`);
  `Qb := qBCons` false-set `{(0, 1), (4, 16)}`, `f := (0, 1)`,
  hf trio; two codes and nonconstant cost (clocks 4 vs 1);
  `breakRel` loop witness attaining `(4, 16)`
  (`loop_oracle_cost`); `breakAlg` by `AtLoop`
  (`algCostCons_atLoop`); `boundedViolators` at `N = 21`.
- Labelling held exactly: N3 is FILLER-UNDER-EXTENDED-SPEC
  (EXT-G + P-N3*), N4 is FILLER-UNDER-EXTENDED-SPEC (EXT-G +
  P-N4*, evaluator clause named); both RUN 1607-original
  labels remain UNDECIDABLE-FROM-TEXT. No filler claim beyond
  these labellings, no claim about P vs NP, no circuit lower
  bound.
- Axioms: every new printed item (`candidateN3Beta`,
  `candidateN4Consumed`, and the replayed lemmas
  `size4_empty_ne`, `witness_oracle_cost`, `AEvalnQ_atStar_size4`,
  `algCostSizeEv_atStar`, `evalB2_queries_le_consumed`,
  `costFun_empty_queries_le_clock`, `clockFun_pos`,
  `loopClock`, `loop_oracle_cost`, `costFun_empty_ne`,
  `evalB2A_bool_embed`, `algCostCons_bool`, `evalB2A_atLoop`,
  `algCostCons_atLoop`) prints the standard trio, except
  `size4_all_ok` at `[propext]` only. No compiled-evaluation
  token anywhere in `lean/SlotIIAtom.lean` (grep clean).
- Docs: one line added in `docs/slot_ii_atom.html` at the
  EXT-G paragraph noting section 36 `candidateN2Beta`,
  section 37 `candidateN3Beta` and section 38
  `candidateN4Consumed` in the main file; no other docs edits.
- D6 unchanged: single-fuel `TMBarrierSlot` remains empty by
  section 35; sister shadow files untouched (the dirty
  `BothCollapseShadow.lean` modification and untracked
  `SqScratchPsi.lean` in the worktree are that room's, left
  unstaged).

REMAINING (named, not evaded):
- Attainability/beta classification in general: three
  inhabited beta classes now sit in the main file; which
  classes admit barrier slots at all stays open.
- Universal TM2 to OCode bridge (section 32 conditional) and
  TM2-grade checker obligations: outside EXT-G, unchanged.
- Strict part-7 reading (0 Classical.choice) versus the
  evaluator-inherited standard trio: labelling_03 residue,
  unaltered; every section 36-38 instance carries the trio.
- N4's evaluator clause is discharged by replaying `evalB2`
  in-file; any future consumed variant with a different
  evaluator needs its own clause port, not this one.

Closures searched: collision inventory for both replayed
closures (none), dependency segments of `candidateN3`/
`candidateN4` line by line, ConsumedCandidateShadow evalB2A
segments for cross-check. Not searched this loop: other beta
classes, TM2 grades, sister-room internals.
