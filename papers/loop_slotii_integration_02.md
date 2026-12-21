# WATSON loop slotii integration 02 - port TM-BETA + candidate N2 as section 36

QUESTION: Can the TM-BETA structure (EXT-G adoption) and candidate
N2 be carried by `lean/SlotIIAtom.lean` itself as section 36, with
the single-fuel emptiness of section 35 left standing beside it?
Effect terms: the main proof file gains the wider beta-clock
admissibility class and one kernel-checked instance in it, so the
EXT-G labelling of loop_labelling_watson_03 has a home beside the
definitions it widens, and the contrast (constant beta empty,
natural-clock beta inhabited) is checkable in one file. If the
port had broken the build beyond mechanical fixes, the
instruction was to restore the file to HEAD and report; a green
build is the deciding evidence for keeping it.

DOMAIN CENSUS (per object, never averaged; ordered upstream first):
- D1 adoption provenance: actors EXT-G/TM-BETA adoption text and
  the unchanged RUN 1607/1610/1617 lines; currency premises
  supplied by adoption versus derived from RUN text; anchor
  `papers/loop_labelling_watson_03.md` section 3 (banner, EXT-G,
  TM-BETA, P-N2*) and sections 4-5 (grade analysis, verdicts).
- D2 beta structure: actors `TMBetaSlot`/`TMBetaBarrierSlot`
  mirrored on `TMCodeSlot`/`TMBarrierSlot` (sections 10-12) with
  `beta` replacing `fuel`; currency per-code/input clock versus
  one global fuel; anchor section 36 structures in
  `lean/SlotIIAtom.lean`.
- D3 candidate instance: actors `candidateN2Beta` at
  `beta := clockNat3` (size+input+1), `Qb := qBFin`, `f := (1, 0)`;
  currency every mirrored field discharged; anchor the instance
  and its field list in the verdict below.
- D4 machine machinery: actors `codeSize`, generated code table,
  `evalB`/`costB` replica, `AEvalnQ` evaluator, `AtStar` witness;
  currency kernel computation versus stipulation; anchor the
  replayed shadow segments named in WORLD.
- D5 neighbouring grades: actors section 35 single-fuel class
  and the sister shadow rooms; currency constant-beta versus
  chosen-beta admissibility; anchor `no_tmBarrierSlot` (section
  35) and the read-only sister files in WORLD.

TETHER (primary, verbatim canonical text, quoted before verdicts
as recorded in `papers/loop_labelling_watson_03.md` lines 20-22,
read this loop):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Reading: replacing the constant-fuel instrument by
the beta-clock instrument is an improvement of a worse instrument
already returning something (Fig 6 :32); the premises are honestly
supplied from outside RUN text by adoption, not derived (Fig 8
:40-42 scope discipline, as applied in labelling_03); and the
extension plus instance are bound as ordinary terms with scope
written on them, so they stay refusable (Fig 5 :65-66).

WORLD (secondary, only in-tree sources actually opened this loop):
- `lean/CandidateAttainShadow.lean`: `candidateN2` (lines
  2283-2414) and exactly its dependency closure, replayed
  mechanically: `codeSize`/`codeEqB`/positivity (19-60), `evalB`
  replica with `evalB_eq_OEvalnQ`, `costB`, `costB_eq_tmCost`
  (101-220), generated table `exactOf`/`codesExactSucc`/
  `codesBySize`/`codesUpTo` (222-245), table completeness through
  `mem_codesUpTo_self` (257-441), clock-3 completeness, gap and
  oracle witness with `clockNat3`, `witness3Pair` (1810-1858),
  `AEvalnQ` with `AEvalnQ_bool_embed`, `algCostNat`,
  `algCostNat_bool` (1985-2152), `qBFin` (2286-2291), `AtStar`
  with its witness lemmas (2320-2336). Prediction: no name in
  this closure collides in the main namespace, and the chain
  carries no `native_decide`. Corroborated by inventory grep
  before editing (zero hits for every replayed name in
  `lean/SlotIIAtom.lean`) and by `#print axioms candidateN2Beta`
  printing the standard trio only.
- `lean/SlotIIAtom.lean` sections 10-12 (`TMCodeSlot`,
  `TMBarrierSlot`, `tm_code_all`), section 35 (pump section,
  insertion point and style), header and audit block (read this
  loop). Prediction: `TMBetaSlot` mirrors the TM slot fields
  with `beta` in the `fuel` slot, and section 35's `tmCost_mem`
  serves the shadow copy's role unchanged. Corroborated by the
  green build; one mechanical drift found and fixed (below).
- `papers/loop_labelling_watson_03.md` sections 3-5 (read this
  loop): EXT-G banner and TM-BETA sentence, grade analysis
  (conservative at SlotData grade, widening at TM grade), and
  the N2 verdict FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N2*) with
  RUN 1607-original label UNDECIDABLE-FROM-TEXT unchanged.
  Prediction: no contradiction with section 35, different beta
  admissibility. Corroborates the section 36 header scoping.
- `lean/SquaredBoundShadow.lean` and
  `lean/BothCollapseShadow.lean` (headers read, grep for
  `candidateN2`/`TMBeta`/`clockNat3`: no hits; edited: no).
  Sister rooms read-only this pass, as instructed.
- Build output this loop: first build EXIT=1 on one mechanical
  drift (`algCostNat_bool`: trailing `rfl` after `rw` reports no
  goals in the main file, where the shadow needed it; removed,
  statement unchanged). Rebuild EXIT=0, 0 sorryAx; second
  verification build after cleanup likewise EXIT=0 (see
  verdict). `candidateN2Beta`, `clock3_complete`, `clock3_gap`,
  `clock3_witness_oracle`, `AEvalnQ_bool_embed`,
  `algCostNat_bool`, `AEvalnQ_atStar_witness`,
  `algCostNat_atStar_witness`, `mem_codesUpTo_self` each print
  `[propext, Classical.choice, Quot.sound]`.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D2 PORTED: section 36 defines `TMBetaSlot` (fields of
  `TMCodeSlot` with `beta : OCode x Nat -> Nat` replacing `fuel`
  and `tm_consistent_beta` at `beta p`) and `TMBetaBarrierSlot`
  extending it with `breakRel`, `breakAlg`, `boundedViolators`
  verbatim from `TMBarrierSlot`. Header and audit ranges updated
  to sections 11-36; `#print axioms` lines folded into the single
  audit block.
- D3/D4 PORTED: `candidateN2Beta : TMBetaBarrierSlot` with, per
  field: `beta := clockNat3`; `oracleCost` the `tmCost` at
  `beta p` (`tm_consistent_beta` by `rfl`); `algCost :=
  algCostNat` via `AEvalnQ` (`costA_bool` by
  `algCostNat_bool`); `Qb := qBFin`, false exactly at `(1, 0)`
  and `(3, 2)`; `f := (1, 0)` with `hf_notQ`, `hf_cheap`,
  `hf_nonzero`; `universalProofTM` by clock-3 completeness plus
  gap (`clock3_complete`, `clock3_gap`); `two_codes` and
  nonconstant cost at clock 3; `breakRel` by the testBit-1
  oracle at `witness3Pair` (`clock3_witness_oracle`);
  `breakAlg` by `AtStar` (`algCostNat_atStar_witness`);
  `boundedViolators` at `N = 6`. Kernel-checked, standard trio,
  no `native_decide` anywhere in the chain.
- Labelling held exactly: `candidateN2Beta` carries the
  labelling_03 verdict FILLER-UNDER-EXTENDED-SPEC (EXT-G +
  P-N2*) and nothing more; its RUN 1607-original label stays
  UNDECIDABLE-FROM-TEXT. No filler claim beyond
  candidateN2-under-EXT-G, no claim about P vs NP, no circuit
  lower bound. `docs/` not edited (labelling room owns that
  wording, already landed).
- D5 unchanged: single-fuel `TMBarrierSlot` remains empty by
  section 35 `no_tmBarrierSlot`; no contradiction, different
  beta admissibility, stated in the section 36 header. Sister
  shadow files untouched.
- Build: `lake build SlotIIAtom` EXIT=0 twice (second after
  deleting the first buildlog), output grepped: 0 errors, 0
  sorryAx. One proof-text drift vs shadow, mechanical only:
  the trailing `rfl` in `algCostNat_bool` removed (see WORLD);
  every statement identical, all other proofs verbatim.

REMAINING (named, not evaded):
- Attainability classes in general: section 36 inhabits one
  beta (natural clock); which beta classes admit barrier slots
  at all is the open classification, unchanged by this port.
- Universal TM2 to OCode bridge: section 32 remains conditional
  (`TM2SimByOCode` hypothesis); TM2-grade checker obligations
  are outside EXT-G (labelling_03 section 4 residue).
- Candidates N3/N4 under EXT-G: labelled in labelling_03, not
  ported here; N4 additionally needs its evaluator clause.
- Strict part-7 reading (0 Classical.choice) versus the
  evaluator-inherited standard trio: named residue in
  labelling_03 section 5, unaltered by this port.

Closures searched: name collisions for the whole replayed
closure (none), the shadow dependency segments line by line,
and the labelling_03 sections 3-5 text. Not searched this
loop: N3/N4 instances, other beta classes, TM2 grades.
