# WATSON loop labelling_03: spec-extension package for the clock premises

DECIDES: adopt G* plus P-N2*/P-N3*/P-N4* as an extension beside RUN 1607 (not inside it), then label each candidate under the extended spec; if a candidate lacks a field the extension requires, it stays blocked with the field named.
HOURS: one document pass; held apart from what it tells us.
PRIOR CASE: loop_labelling_watson_01 (170ee1cf), loop_labelling_watson_02 (2786f0ea): premises STILL-UNDECIDABLE-sharpened, G* implies all three instances, no instance implies another.
ANALOGUE: n/a (spec adoption pass; user direction 2026-12-21 is the outside-text provenance, recorded below, not an analogue).
LIMIT: no P=NP/P!=NP claim, no circuit lower bound, no lean edits; RUN 1607/1610/1617 text unchanged by this extension.

QUESTION (effect terms): loop_02 left each clock premise undecidable from RUN 1607 text and sharpened to a single adopting sentence. The user directs: proceed with the premises, no fork. What is the exact extension text, at which grade does it add anything, are the three betas mutually compatible under it, and what label does each candidate earn under the extended spec while keeping its RUN 1607-original label unchanged?

DOMAIN CENSUS (per candidate/grade, before verdicts; actors code/input/beta/Qb/oracle; currencies bits/actions unsummed; anchor RUN lines plus this extension):

- SlotData grade (lean/SlotIIAtom.lean:79-89, re-read this pass): fields Alg, cost, Qb, f, universalProof, hf_notQ, hf_cheap, hf_nonzero, two_algs, cost_nonconstant. Cost is already a free field `cost : Alg -> Cost` (:81). No beta field exists or is needed.
- OracleSlot grade (:254-269, re-read): adds free costO/costA fields (:265-266) with costO_empty (:267) and costA_bool (:268-269). Beta, if any, lives inside costO/costA definitions.
- TM grade TMCodeSlot (:652-668, re-read): adds `fuel : Nat` (:653) and tm_consistent at that one fuel (:658-659). This is the first grade where beta is constrained to a constant.
- N2: NatClockBarrier17 carries tm_consistent at clockNat3(p) (loop_01 census, CandidateAttainShadow:2043-2045). N3: SchemaBarrier carries tmU/tmB at sizeClock, predU=predB=True (loop_01 census). N4: ConsumedBarrier18 carries tm_consistent against costFun/evalB2, not tmCost (loop_01 census, :2462-2463). Currencies in all: bits beta coordinate, actions queries, unsummed. Anchor: RUN 1607 :24457 original label; this extension for extended label.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." (loop_slotii_subgaps_watson13.md:17)
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." (loop_slotii_subgaps_watson.md:27)
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working." (room_ch_answer_shape_junction.md:74)

Use, per line: Fig 6 :32 classifies beta-for-fuel as an instrument improvement (constant fuel instrument replaced by a p-sensitive clock instrument that still returns costs); improvement is the builder act recorded by adoption, not a derivation from RUN 1607. Fig 8 :40-42 classifies the premises, now supplied from outside RUN text by user-directed adoption (2026-12-21): honestly underivable-from-RUN-1607, supplied by adoption; the extension must say so in its own banner or it becomes a silent rewrite. Fig 5 :65-66 licenses binding the extension text as an ordinary term (section 3 below) so later passes can test candidates against it; binding is not derivation. Triangulated across three low-overlap lines, one Tether pool. WORLD: none opened.

## 3. ADOPTION TEXT (section-3-ready; extension sits beside RUN 1607/1610/1617, which stand unchanged)

PROVENANCE BANNER (part of the clause): "Extension EXT-G, adopted 2026-12-21 at user direction. This extension is not RUN 1607 text and does not amend RUN 1607 (:24457), RUN 1610 (:24460) or RUN 1617 (:24467), which stand unchanged beside it. The premises below were underivable from that text (loop_labelling_watson_02 exhaustive search) and are supplied from outside it by this adoption. Labels under this extension must cite EXT-G; labels under RUN 1607 alone are unchanged."

EXT-G (generic, existential reading mandatory): "For slot (ii) FIELDS under this extension, slot data may include a named total machine-computed oracle-independent beta : (Code x Input) -> Nat as the bits coordinate of cost, with actions the counted queries, bits and queries unsummed. Beta is existential slot data chosen by the builder of an instance; the extended spec asserts existence of slot data including beta, does not quantify over all beta, and does not assert uniqueness of beta. At TM grade, tm_consistent is read in beta form (clause TM-BETA below)."

TM-BETA (TM-grade form of EXT-G): "TMCodeSlot/TMBarrierSlot with the fuel field replaced by a beta field and tm_consistent replaced by: oracleCost O p = tmCost (fun n => O (query, n)) (beta p) p.1 p.2, for the builder-chosen beta and all oracles O and all p."

Instances (verbatim from loop_labelling_watson_02 section 3, lines 59-61):

- P-N2\*: "For slot (ii), cost(p,O) := tmCost(O, codeSize(code)+input+1) on OCode x Nat is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."
- P-N3\*: "For slot (ii), cost(p,O) := tmCost(O, codeSize(code)) on OCode x Nat, one fuel for universal and breaking sides, is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."
- P-N4\*: "For slot (ii), cost(p,O) := (steps consumed by the empty-oracle evalB2 run of p at fuelOf/budgetOf, queries of the O run) is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."

## 4. CONSISTENCY AND GRADE ANALYSIS

Consistency (permissive form): the extended spec is an existential over slot data. An instance is a tuple (beta, cost definitions, Qb, f, universal, breakRel, breakAlg, boundedViolators, kernel receipt). N2 supplies beta=clockNat3, N3 beta=sizeClock, N4 beta=clockFun-with-evalB2-cost (see TM note below); distinct witnesses of one existential do not conflict, exactly as distinct cost functions in SlotData do not conflict. No clause in EXT-G asserts "for all beta" (that would be refuted by pump-type betas) or "the beta" (uniqueness, loop_02: incompatible). With the existential reading fixed in the banner text, P-N2*/P-N3*/P-N4* are mutually compatible by construction.

Grade analysis, precisely:

- SlotData grade: EXT-G is CONSERVATIVE (adds nothing). SlotData.cost is already a free field (:81); slotII_all quantifies over any SlotData. A beta-clock instance maps to SlotData with cost := its empty-oracle cost and no extension needed. RUN 1607-original undecidability was never about this grade; it was about whether beta-clock cost models instantiate ALL PPT pricing, a question SlotData abstraction brackets.
- OracleSlot/CodeSlot grade: also conservative. costO/costA are free fields (:265-266) subject only to costO_empty and costA_bool; each candidate's oracle/alg costs already have beta inside their definitions. BarrierFree exit data (breakRel/breakAlg/boundedViolators) is unchanged by EXT-G.
- TM grade: EXT-G is a genuine EXTENSION (strict widening). Original TMCodeSlot fixes bits := one constant fuel (:653, :658-659). TM-BETA replaces the constant with builder-chosen beta(p). Original TM instances remain instances (constant beta is a beta), so the extension is monotone over TM grade: nothing previously admissible is excluded, pump kills at constant beta remain kills of those instances, not of the grade.
- TM2 grade: EXT-G says nothing. Checker/simulation obligations to TM2 (sister lanes, matrix FINCHK/TM2full columns) are outside this extension; labelling below is at SlotIIAtom TM (OCode evaluator) grade, the grade of TMCodeSlot/TMBarrierSlot and of all three candidate structures.

## 5. VERDICTS UNDER THE EXTENDED SPEC (per candidate; original labels unchanged beside them)

- N2: **FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N2\*)**. At TM grade its existing tm_consistent field is already in TM-BETA form at beta=clockNat3, so EXT-G covers it with no new field. RUN 1607-original label: UNDECIDABLE-FROM-TEXT (loop_01/02, unchanged).
- N3: **FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N3\*)**. tmU/tmB at sizeClock are already TM-BETA form at beta=sizeClock, one beta both sides. RUN 1607-original label: UNDECIDABLE-FROM-TEXT (unchanged).
- N4: **FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N4\*), with the evaluator clause named**: EXT-G/TM-BETA alone does NOT cover N4, because its tm_consistent is against costFun/evalB2 (bits=empty-oracle consumed steps, queries from evalB2), not tmCost at beta. P-N4\* supplies exactly that cost definition, so under the full package (EXT-G plus instances) N4 fills; under EXT-G alone it would remain blocked at TM grade for missing evaluator clause. RUN 1607-original label: UNDECIDABLE-FROM-TEXT (unchanged).

Named residues EXT-G does not decide (not beta blockers, recorded so the label is not overread): strict part-7 reading (0 Classical.choice) versus evaluator-inherited standard trio, common to every TM-grade instance; TM2-grade checker/simulation (sister lanes). Neither is altered by adoption.

Uniqueness sweep (task 3): docs slot_ii_atom.html and ledger contain no uniqueness assertion for beta (hits are "modelling choice in this file" for the constant fuel and "no clause fixes the bits coordinate", both correct as statements about original text/formalization). Matrix vocabulary "SPEC-CHANGE where V2/V3" (matrix.md:25) refers to staged split-Q and restricted-subclass forms, which stay spec-changes; no uniqueness wording was found to strike. Matrix N2/N3/N4 home cells updated to the extended label this pass (see ANCHOR).

Cost if wrong: labelling under EXT-G while citing RUN 1607 would launder an adoption into a derivation; the banner and dual labels prevent that. Undoable: yes, documentation adoption; kernel facts unchanged. Reversed by: rescinding EXT-G (labels revert to loop_02 undecidable), or a banked binding beta clause in NOT SEARCHED scope contradicting an instance.

## ANCHOR

papers/loop_labelling_watson_01.md, papers/loop_labelling_watson_02.md section 3 lines 59-63 (instance sentences verbatim); lean/SlotIIAtom.lean:79-89 (SlotData), :254-269 (OracleSlot), :652-668 (TMCodeSlot); lean/CandidateAttainShadow.lean candidate structures per loop_01 census; papers/candidates_item1/matrix.md:25, :48, :62-63 (labelling cells updated this pass); docs/slot_ii_atom.html and papers/candidates_item1/ledger.md labelling updated this pass. Adoption provenance: user direction 2026-12-21 (proceed with the premises), outside RUN text.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND. FILLER LABELS ABOVE ARE UNDER EXT-G ONLY; UNDER RUN 1607 ALONE THE LABEL REMAINS UNDECIDABLE-FROM-TEXT. THE KERNEL IS THE ARBITER.
