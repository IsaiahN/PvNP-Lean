# loop_bridgeinst_01: concrete bridge instantiation invented (Circ datatype, costs, QbBridge, size obstruction)

DECIDES: the concrete slot (ii) instantiation over Bool circuits invented in lean/BridgeInstShadow.lean sections 0 to 5 and 7 (section 6 is loop_bridgeinst_02), and the per-field status table below.
HOURS: one kernel pass; sister rooms BridgeSpectraShadow (spectra) and BridgeTransferShadow (conditional transfer) read-only.
LIMIT: no P=NP/P!=NP claim, no circuit lower bound claim. Williams shape is a labelled CONDITIONAL skeleton only.

QUESTION (effect terms): SlotIIAtom slot (ii) fields were abstract (free cost, Qb, costO, costA). Effect: no concrete circuit dynamics filled the fields, so bridge verdicts could not be checked against an actual evaluator. This pass invents the datatype, evaluator, cost coordinates, and Qb shape, proves the cheap concrete lemmas kernel-side, and marks every field CONCRETE, CONDITIONAL, or NO-CONCRETE-CONTENT.

DOMAIN CENSUS (actors and currencies, before verdicts):
- Actors: Alg = Circ x Nat (circuit plus assignment code; assign code i = Nat.testBit code i); oracle O answering Nat query indices; algebraic oracle answering Int query values in {0,1,2} after clamping (section 6, next loop record).
- Currencies: bits and actions kept as an unsummed pair (Cost = Nat x Nat, SlotIIAtom section 0). Bits here is INVENTED as frozen empty-run steps (bridgeBeta), actions is counted oracle queries under the actual oracle. Bits is deliberately not raw circSize: section 5 proves raw size beta has a full empty spectrum, so no breaking witness exists there.
- Anchor: SlotIIAtom section 0 to 2 (SlotData :79-89), section 9 (OracleSlot :254-269, BarrierFree :363-368), section 12 (TMBarrierSlot :688-695), section 36 (TMBetaSlot :5207-5234), read this pass; labelling EXT-G/TM-BETA in papers/loop_labelling_watson_03.md section 3; Williams audit in papers/loop_slotii_subgaps_watson13b_candidate.md section 3 (external module at toolchain v4.33.1 vs project v4.36.0, headline conditional only, not re-opened here); attainability map in papers/clock_grouping_coverage.md (G1 code-only, G2 linear, G3 polynomial, G4 no-gap, G5 consumed groups).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies this pass as improving the returning instrument (the abstract slot fields plus the sister spectra evaluator accounting) rather than describing a filler from scratch. Fig 8 :40-42 classifies TM-grade grounding as unreachable-at-this-budget, not underivable: a Circ to OCode coding preserving steps and queries is a finite search obligation, named GAP_CIRCUIT_TM_GROUNDING below. Fig 5 :65-66 licenses binding the invented Circ, bridgeBeta, and QbBridge as ordinary terms so later passes (including bridgeinst_02 breaks) can test them; binding is not derivation of any frontier claim.

WORLD (only pinned in-tree sources actually opened this pass):
- lean/.lake/packages/FormalPapers/PaperLib/Computability/Circuit/Defs/Basic.lean: BooleanCircuit.Wire/Gate/Circuit, De Morgan gates compl/inf/sup, Circuit.eval over a general Boolean algebra. Opened head this pass. No oracle gate, no query or step counting.
- lean/.lake/packages/FormalPapers/PaperLib/Computability/Circuit/Formula.lean: BooleanCircuit.Formula.eval, Formula.toCircuit, gateSize/depth measures. Opened head this pass.
- lean/.lake/packages/FormalPapers/PaperLib/Computability/Circuit/Barrington.lean: BooleanCircuit.ModCircuit, InACC0, parity_in_acc0 (ACC0-grade analogue class exists in pinned sources). Filename and header hits opened this pass.
- lean/.lake/packages/FormalPapers/PaperLib/Computability/Circuit/ACC0TorusDegree.lean: exists_polylog_torusDegree_of_mem_ACC0. Header hits opened this pass.
- No CircuitSAT algorithm and no Williams transfer theorem found in the opened pinned Circuit folder; whole-tree keyword search over PaperLib returned only unrelated hits (topology, statistics, Proth-Williams primes) plus the Circuit files above. Mathlib Computability filename census: no circuit datatype file.
- lean/BridgeSpectraShadow.lean (sister room, read-only, untracked at read time): local stand-in Circ/evalC with the same (value, queries, steps) accounting and a lazy iteC gate; B-size verdict (full spectrum at size beta) corroborates the section 5 obstruction proved independently here.

Datatype choice: REUSE of BooleanCircuit.Circuit REJECTED for slot dynamics (no oracle gates, no query counting, indexed straight-line wires over a general Boolean algebra), INVENT tree Circ with oracleLeaf/oracleOf and lazy iteC here, accounting aligned with BridgeSpectraShadow so spectra verdicts port.

## VERDICT per field (BridgeInstShadow.lean sections 4, 5, 7)

- Alg, cost: CONCRETE. costEmpty p = oracleCostBridge (fun _ => false) p, total by structural recursion.
- Qb: CONCRETE definition QbBridge, false exactly at (0,1) and (3,6). INVENTED shape: (3,6) is the consumed-beta gap point (section 6 breaks land there; empty costs provably avoid it).
- f, hf_notQ, hf_cheap, hf_nonzero: CONCRETE, f = (0,1), kernel lemmas f_notQBridge, f_cheapBridge, f_nonzeroBridge.
- universalProof: CONCRETE, universalBridge (kernel). bits = empty steps >= 1 kills (0,1); empty queries <= empty steps kills (3,6). This was loop task (a); no counterexample circuit exists under this Qb.
- two_algs, cost_nonconstant: CONCRETE, two_algsBridge and cost_nonconstantBridge ((1,0) vs (1,1)).
- costO, costO_empty: CONCRETE definitions oracleCostBridge and costOAlg_empty (section 6 completes the Alg-level pair).
- costA, costA_bool: CONDITIONAL-IN-THIS-RECORD, discharged in loop_bridgeinst_02 (clamped AevalC, AevalC_bool_embed).
- boundedViolators: CONCRETE, boundedViolatorsBridge with N = 10 (finite false-set; false points have sums 1 and 9). This was loop task (b); no infinite false family under QbBridge.
- breakRel, breakAlg: CONDITIONAL-IN-THIS-RECORD, discharged in loop_bridgeinst_02 at branchCirc ((3,6) via always-true oracle; via value-2 algebraic oracle).
- tm_consistent / tm_consistent_beta (TM grade): NO-CONCRETE-CONTENT. tmCost is the OCode evaluator; our cost is circuit steps/queries. Named gap GAP_CIRCUIT_TM_GROUNDING (a Circ to OCode coding preserving value, steps, queries). Instantiation claimed only at SlotData/OracleSlot/BarrierFree grade.
- Circuit class strength (ACC0/P-poly restriction): NO-CONCRETE-CONTENT. All Circ, no size/depth restriction. InACC0 exists pinned (Barrington.lean) but no instance is built.
- Williams implication: CONDITIONAL skeleton only (section 7). FastSkel t := forall c, t c * t c < 2^(maxInput c + 1) (beats brute force, exponent < 1 shape); LowerShapeSkel := unbounded minimal agreeing-circuit size; WilliamsTransferHyp.transfer is the named hypothesis field; williams_conditional derives the shape from that field only. No instance claimed, no lower bound proved.

Kernel lemmas proved this pass: evalC_det, steps_pos, queries_le_steps, queries_le_size, steps_le_size (queries and steps bounded by circSize; steps >= 1), evalC_congr_inputs, CircSAT with brute-force checker satBool complete and sound (circSAT_iff_satBool; trivial bound 2^(maxInput+1) realized as a decidable finite search), exists_empty_size_queries, sizeCost_empty_attained, no_break_sizeBeta (size beta admits no breaking witness for any universal Qb: the obstruction that forces consumed-steps bits), universalBridge, boundedViolatorsBridge, cost_nonconstantBridge.

Size-beta note: no_break_sizeBeta is stated at the index-oracle level of sizeCost. The Alg-oracle level follows the same spectrum (sister BridgeSpectraShadow B-size reaches the same full-spectrum verdict for its evalC); not re-proved here at Alg level.

Verification: lake env lean BridgeInstShadow.lean EXIT=0 at part-1 state; #print axioms lines in file: 0 sorryAx, no native_decide, axioms subset of {propext, Classical.choice, Quot.sound} as printed. No P=NP/P!=NP claim, no circuit lower bound.

ANCHOR: lean/BridgeInstShadow.lean (sections 0 to 5, 7 in this commit); lean/SlotIIAtom.lean:79-89, :254-269, :363-368, :688-695, :5207-5234; papers/loop_labelling_watson_03.md section 3; papers/loop_slotii_subgaps_watson13b_candidate.md section 3; papers/clock_grouping_coverage.md; pinned PaperLib Computability/Circuit files itemized in WORLD above.
