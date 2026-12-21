# loop_bridgeinst_02: CONDITIONAL fields discharged concretely (breakAlg via clamped AevalC, OracleSlot and BarrierFree instances)

DECIDES: the three CONDITIONAL fields left by loop_bridgeinst_01 (costA/costA_bool, breakRel, breakAlg) are now CONCRETE kernel theorems in lean/BridgeInstShadow.lean section 6, packaged as bridgeOracleSlot and bridgeBarrierFree; universalProof and boundedViolators were already CONCRETE in loop_bridgeinst_01 and are re-affirmed below.
HOURS: one kernel pass.
LIMIT: no P=NP/P!=NP claim, no circuit lower bound claim. TM grade remains NO-CONCRETE-CONTENT (GAP_CIRCUIT_TM_GROUNDING, loop_bridgeinst_01).

QUESTION (effect terms): loop_bridgeinst_01 left costA_bool, breakRel, breakAlg conditional. Effect if left conditional: the bridge instantiation would satisfy SlotData but not the BarrierFree witness fields, so the clause-3 evasions would be untested at circuit grade. This pass proves them concretely or names the exact obstruction.

DOMAIN CENSUS (actors and currencies, before verdicts):
- Actors: Alg = Circ x Nat as in loop_bridgeinst_01; Alg-level Bool oracle O : Alg -> Bool and algebraic oracle At : Alg -> Int, with the query index n encoded into the second component as Nat.pair code n (costOAlg, algCostBridge).
- Currencies: bits = frozen empty-run steps (bridgeBeta), actions = counted queries (Bool) or counted clamped-algebraic queries (Int), unsummed pair.
- Anchor: SlotIIAtom section 9 (OracleSlot :254-269 AlgAgreement :285-286, BarrierFree :363-368), section 36 AEvalnQ clamp pattern (:5694, value 1 stays 1, value 2 stays 2, else 0), loop_bridgeinst_01 field table.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies section 6 as the instrument improvement (the AEvalnQ clamp instrument replayed at circuit grade, improving the loop_01 cost pair until it returns breaking witnesses). Fig 8 :40-42 classifies the remaining TM-grade gap as unreachable-at-budget (a finite Circ to OCode coding search), not underivable-in-principle; the breaks here are found terms, not new atoms. Fig 5 :65-66 licenses AtTwo and branchCirc as ordinary bound terms; their kernel decide receipts refuse or confirm them by the same test as everything else. WORLD: none opened this pass beyond loop_bridgeinst_01 sources and SlotIIAtom section 36 (read in loop_bridgeinst_01).

## VERDICTS per CONDITIONAL field (section 6)

- (a) universalProof: CONCRETE (proved in loop_bridgeinst_01 as universalBridge, unchanged here). Empty-oracle cost spectrum: bits = steps >= 1 and actions = empty queries <= steps, so (0,1) and (3,6) are both empty-unattainable. No counterexample circuit; QbBridge needed no reshaping.
- (b) boundedViolators: CONCRETE (proved in loop_bridgeinst_01 as boundedViolatorsBridge, N = 10). QbBridge false-set is the finite pair {(0,1), (3,6)} with sums 1 and 9; no infinite false family.
- (c1) Algebraic evaluator: CONCRETE AevalC with Nat values in {0,1,2} (clampA mirrors AEvalnQ: 1 stays 1, 2 stays 2, else 0; NOT/AND/OR extend the Bool operations with 2 as neither-true-nor-false; iteC routes to the then-branch iff the condition value is not 0, so 2 routes like true; on Bool inputs this is exactly evalC).
- (c2) costA_bool analogue: CONCRETE algCostBridge_bool, from AevalC_bool_embed (value, queries, and steps of AevalC at the Bool-embedded oracle reproduce evalC, proved by induction on Circ).
- (c3) breakRel: CONCRETE breakRelBridge. Witness: always-true Alg-oracle at branchCirc = iteC (oracleLeaf 0) (oChain 4) constF, assignment code 0. Empty run: (false, 1, 3), so bridgeBeta = 3. True-oracle run: (true, 6, 7). Cost (3,6), QbBridge false. Kernel receipts branchCirc_empty, branchCirc_true_oracle by decide.
- (c4) breakAlg: CONCRETE breakAlgBridge. Witness AtTwo (answers 2 exactly at query index 0 of code 0, else 0) at branchCirc: AtTwo_agree_empty proves AlgAgreement with the empty Bool oracle (AtTwo values are 2 or 0, so the {0,1}-valued agreement hypothesis forces 0); branchCirc_Aeval_two by decide gives AevalC value (2, 6, 7): the condition value 2 routes to the then-branch, queries 6 at frozen beta 3, cost (3,6), QbBridge false.

Packaging: bridgeOracleSlot : OracleSlot is fully concrete (Alg, cost, Qb, f, universalProof, hf fields, two_algs, cost_nonconstant, costO, costA, costO_empty, costA_bool all kernel terms), and bridgeBarrierFree : BarrierFree bridgeOracleSlot assembles breakRelBridge, breakAlgBridge, boundedViolatorsBridge. Derived: bridge_not_relativizing, bridge_not_algebrizing, bridge_nonNatural (SlotIIAtom BarrierFree projections).

Still CONDITIONAL/NO-CONCRETE after this pass (unchanged, named):
- TM/TMBeta grounding (tm_consistent_beta): NO-CONCRETE-CONTENT, GAP_CIRCUIT_TM_GROUNDING. bridgeOracleSlot is at OracleSlot grade over Alg = Circ x Nat, not over OCode x Nat with tmCost.
- Williams transfer: CONDITIONAL skeleton (named WilliamsTransferHyp.transfer field), no instance; no circuit lower bound claimed.
- Size-beta breaks: impossible (no_break_sizeBeta, loop_bridgeinst_01); consumed-steps bits is the load-bearing choice, mirroring the sister BridgeSpectraShadow B-consumed separation (read-only there, replayed here in circuit form as branchCirc).

Verification: lake env lean BridgeInstShadow.lean EXIT=0; #print axioms for section 6 declarations (AevalC_bool_embed, algCostBridge_bool, branchCirc_empty, branchCirc_true_oracle, branchCirc_Aeval_two, breakRelBridge, breakAlgBridge, bridgeOracleSlot, bridgeBarrierFree): 0 sorryAx, no native_decide, axioms subset of {propext, Classical.choice, Quot.sound}. No P=NP/P!=NP claim, no circuit lower bound.

ANCHOR: lean/BridgeInstShadow.lean section 6 (clampA/AevalC block, costOAlg/algCostBridge, branchCirc, AtTwo, bridgeOracleSlot, bridgeBarrierFree); papers/loop_bridgeinst_01.md field table; lean/SlotIIAtom.lean:254-269, :285-286, :363-368, :5678-5694 (AEvalnQ clamp source).
