# Integration — §42 bridge candidate port

Contents (lean/SlotIIAtom.lean §42): CircBetaSlot /
CircBetaBarrierSlot (section 36 TMBetaSlot/TMBetaBarrierSlot
form mirrored to circuit objects ObjC = Circ × (Nat -> Bool),
with the concrete P-concrete* cost clause
oracleCost O p = (beta p, queriesOf O p.2 p.1) in place of
tm_consistent_beta, cf. section 38 ConsumedBetaSlot), and
bridgeCandidate : CircBetaBarrierSlot at betaCons
(frozen-empty consumed steps), Qb := circQb false-set
{(0,1),(3,6)}, f=(0,1), bounded N=10 -- replayed from
lean/BridgeCandidateShadow.lean (loop bridgecandidate_01):
Circ datatype with lazy-iteC evalC, queriesOf/stepsOf,
queries_le_steps, steps_pos, algebraic evalAC with
evalAC_bool_embed, oracleChain/branchCirc witnesses,
oracleCostC/algCostC, AtStarC breakAlg pattern.

Gap point (3,6): empty-unattainable since betaCons >= 1
(steps_pos, kills (0,1)) and empty queries <= steps
(queries_le_steps, at most 3 at frozen beta 3); attained by
the always-true oracle (branchCirc_oracle_cost) and
algebraically by AtStarC (algCostC_atStarC), both kernel
decide (no axioms).

Drift vs shadow: none beyond namespace placement. Collision
inventory against sections 36-41 machinery was empty (no
Circ/evalC/evalAC/betaCons/oracleChain/... in the main file),
so no CircB* prefixing was needed and shadow names are kept
verbatim (CircBetaBarrierSlot, bridgeCandidate as specified).
Provenance caveat carried in the section header from the
shadow: evaluator replayed from BridgeSpectraShadow's
stand-in via BridgeCandidateShadow; if BridgeInstShadow
lands with a different evaluator (e.g. eager IF), the (3,6)
witness must be rechecked. No native tokens.

Verification: lake build SlotIIAtom (in lean/) EXIT=0 on the
first build of this section; queries_le_steps/steps_pos
[propext, Quot.sound], evalAC_bool_embed/algCostC_bool and
bridgeCandidate standard trio [propext, Classical.choice,
Quot.sound], branchCirc_empty_cost/branchCirc_oracle_cost/
algCostC_atStarC no axioms; 0 sorryAx in build output.
Header/audit ranges updated to §§11-42; the shadow's
#print axioms (plus branchCirc_empty_cost) folded into the
audit block.

Label unchanged: FILLER-UNDER-EXTENDED-SPEC
(EXT-G + P-concrete* premise) only. No P=NP/P!=NP claim, no
circuit lower bound.
