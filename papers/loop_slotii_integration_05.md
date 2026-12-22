# Salvage — §40 product candidate port

Salvage record: the integration room died (session error) after inserting
§40 and before §41/§42 or its record. Main session verified and banked.

Contents (lean/SlotIIAtom.lean §40): productCandidate : TMBetaBarrierSlot,
beta = prodClock (size*(x+1)), Qb false-set {(0,1),(4,4)}, f=(0,1),
bounded N=9 -- replayed from lean/ProductCandidateShadow.lean
(loop_prodcandidate_01), reusing §§36-38 machinery.

Verification: lake build SlotIIAtom EXIT=0 (main session);
productCandidate standard trio [propext, Classical.choice, Quot.sound];
0 sorryAx in build output. Sections 41/42 (squared candidates, bridge
candidate ports) not started at death -- named follow-ups, not claimed.

Label unchanged: FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-prod*) only.
No P=NP/P!=NP claim.
