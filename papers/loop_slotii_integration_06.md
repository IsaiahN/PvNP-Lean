# Integration — §41 squared candidates port

Contents (lean/SlotIIAtom.lean §41): candidateSq1Beta :
TMBetaBarrierSlot, beta = (codeSize p.1 + p.2 + 1)^2, Qb false-set
{(0,1),(9,2)}, f=(0,1), bounded N=12; candidateSq0Beta :
TMBetaBarrierSlot, beta = (codeSize p.1 + p.2)^2, false-set
{(0,1),(4,2)}, f=(0,1), bounded N=7 -- replayed from
lean/SquaredCandidateShadow.lean, reusing §36 machinery already
in the main file (codeSize/codeSize_pos, AEvalnQ with
AEvalnQ_bool_embed via algCostSq_bool, §35 tmCost_mem). AtSq is
the breakAlg algebraic pattern (value 2 at (query,0), else 0);
gap points (9,2)/(4,2) are kernel case analyses over
s+x+1=3 / s+x=2 (sq1_gap_empty_ne / sq0_gap_empty_ne), oracle-
attained by rfind' .query at input 0 under the delta-at-0 oracle.

Drift vs shadow: only mechanical. The shadow's local codeSizeSq
copy is de-duplicated onto §36 codeSize (codeSizeSq_pos ->
codeSize_pos); one redundant trailing `rfl` in algCostSq_bool
dropped (the rw closes the goal in-main; first build EXIT=1 on
exactly that, rebuilt). No statement changed; no native tokens.

Verification: lake build SlotIIAtom (in lean/) EXIT=0;
sq1_gap_empty_ne, sq0_gap_empty_ne, sq1_oracle_witness,
sq0_oracle_witness, AEvalnQ_atSq_witness_sq1,
AEvalnQ_atSq_witness_sq0, candidateSq1Beta, candidateSq0Beta
all standard trio [propext, Classical.choice, Quot.sound];
0 sorryAx in build output. Header/audit ranges updated to
§§11-41; the shadow's #print axioms folded into the audit block.

Label unchanged: FILLER-UNDER-EXTENDED-SPEC per candidate
(EXT-G + P-sq1* resp. P-sq0* premises); RUN 1607-original label
UNDECIDABLE-FROM-TEXT unchanged. No P=NP/P!=NP claim, no circuit
lower bound. §42 (bridge candidate) attempted separately after
this section.
