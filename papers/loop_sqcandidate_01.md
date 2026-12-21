# WATSON loop sqcandidate_01 - squared-clock candidate instances in TMBetaBarrierSlot form (kernel): sq1 gap (9,2), sq0 gap (4,2)

QUESTION: Build candidate instances at the squared clocks
beta=(s+x+1)^2 and beta=(s+x)^2 in the TMBetaBarrierSlot form
of SlotIIAtom section 36 (mirroring candidateN2Beta field by
field), using finite proved gap points only - no general
persistence verdict required. Effect terms: CANDIDATE-COMPLETE
variants under EXT-G + P-sq* labelling if every field is
kernel-green; otherwise per-field PASS/FAIL with exact blocker.

DOMAIN CENSUS (per object, never averaged):
- D1 sq1 gap point (kernel, this file): actor codes with
  betaSq1=9 (s+x+1=3 by sq1_of_beta_eq_nine): size1 leaves at
  x=1 (at most 1 empty query) and size2 rfind' of a leaf at x=0
  (at most 1 empty query before stop/exhaustion, succ case by
  three-step simp unfolding with pair-value haves); currency
  empty-unattainability of (9,2) (`sq1_gap_empty_ne`, case
  analysis on code constructors, no table/native).
- D2 sq1 oracle/breakAlg witnesses (kernel): rfind' query at
  input 0 under delta-at-0 oracle attains (9,2)
  (`sq1_oracle_witness`, simp evaluation); AtSq algebraic
  pattern (2 at (query,0), else 0) attains (9,2) via AEvalnQ
  (`AEvalnQ_atSq_witness_sq1`, simp+decide like AtStar).
- D3 sq1 candidate fields: beta=betaSq1 by rfl consistency;
  universal empty cost excludes false-set {(0,1),(9,2)} via
  beta>=4 and D1; f=(0,1) cheap (bits/actions <=1 by simp);
  breakRel by D2 oracle at (rfind' query,0); breakAlg by AtSq
  with D2 algebraic witness (AtSq_ne_one: values only 0/2);
  boundedViolators at N=12 (false costs have bits+actions
  1 and 11). Anchor `candidateSq1Beta` (kernel trio).
- D4 sq0 gap point (kernel): betaSq0=4 (s+x=2 by
  sq0_of_beta_eq_four): size1 leaves at x=1 (<=1 query) and
  rfind' leaves at x=0 (<=1, succ case exhausts fuel 4);
  currency empty-unattainability of (4,2)
  (`sq0_gap_empty_ne`). Oracle/alg witnesses at fuel 4 by the
  same simp patterns (`sq0_oracle_witness`,
  `AEvalnQ_atSq_witness_sq0`). Chosen over (16,9): fully
  kernel, no table dependency (sqbound_12 sq0K16_table is
  kernel decide+kernel but not needed here).
- D5 sq0 candidate fields: false-set {(0,1),(4,2)}, f=(0,1),
  N=7 (false costs sums 1 and 6), beta>=1 excludes (0,1) via
  beta>=1... precisely betaSq0>=1 and (0,1) has bits 0:
  universalProofTM excludes (0,1) by first component >=1 > 0
  and (4,2) by D4. Anchor `candidateSq0Beta` (kernel trio).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-15. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` section 36 (read this loop):
  TMBetaSlot/TMBetaBarrierSlot fields, candidateN2Beta
  (beta=clockNat3, optionally qBFin false-set {(1,0),(3,2)},
  algCostNat via AEvalnQ, AtStar breakAlg, boundedViolators
  N=6, universalProofTM via tmCost_mem + clock3 gap),
  AEvalnQ_bool_embed, tmCost_mem. Prediction: same field
  pattern instantiates at squared betas given one finite gap
  point per clock. Corroborated by D3/D5 (all fields kernel).
- `lean/SquaredBoundShadow.lean` (sqbound room, read via grep
  this loop): sq1 (9,2) is the clock-3 gap squared (combined
  room sq1K9, kernel oracle + native table there; here
  reproved kernel by finite cases D1, no table dependency);
  gadget2b families (sqbound_02) not needed at these points.
- Sources not opened this loop: sister candidate files
  (ProductCandidateShadow live in parallel); never ABSENT.

VERDICT (per clock):
- clockSq1 beta=(s+x+1)^2: CANDIDATE-COMPLETE variant
  (FILLER-UNDER-EXTENDED-SPEC, EXT-G + P-sq1* premise sentence
  beta=(size+input+1)^2). Gap point (9,2), fully kernel (no
  native dependency; chosen over (64,22) whose empty side
  rests on native sq1K64_table chunk (1) in the shadow file).
  breakRel: delta-at-0 oracle (fun a => a.2 = 0 as Bool via
  decide equality) at (rfind' query, 0). breakAlg: AtSq
  pattern (2 at (query,0) else 0) at same point via AEvalnQ.
  Bounded violators N=12. Every TMBetaBarrierSlot field
  kernel-green; axioms standard trio (#print axioms).
- clockSq0 beta=(s+x)^2: CANDIDATE-COMPLETE variant
  (EXT-G + P-sq0*). Gap point (4,2), fully kernel (chosen over
  (16,9) to avoid table dependency). breakRel/breakAlg as
  above at fuel 4. Bounded violators N=7. Every field
  kernel-green.
- No claim about P vs NP, no circuit lower bound, no filler
  claim beyond the EXT-G labelling (mirroring candidateN2Beta
  labelling discipline in SlotIIAtom section 36 header).

Shadow: `lake env lean SquaredCandidateShadow.lean` EXIT=0,
0 sorryAx, 0 native tokens in proof code (no native_decide
anywhere in file); #print axioms candidateSq1Beta and
candidateSq0Beta standard trio. Design/shadow only. Docs and
ledger not updated this loop; sister files untouched
(BothCollapseShadow.lean working-tree changes are the sister
room's, not staged here).

Closures searched: sq1 gap (9,2) finite cases by constructors
(kernel, D1); sq0 gap (4,2) finite cases (kernel, D4); oracle
and algebraic witnesses at both points by simp evaluation
(kernel, D2); all TMBetaBarrierSlot fields incl. universal
empty exclusion (beta>=4 resp >=1 plus gap lemmas), cheap
f=(0,1), costA_bool via AEvalnQ_bool_embed, bounded violators
at N=12 resp. N=7 (kernel, D3/D5). Not searched: candidate
variants at (64,22)/(16,9) in this file (shadow-file native
table dependencies avoided by gap-point choice), persistence
at larger squared clock values (sqbound room).
