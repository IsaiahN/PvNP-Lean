# WATSON loop item1_17 - invent N2 (finite false set, natural clock, AEvalnQ): CANDIDATE-COMPLETE variant

QUESTION: Candidate N2 in the natural-clock class: Qb false
exactly on the proved-finite set {(1,0),(3,2)}, algCost defined
by the AEvalnQ evaluator (item1_16) - are ALL TM-mirrored
fields kernel-green in one structure instance?
Effect terms: N1 died only on boundedViolators. A finite false
set repairs exactly that field while keeping universal
(clock-3 completeness), breakRel (clock-3 witness), hf_cheap
(f=(1,0) - note (3,2) itself does NOT meet TM hf_cheap bounds,
recorded in item1_16), and replaces the stipulated algCost
override of item1_14 with a genuine evaluator. If breakAlg
finds an AEvalnQ witness, N2 is the first CANDIDATE-COMPLETE
object in a toy-capped class (variant label retained).

DOMAIN CENSUS (per field, never averaged):
- D1 universal/hf: actors clock-3 completeness, f=(1,0);
  currency false-set avoidance; anchor candidateN2.universal.
- D2 breakRel: actors mask-1 oracle at rfind'(query); currency
  (3,2) attainment; anchor clock3_witness_oracle (item1_14).
- D3 breakAlg: actors AEvalnQ, AtStar (value 2 at (query,0));
  currency algebraic queries at clock 3; anchor
  AEvalnQ_atStar_witness, algCostNat_atStar_witness.
- D4 costA_bool: actors AEvalnQ bool embedding; currency
  evaluator agreement; anchor algCostNat_bool (item1_16).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-16. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- AEvalnQ witness search outcome (this loop, kernel): AtStar
  (2 at (query,0), else 0) makes AEvalnQ on rfind'(query) at
  fuel 3 output (1,2): first query returns 2 (clamped Int
  answer visible downstream, rfind continues), second returns
  0 (stop), total queries 2 at clock 3. Agreement holds
  (value 2 at exactly the queried point is vacuous for the
  0/1-agreement antecedent). Prediction from item1_16 lemma
  design (value-2 visible downstream) corroborated.
- Item1_14 clock-3 evasion (relied on): same Qb false set and
  universal/breakRel proofs, there with stipulated algCost
  override. N2 replaces exactly that field with the evaluator;
  all other fields re-proved in candidateN2, none inherited
  by assertion.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per field, candidateN2, natural clock):
- tm_consistent PASS (rfl, oracleCost := tmCost at clock).
- universal PASS (clock>=2 excludes (1,0); clock-3 completeness
  excludes (3,2) empty; clock!=3 excludes by bits).
- hf_notQ PASS, hf_cheap PASS at f=(1,0) (bits 1, actions 0),
  hf_nonzero PASS; (3,2) as break point does not meet
  hf_cheap and is not used as f - recorded.
- two_codes PASS, cost_nonconstant PASS ((zero,1) vs
  (query,1) at clock 3: (3,0) vs (3,1)).
- costA_bool PASS (algCostNat_bool via AEvalnQ_bool_embed).
- breakRel PASS (mask testBit 1 at witness3Pair).
- breakAlg PASS (AtStar witness above; agreement by
  2-at-(query,0) vacuity, kernel).
- boundedViolators PASS (N=6; false sums 1 and 5).
- Label: CANDIDATE-COMPLETE (variant) - every field green in
  one instance, kernel EXIT=0, 0 sorryAx, standard trio.
  SPEC-CHANGE vs SIM single-fuel (per-code natural clock) and
  RUN 1617 caveat applies to any staging reading; this is NOT
  a slot-(ii) filler claim. Checker obligation (TMConstructivePoly
  for qBFin SlotData) on paper only: finite false set, sister
  finite-table machinery is the named route (PENDING-SISTER
  cell in matrix), not kernel-checked here.
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0.
Design/shadow only: no P=NP or P!=NP claim, no circuit lower
bound. Docs/matrix/ledger updated this loop.

Closures searched: AEvalnQ value-2 witness at clock 3.
Not searched this loop: secondary classes (size/consumed
evaluator upgrades, next loops), checker instantiation.
