# WATSON loop bridgecandidate_01 - concrete circuit candidate at the separated consumed beta

QUESTION (task 5 branch check first): Is any concrete circuit beta
SEPARATED (empty-unattainable yet oracle-attained gap point at the
concrete clock), per the sister spectra room? If yes, invent the
concrete candidate there by the finite false-set recipe; if no beta
is separated, report QUEUED-BLOCKED-BY-VERDICT and do no candidate
work. Effect terms: a separated beta with a kernel gap point is
exactly the raw material the recipe needs (universal from empty
unattainability, breakRel from the oracle witness); no separated
beta means no finite false-set candidate at any concrete circuit
clock from this spectra list, and the transfer room's T1 fires
instead.

BRANCH TAKEN: SEPARATED branch. Per-beta spectra verdicts (sister
room `lean/BridgeSpectraShadow.lean`, read in full this loop):
- B-size (beta = circuit size): breaking-attainable, NOT separated
  (`size_attainableBreaking`, `size_not_separated`); also not full
  spectrum-rich (`size_not_spectrumRich`, fiber 1 count 2 empty).
- B-steps (run-measured steps pair): breaking-attainable, derived
  by NOT step-padding (`steps_attainableBreaking`); no separation
  is available since steps and queries are measured on one run.
- B-consumed (frozen-empty beta, P-N4* analogue): SEPARATED at the
  kernel gap point `(3, 6)` (`consumed_separated`): `branchCirc`
  (lazy ite on oracleLeaf 0, then-branch oracleChain 4) has empty
  beta 3 with 1 empty query, the always-true oracle attains 6
  queries at beta 3, and every beta-3 fiber circuit has empty
  queries at most 3. Hence the candidate below is built at
  B-consumed with false-set `{(0, 1), (3, 6)}`.

DOMAIN CENSUS (per object, never averaged):
- D1 spectra verdicts: actors the three betas above; currency
  separated versus attainable per beta. Anchors in
  BridgeSpectraShadow: `size_attainableBreaking`,
  `steps_attainableBreaking`, `consumed_separated`,
  `queries_le_steps`, `queries_le_size`.
- D2 concrete costs: actors `evalC` (value, queries, steps with
  lazy iteC), `betaCons p = stepsOf emptyO p`, `oracleCostC O p =
  (betaCons p, queriesOf O p)`; currency the P-concrete* clause
  (frozen-empty consumed beta, actions from the same run).
- D3 empty-unattainability: actors false points `(0, 1)` and
  `(3, 6)`; currency beta >= 1 (`steps_pos`) kills `(0, 1)`, and
  empty queries <= empty steps (`queries_le_steps`) kills `(3, 6)`
  in the beta-3 fiber. No finite table is needed: both bounds are
  structural inductions over Circ.
- D4 breaking witnesses: actors the always-true Boolean oracle on
  `branchCirc` (breakRel, `(3, 6)` by kernel decide) and the
  algebraic oracle `AtStarC` (value 2 at gate 0, else 0) on the
  same circuit (breakAlg: the nonzero cond flips the lazy branch
  to the then side, 6 algebraic queries by kernel decide).
- D5 algebraic evaluator: actor `evalAC` (Int oracle answers read
  as true iff nonzero, evalB2A-style); currency
  `evalAC_bool_embed` (full triple agreement under Bool embedding,
  by Circ induction), hence `costA_bool`.
- D6 bounded violators and f: actors `(0, 1)` (sum 1) and `(3, 6)`
  (sum 9); currency `N = 10`, `f := (0, 1)`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-17, combinedclock_01
and prodcandidate_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- lean/BridgeSpectraShadow.lean (read in full; sister room file,
  untracked in tree at loop start, not edited): Circ datatype,
  evalC with lazy iteC, queriesOf/stepsOf/sizeC, the three beta
  verdicts above, branchCirc and its decide facts
  (branchCirc_empty_steps, branchCirc_oracle_queries, both
  axiom-free). Prediction: B-consumed separates at (3, 6) and the
  same witness breaks both sides. Corroborated as a verdict; see
  build note next.
- Build check this loop: `lake env lean BridgeSpectraShadow.lean`
  EXIT=1 as it stands in tree (errors in its iteC induction cases
  for queries_le_steps/queries_le_size/steps_pos, in the notChain
  query/step lemmas where the induction hypothesis is not
  generalised over the circuit, and one false probe statement;
  queries_le_steps and consumed_separated then carry sorryAx).
  The concrete witness decide facts are unaffected (no axioms).
  This loop's file replays the same statements with fixed proofs
  (unfold in hypotheses as well as goal, close lazy branches by
  split) and builds EXIT=0; the fix is documented in the new
  file header. Sister file not edited (sister room owns it).
- lean/BridgeInstShadow.lean: NOT PRESENT at loop start (checked
  by listing lean/); it landed untracked during this loop. Its
  header (first 60 lines) was opened after landing: it invents
  the aligned Circ/evalC accounting (lazy iteC, query/step
  counting), bridgeBeta = empty-run steps, and QbBridge false
  exactly at (0, 1) and (3, 6). Prediction from that header: the
  consumed-beta candidate choices here match the instantiation
  room's independent ones. Corroborated at header level only;
  no theorem from that file is imported or relied on, and its
  full field table was not read this loop.
- lean/SlotIIAtom.lean sections 36-38 (read in earlier loops,
  rechecked at prodcandidate_01): TMBetaSlot/TMBetaBarrierSlot
  field forms, candidateN2Beta/N3Beta patterns, ConsumedBetaSlot
  (section 38) as the precedent for replacing tm_consistent_beta
  by a named consumed-cost clause. Prediction: the circuit
  candidate is the section 38 move one datatype over.
  Corroborated in the structure below.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per field; kernel = standard trio, no native anywhere):
- beta := betaCons (frozen-empty consumed steps, the concrete
  separated beta), oracleCost := oracleCostC (P-concrete*
  clause: `(steps_empty(p), queries_O(p))`), cost_consistent by
  rfl. GREEN. The clause differs from tm_consistent_beta
  (tmCost-at-beta over OCode), so the instance type is the
  circuit mirror CircBetaBarrierSlot in section 36 form, with
  the P-clause named, following the section 38 precedent; no
  TMBetaBarrierSlot instance over OCode is claimed.
- Qb := circQb, false-set {(0,1),(3,6)} by definition. GREEN.
- f := (0,1): hf_notQ, hf_cheap (0 <= 1, 1 <= 1), hf_nonzero by
  simp. GREEN. (0,1) is the cheapest false point and is
  unattainable here since betaCons >= 1, so no substitute false
  point was needed.
- universalProofTM: every empty cost has Qb true: (0,1) excluded
  by steps_pos (beta >= 1); (3,6) excluded by queries_le_steps
  at the empty oracle (queries <= steps = beta = 3 < 6). GREEN.
- two_codes: (branchCirc, falseA) vs (.constF, falseA) by
  head-constructor discrimination. GREEN.
- cost_nonconstant: empty costs (3,1) vs (1,0) by kernel decide.
  GREEN.
- algCost := algCostC via evalAC (algebraic circuit evaluator,
  Int oracle read as nonzero-true); costA_bool by
  algCostC_bool from evalAC_bool_embed (Circ induction, all
  three components agree under Bool embedding). GREEN.
- breakRel: always-true oracle on branchCirc, cost (3,6) by
  kernel decide (branchCirc_oracle_cost, replayed;
  axiom-free). GREEN.
- breakAlg: AtStarC (value 2 at gate 0, else 0) on branchCirc:
  the cond gate reads nonzero as true, the lazy branch flips to
  oracleChain 4, algebraic queries 6, algCostC = (3,6) by kernel
  decide (algCostC_atStarC, axiom-free); value-2 constraint
  clause by the candidateN2 pattern. GREEN.
- boundedViolators: N = 10 (false sums 1 and 9). GREEN.
- Instance: bridgeCandidate : CircBetaBarrierSlot, all fields
  kernel-green in one instance. Label: CANDIDATE-COMPLETE under
  FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-concrete*) only. No
  RUN 1607 filler label claimed. No P=NP or P!=NP claim, and no
  circuit lower bound claim (the (3,6) gap is a spectra
  separation at a frozen beta, not a size lower bound).
- Shadow: lake env lean BridgeCandidateShadow.lean EXIT=0;
  #print axioms: queries_le_steps and steps_pos [propext,
  Quot.sound]; evalAC_bool_embed, algCostC_bool,
  bridgeCandidate standard trio; branchCirc_oracle_cost and
  algCostC_atStarC axiom-free; 0 sorryAx; no native_decide.
- Replay debt named: if BridgeInstShadow lands with different
  evalC accounting (eager iteC, different step counts), the
  (3,6) witness and betaCons must be rechecked against it; its
  header as opened states aligned lazy accounting, so no
  mismatch is known. Porting this instance into SlotIIAtom main
  file was not done (sister room owns that file).
- Design/shadow only: docs and ledger not updated this loop
  (follow-up only).

Closures searched: spectra verdict for all three concrete betas
(B-size, B-steps attainable; B-consumed separated at (3,6));
every CircBetaBarrierSlot field at B-consumed (beta, concrete
cost clause, algebraic evaluator agreement, universal via two
structural bounds, both breaks at (3,6), bounded violators,
f constraints, two codes, nonconstant cost). Not searched:
candidates at B-size or B-steps (no gap point exists there by
the spectra verdicts), other false-sets at B-consumed, porting
into SlotIIAtom.
