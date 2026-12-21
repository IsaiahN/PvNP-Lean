# WATSON loop prodcandidate_01 - product-clock candidate (finite false-set recipe, N2 template)

QUESTION: Does the product clock kappa(p) = size(p) * (x + 1) admit a
complete finite false-set candidate in the TMBetaBarrierSlot form
(SlotIIAtom section 36), on the candidateN2 template (natural clock,
false-set {(1,0),(3,2)}): beta := prodClock, oracleCost by tmCost at
beta, Qb false exactly on {(0,1),(4,4)} (the two clockProd gap shapes
from loop_combinedclock_01), f := (0,1), algCost via AEvalnQ at beta?
Effect terms: a green instance here gives a second clock family
(product, with a pure-size representation at every clock value)
beside the natural and size clocks, and tests whether the finite
false-set recipe transports across clock shapes or was an accident
of the size clock. A failure at any field names the exact field
where the product clock resists the recipe.

DOMAIN CENSUS (per object, never averaged):
- D1 template: actors NatClockBarrier17/candidateN2
  (CandidateAttainShadow lines 2293-2414) and its SlotIIAtom
  section 36 port candidateN2Beta; currency field shapes and proof
  patterns (tm_consistent by rfl, universal by tmCost_mem plus a
  completeness table, breakAlg by AtStar threshold pattern,
  boundedViolators by false-point sums).
- D2 target form: actors TMBetaSlot/TMBetaBarrierSlot (SlotIIAtom
  lines 5207-5234); currency the exact field list a shadow instance
  must fill (beta, oracleCost, algCost, Qb, f, tm_consistent_beta,
  universalProofTM, hf_notQ, hf_cheap, hf_nonzero, two_codes,
  cost_nonconstant, costA_bool, breakRel, breakAlg,
  boundedViolators).
- D3 empty-unattainability at (4,4): actors the three product
  representations of clock value 4, namely (s,x) = (1,3), (2,1),
  (4,0); currency tmCost (fun _ => false) 4 c x != (4,4).
  Anchors: prod_cases4 (replayed), prodSize1_ok and prodSize2_ok
  (kernel decide +kernel over exactList 1 and exactList 2 in this
  file), size4_empty_ne (SlotIIAtom section 37, kernel).
  Pump note: prod_pump_range / prod_pump_capacity ((2q'+1) divides
  K, read in CombinedClockShadow and BothCollapseShadow) at K = 4
  covers only q' with 2q'+1 dividing 4, so the pump range alone
  does not exclude q' = 4; the finite representation split above
  is what closes (4,4), exactly as the combined room's
  prodK4_table did there (disclosed native_decide there; kernel
  here).
- D4 breaking witnesses at (4,4): actors the delta-at-0 Boolean
  oracle (fun n => Nat.testBit 1 n) on rfind' (pair query query)
  at input 0 (breakRel; replayed prodK4_oracle, kernel decide)
  and the algebraic oracle AtStar (value 2 exactly at (query,0),
  else 0) on the same code at the same input (breakAlg; via
  SlotIIAtom AEvalnQ_atStar_size4 at fuel 4, since
  prodClock (that code, 0) = 4 * (0 + 1) = 4 by rfl).
- D5 bounded violators and f: actors the false points (0,1) and
  (4,4) with coordinate sums 1 and 8; currency N = 9 exceeding
  both sums, f := (0,1) with bits 0 <= 1, actions 1 <= 1,
  f != (0,0), Qb f = false.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-17 and
combinedclock_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- lean/CandidateAttainShadow.lean (read candidateN2 region,
  lines 2130-2509): structure fields, qBFin false-set, algCostNat
  via AEvalnQ, AtStar breakAlg pattern, boundedViolators proof
  pattern. Prediction: the same field patterns transport to the
  product clock with beta replaced and the clock-3 completeness
  lemma replaced by a product-clock empty-unattainability lemma.
  Corroborated field by field below. This file was not edited
  (sister room owns it).
- lean/SlotIIAtom.lean section 36 (lines 5165-5274, 5115-5164,
  5700-5964) and section 37 head (lines 5955-6163): TMBetaSlot /
  TMBetaBarrierSlot field forms, candidateN2Beta as the target
  instance shape, tmCost_mem, costB with costB_eq_tmCost,
  exactList with mem_exactList, AEvalnQ with AEvalnQ_bool_embed,
  AtStar with AEvalnQ_atStar_size4, size4_empty_ne, sizeQb.
  Prediction: importing SlotIIAtom supplies every replayed
  dependency except the product empty-unattainability lemma.
  Corroborated: the new file imports SlotIIAtom only.
- papers/loop_combinedclock_01.md (read in full): product clock
  gap points (4,4) and (5,4) proved not-attainable-breaking,
  delta-at-0 witnesses rfind' (pair query query) and
  pair (rfind' query) (rfind' query), pump ranges
  prod_pump_range and prod_pump_range_odd. Prediction: the (4,4)
  gap point with its delta-at-0 witness is the breakRel and
  breakAlg point for the candidate. Corroborated.
- lean/CombinedClockShadow.lean product regions (lines 540-679,
  880-979): clockProd definition, prod_cases4, prodK4_table
  (disclosed native_decide there), prodK4_empty_ne,
  prodK4_oracle (kernel decide), clockProd_not_attainable.
  Replayed here with attribution; the file was not edited.
  Prediction: prodK4_empty_ne transports once its native table
  chunk is replaced by a kernel representation split.
  Corroborated (size 4 reuses SlotIIAtom.size4_empty_ne; sizes 1
  and 2 are new kernel decide +kernel checks prodSize1_ok and
  prodSize2_ok).
- lean/BothCollapseShadow.lean (grep opened, clockProd pump
  region lines 402-614 read at statement level): clockProd
  convention matches, prod_pump_capacity at line 549
  (2q'+1 divides K gives empty attainment). Prediction: pump
  capacity at K = 4 is too weak alone to exclude (4,4), so the
  finite spectrum check is load-bearing. Corroborated; the pump
  lemma is not needed in the new file.
- Head note: the brief named PvNP-Lean HEAD near 055727e1; the
  working tree HEAD at loop start was d9fb4790, which already
  contains the section 36/37/38 SlotIIAtom ports. All reads above
  are at that HEAD.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per field; kernel = standard trio, no native anywhere):
- beta := prodClock, oracleCost := tmCost at prodClock p,
  tm_consistent_beta := fun _ _ => rfl. GREEN.
- Qb := fun c => !(c = (0,1) || c = (4,4)), false-set
  {(0,1),(4,4)} by definition. GREEN (prodQb_true_of_ne by simp).
- f := (0,1): hf_notQ by simp, hf_cheap (bits 0 <= 1,
  actions 1 <= 1) by simp, hf_nonzero by simp. GREEN.
- universalProofTM: for every p, Qb (empty cost at prodClock p)
  = true. Clock coordinate 0 excluded since prodClock p =
  size * (x+1) >= 1 (Nat.mul_pos with codeSize_pos, kernel
  omega), which kills (0,1); clock coordinate 4 with 4 queries
  excluded by prodK4_empty_ne (representation split (1,3),
  (2,1), (4,0); sizes 1 and 2 kernel decide +kernel, size 4 via
  SlotIIAtom.size4_empty_ne), which is the kernel replay of the
  combined room empty-unattainability at (4,4). GREEN.
- two_codes: (rfind' (pair query query), 0) vs (.zero, 0), by
  decide. GREEN.
- cost_nonconstant: (.zero, 1) vs (.query, 1), both at product
  clock 2, empty costs (2,0) vs (2,1) by simp [tmCost, OEvalnQ]
  after the rfl clock equations. GREEN.
- algCost := algCostProd (AEvalnQ at prodClock p, tmCost shape);
  costA_bool by algCostProd_bool, which unfolds and rewrites
  AEvalnQ_bool_embed (SlotIIAtom section 36). GREEN.
- breakRel: Boolean oracle fun a => Nat.testBit 1 a.2 at
  (rfind' (pair query query), 0), product clock 4 by rfl,
  tmCost = (4,4) by prodK4_oracle (kernel decide, replayed from
  CombinedClockShadow with attribution), Qb (4,4) = false by
  simp. GREEN.
- breakAlg: AtStar (value 2 at (query,0), else 0) at the same
  pair; the Atild-constraint clause by the candidateN2 pattern
  (by_cases on (query,0), simp [AtStar]); algCostProd AtStar
  = (4,4) by algCostProd_atStar via AEvalnQ_atStar_size4, so
  Qb = false. GREEN. The (5,4) fallback false-set was not
  needed: (4,4) breaks algebraically at the product clock
  because the size-clock AtStar witness code has size 4 and
  input 0, where prodClock and sizeClock agree.
- boundedViolators: N = 9; false points have sums 1 and 8,
  both < 9, and Qb is true elsewhere by definition; proof by
  the two by_cases on (0,1) and (4,4) with simp [bits, actions]
  at the hypothesis. GREEN.
- Instance: productCandidate : TMBetaBarrierSlot with all
  fields above in one instance (CANDIDATE-COMPLETE, product-clock
  variant). Label: FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-prod*
  premise admitting kappa = s * (x+1)), exactly as the labelling
  room labelled N2/N3/N4. No RUN 1607 label is claimed; the
  RUN 1607-original label remains UNDECIDABLE-FROM-TEXT,
  unchanged.
- Shadow: lake env lean ProductCandidateShadow.lean EXIT=0;
  #print axioms for prod_cases4, prodSize1_ok (propext only),
  prodSize2_ok (propext only), prodK4_empty_ne, prodK4_oracle,
  algCostProd_bool, algCostProd_atStar, productCandidate all
  standard trio [propext, Classical.choice, Quot.sound] subset;
  0 sorryAx; no Lean.ofReduceBool (no native_decide anywhere).
- The (5,4) gap point from combinedclock_01 is not used: the
  candidate false-set is {(0,1),(4,4)}. Whether (5,4) empty
  unattainability plus a second algebraic witness gives an
  alternative false-set {(0,1),(5,4)} at this clock was not
  searched this loop (not needed, and no claim made).
- Design/shadow only: no filler existence claimed beyond the
  EXT-G + P-prod* labelling above, no P=NP or P!=NP claim, no
  circuit lower bound. Docs and ledger not updated this loop
  (follow-up only).

Closures searched: every TMBetaBarrierSlot field at the product
clock (beta, oracleCost, algCost, Qb, f, tm_consistent_beta,
universalProofTM via the three clock-4 representations,
hf_notQ, hf_cheap, hf_nonzero, two_codes, cost_nonconstant at
worked clock 2, costA_bool via AEvalnQ_bool_embed, breakRel and
breakAlg at (4,4), boundedViolators at N = 9). Not searched:
false-set variants at (5,4) or larger clock values, porting
this instance into SlotIIAtom main file (sister room owns that
file), any general empty-bound lemma at the product clock.
