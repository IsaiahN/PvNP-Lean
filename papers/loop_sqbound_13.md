# WATSON loop sqbound_13 - squared clocks: structural qBound attempt for sq1K64 table measured stuck (unpair kernel), sq0 oracle kernel attempts documented, solvability unchanged

QUESTION: Continue native cleanup of the two remaining chunks
(sq1K64_table, sq0K16_oracle) and the within-block solvability
normal form. (a) sq1K64_table via structural case analysis:
exact-input query bound qB64(c,x) by recursion on c (prec factor
snd(unpair x)+1, rfind' factor 8-snd(unpair x)+1 at fuel 64,
comp via vBoundU-fed inputs), soundness by fuel/code induction,
then kernel decide on (codesUpTo 7).all (qB64 c (7-size c) <= 21)
to exclude query count 22. (b) sq0K16_oracle via symbolic prec
rounds (prec query query under threshold oracle at rounds
0,1,2 by concrete eval lemmas + rfind' assembly by hstep
equations). (c) succ/comp zero-condition normal form within
blocks (sqbound_12 blocker) for general pair induction.

DOMAIN CENSUS (per object, never averaged):
- D1 qB64 probe (this loop, scratch only, not retained):
  actors qB64 definition (exact-input recursion, prec factor
  snd(unpair x)+1 uncapped, comp via vBoundU 64 inputs, rfind'
  factor 8-snd(unpair x)+1) over codesUpTo 7 at x=7-size(c);
  currency kernel decide+kernel at maxRecDepth 10000: FAILED
  after 46s, stuck at Nat.unpair (7 - codeSize ...) reduction
  in the decidable instance - kernel Nat.unpair does not reduce
  even on these small literals inside a 134285-code all-check.
  No soundness theorem for qB64 was proved (probe only); the
  bound's ≤21 values were not kernel-verified.
- D2 sq0 oracle kernel attempts (scratch only): prec right-query
  threshold evals at rounds 0 and 1 kernel-proved by simp with
  decide-proved pair guards (round 0: some(1,1); round 1:
  some(1,3) at fuels 15/13); round 2 and rfind' assembly resist
  (simp on prec at literal round 2 unfolds to Nat.rec residuals;
  hstep equation proofs by simp only [OEvalnQ, Nat.unpaired]
  leave Nat.rec forms; raised heartbeats do not close them).
  Retained in file: none of these probe lemmas (assembly
  incomplete); sq0K16_oracle remains native chunk (2).
- D3 solvability status (unchanged from sqbound_12): proved
  depths 0 (eval_zeroCond), 1 (triangular/square), cf4 shape
  (fourth powers); representation for straight-line codes
  (sqbound_08); prec rounds for prec right query and prec succ
  queryTree shapes (sqbound_07/11); triangular composition
  for comp (rfind' (prec right query)) right (sqbound_07).
  General succ/comp simultaneous solvability within blocks:
  not proved (succ zero-conditions are boundary-case equations
  via unpair_succ_* transitions, not path equations; disjoint
  case degrades to fuel term in psi_bound).
- D4 sister cross-check (read sqbound_12): collapse_10/11
  EBexact/stopIdx exact-step sums and EBexact2 comp-at-actual-
  output bounds hit the same wall (stopIdx hitting bound =
  this room's Phi_pair question); collapse_13 EBT trajectory
  bound is the product-clock analogue of psi_bound here, with
  bound-form crossing at prec chains. No shortcut replayed
  this loop (their EBexact2Step_straight_le<=size is the
  straight-line analogue of D4-from-sqbound_08 representation
  query bound, already weaker than needed here).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-12. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (64fbd888/sqbound_12 state,
  read via grep/compile this loop; no net edits retained):
  remaining native chunks are sq1K64_table and sq0K16_oracle
  only (header items (1),(2) after sqbound_12 renumbering).
- `lean/CandidateAttainShadow.lean` pset section (read
  sqbound_12): pset/pset_sound exact pair sets by budget
  recursion; assessed again this loop for sq1K64: pset kernel
  evaluation needs the same Nat.unpair computations on
  intermediate values that D1 measured stuck, and all-oracle
  branching explodes at fuel 64 prec towers - not attempted
  beyond this assessment.
- Lean kernel behaviour measured this loop: Nat.unpair kernel
  reduction stuck even at literals <= 7 inside decide+kernel
  all-checks (D1 error term), while Nat.pair literals and
  Nat.sqrt antisymmetry arguments kernel-compute fine
  (sqbound_11/12 proofs).
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Task (a) sq1K64_table structural route: NOT kernel-proved.
  qB64 soundness was not formalised (probe definition only,
  D1), and its kernel decide is stuck at the same Nat.unpair
  wall as the direct table decide (352s sqbound_12), now
  measured at 46s on the bound function. Mathematical
  obstruction to a cheap structural bound: exact-input
  recursion with prec factor snd(unpair x)+1 summed over
  comp-fed vBoundU inputs (values up to ~4000) exceeds 21 on
  tower shapes (depth-2 prec tower at x=2: bound-level inputs
  pair 1 (pair 0 65) give factor-3 levels multiplying to
  >21), while actual queries there are 0 (rounds=snd=0) -
  a sound ≤21 bound needs fuel-aware caps (prec_iter_le
  rounds≤2 at fuel 64, rfind' steps≤8) integrated into the
  recursion, i.e. essentially psi_bound specialised, which
  gives ≤9317 not ≤21. Kept native chunk (1) with both
  measured attempts (direct table 352s, qBound 46s stuck).
- Task (b) sq0K16_oracle symbolic rounds: NOT kernel-proved.
  Round 0/1 prec evals and rfind' assembly equations partially
  kernel-proved in probes (D2), round 2/assembly resist simp
  Nat.rec unfolding. Kept native chunk (2).
- Task (c) solvability normal form: unchanged from
  sqbound_12 (depths 0/1/cf4 proved; general succ/comp
  simultaneous solvability within blocks open; disjoint case
  to fuel term). No new Lean theorem retained this loop.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; no crossing family proved; candidate bounds crossing
  gadget scale at depth>=2 are bound weakness, sqbound_09/10).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Native audit surface is now exactly
  two chunks (sq1K64_table, sq0K16_oracle), both with measured
  kernel-stuck reasons above; any future EmptyPhi-iter proof
  removing the sq1K64 table dependency would also remove the
  last table-sized native chunk.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(sqbound_12 state, no net edits retained this loop; probe
theorems in scratch were not merged). Native chunks (1)(2)
per header; all other theorems kernel standard trio.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop; sister files untouched.

Closures searched: qB64 structural bound kernel decide
(measured stuck at Nat.unpair, D1); sq0 oracle symbolic prec
rounds kernel attempts (rounds 0/1 proved in probes, round 2
and assembly resist, D2); pset route assessed against the
unpair wall (D2/WORLD); solvability status rechecked against
sqbound_12 (D3). Not searched: pset implementation for these
tables, maxHeartbeats-raised kernel decide beyond 352s on
sq1K64, general Phi_pair induction, Lean table at K=81.
