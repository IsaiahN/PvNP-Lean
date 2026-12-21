# WATSON loop sqbound_12 - squared clocks: native cleanup 6 of 8 removed (kernel), remaining sq1K64 table + sq0 oracle documented; within-block solvability unchanged (depths 0/1/cf4)

QUESTION: (1) Housekeeping first: eliminate remaining native
chunks from SquaredBoundShadow.lean (sq1K64_table,
sq0K16_table, sq0K16_oracle, empty_hitting_long finite checks)
via kernel decide/pset/symbolic methods or document measured
blowup and shrink to smallest certified sub-check. Goal zero
native tokens. (2) Within-block simultaneous solvability for
succ-containing components and Phi_pair integration vs gadget
at k=M+2 (carried from sqbound_10/11 analysis).

DOMAIN CENSUS (per object, never averaged):
- D1 sq0K16_table kernel (this loop): actor codesUpTo 4 (320
  codes) at fuel 16 via costB; currency kernel
  `decide +kernel` at maxRecDepth 10000 succeeds (measured
  compile this loop). Replaces native chunk (2) of sqbound_11.
- D2 sq1K64_table measured failure: actor codesUpTo 7 (134285
  codes) at fuel 64; currency kernel decide+kernel at
  maxRecDepth 10000 fails to reduce after 352s (measured;
  reduction stuck in OEvalnQ match on generated codes,
  Nat.unpair kernel unfolding). Kept native, renumbered (1).
  pset route assessed: exact pair sets over all oracles branch
  exponentially in query count for prec towers at fuel 64, and
  deterministic empty pset is the same kernel evaluation that
  sticks; not attempted beyond this assessment + the sqbound_11
  kernel-decide failure of the same table at default limits.
- D3 sq0K16_oracle kernel attempts (measured failures): actor
  rfind' (prec query query) at threshold 1, fuel 16; currency:
  direct simp/decide stick on Nat.rec unfolding of prec at
  literal rounds (heartbeat timeouts at one-step hstep simp
  and at assembly simp, this loop); prec evaluations at rounds
  0/1 do go through kernel simp with decide-proved guards, but
  round 2 and rfind assembly resist. Kept native, renumbered
  (2); smallest certified kernel sub-checks (prec round 0/1
  evaluations) were proved during attempts but not retained as
  standalone theorems (the retained theorem remains the direct
  native_decide of the whole witness).
- D4 empty_hitting_long finite checks kernel (this loop):
  actors phiTrip nonvanishing on [7,42), fuel guards, and
  phiSum phiTrip 7 35 = 123; currency all kernel now:
  nonvanishing by contradiction via pair_fst_zero + triangular
  arithmetic (t<=2 cases), guards by pair_mono bounds with
  decide-proved pair literals (pair kernel-computes), step sum
  by phiSum unfolding (repeat unfold) + scripted phiTrip value
  haves via Nat.pair representations and Nat.unpair_pair
  rewrites (kernel decide on Nat.pair literals only; Nat.unpair
  of literals never kernel-evaluated directly).
- D5 within-block solvability status (unchanged this loop):
  depth-0 (eval_zeroCond, sqbound_10), depth-1 triangular/
  square (sqbound_04), cf4 fourth-power (sqbound_06) proved;
  general succ/comp simultaneous solvability within blocks
  unproved (succ zero-conditions are boundary-case equations
  via unpair_succ_* transitions sqbound_09, not pure path
  equations; disjoint case degrades to fuel term in
  psi_bound). Sister EBexact/stopIdx (loop_collapse_10/11,
  read sqbound_10/11) hits the same wall from exact-step side.
- D6 units/gadget (kernel, sqbound_09/10): gadget value
  <= k^2 at k=M+2; candidate Phi_pair reaches k^2 scale at
  depth>=2 in clock units (bound-form crossing); actual
  families (cf4L k^(11/8), witness 123 at k=63, towers replica
  k^(7/4)) below gadget, no proved crossing family.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-11. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` pset section (read this
  loop, lines 1421-1539): pset/pset_sound exact pair sets over
  all oracles by budget recursion, subset tables by kernel
  decide+kernel (item1_21). Prediction used in D2 assessment:
  pset computation itself needs kernel evaluation of unpair on
  intermediate values, so it does not bypass the sq1K64 kernel
  stuck point; assessed not attempted for that table.
- `lean/SquaredBoundShadow.lean` (this room's file at
  64fbd888, edited this loop): evalB/costB tables, gadget2b
  lemmas, fiber/succ lemmas as base pieces.
- Lean kernel behaviour measured this loop: Nat.pair literals
  kernel-compute under decide (used D1/D4); Nat.unpair literals
  do not (decide stuck at (Nat.unpair 7).2.ble, phiTrip literal
  goals); prec simp unfolding at literal rounds loops through
  Nat.rec equation forms (heartbeat timeouts, D3).
- Sources not opened this loop: sister files beyond records
  cited sqbound_10/11; never ABSENT.

VERDICT (per item, then per clock):
- Task 2 housekeeping: native chunks 8 -> 2. Removed this loop:
  sq0K16_table (D1 kernel decide+kernel) and all
  empty_hitting_long finite checks (D4 kernel). Remaining
  native, renumbered (1) sq1K64_table (352s kernel stuck,
  D2) and (2) sq0K16_oracle (Nat.rec simp timeouts, D3).
  Goal zero native tokens not achieved; remainders are the
  smallest certified checks available by these routes (whole
  finite tables/witness evaluations, no smaller kernel form
  found this loop).
- Task 1 solvability: unchanged from sqbound_11. General
  Phi_pair by coordDepth induction with succ boundary split:
  not proved. Proved depths: 0 (D1-sqbound_10), 1
  (triangular/square), cf4 shape (fourth powers). Exact
  blocker: simultaneous solvability of succ-containing
  coordinate equations within block ranges (succ transitions
  sqbound_09 give case splits, not existence bounds);
  disjoint case degrades to fuel term in psi_bound.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN (gadget
  family proved; empty exclusion beyond (64,22) unproved,
  now with that point's table still native chunk (1)).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (family proved;
  finite gap (16,9) now has kernel table (D1) but native
  oracle witness (2)).
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; bound-form candidate crossing at depth>=2 is
  weakness of candidate Phi_pair, not empty reach; actual
  families below gadget at all tested parameters).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Native cleanup reduces axiom audit
  surface for any future EmptyPhi-iter proof using this file
  (tables/oracle witnesses excepted as itemized).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0.
#Axiom audit: standard trio for all kernel theorems including
new prec_succ_queryTree_empty (sqbound_11), eval_zeroCond
(sqbound_10), fiber/succ lemmas (sqbound_09) and the sq0K16
table/witness kernel proofs (sqbound_12); Lean.ofReduceBool
only for remaining chunks (1) sq1K64_table and (2)
sq0K16_oracle (see #print axioms in output). Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated this
loop; sister files untouched.

Closures searched: kernel decide+kernel on sq0K16 table
(succeeds, D1); kernel decide on sq1K64 table (352s stuck,
D2); simp/decide/norm_num/hstep kernel attempts on sq0K16
oracle prec rounds and assembly (D3 failures measured);
representation-based kernel checks for hitting witness
(D4 succeeds); pset route assessed against sq1K64 stuck
point (D2). Not searched: pset implementation for these
tables, Lean table at K=81, general Phi_pair induction,
empty families attaining gadget values at large k beyond
replica ranges cited.
