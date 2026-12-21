# WATSON loop sqbound_11 - squared clocks: within-block solvability status (depths 0/1/3 proved, succ/comp normal form open) + native chunk removal 4 of 8

QUESTION: (1) Within-block simultaneous solvability for comp-
with-succ components in block coordinates (succ interior/
boundary transitions from sqbound_09), Phi_pair by induction
on coordDepth sum over blocks, disjoint case degrading to
fuel term; reproduce cf4 and depth-1 instances. (2) Housekeeping:
remove native chunks (1)-(8) from SquaredBoundShadow.lean via
decide+kernel / structural simp where possible; itemize the
remainder with measured reasons. Units translation of Phi_pair
vs gadget at k=M+2 per depth either way.

DOMAIN CENSUS (per object, never averaged):
- D1 within-block solvability status: proved instances are
  depth-0 (eval_zeroCond, sqbound_10: simultaneous hit at
  first index or vacuous), depth-1 extractions (sqbound_04:
  triangular/square first hits), cf4 pair shape (sqbound_06:
  fourth powers, first hit <= (sqrt(sqrt m)+1)^4), and
  prec-right-query triangular composition (sqbound_07). No new
  general solvability theorem this loop: succ-containing comp
  zero-conditions are not pure path equations (succ
  transitions case-split on unpair(w) compare), and the
  block-descent induction on coordDepth sum still needs the
  simultaneous-solvability recursion over block ranges.
- D2 native inventory before (sqbound_10 state): (1)
  wideTree_sq1_eval, (2) wideTree_sq0_eval, (3) conjBound
  Nat.sqrt inequalities in conjBound_false_sq1/sq0,
  (4) sq1K64_table, (5) sq1K64_oracle, (6) sq0K16_table,
  (7) sq0K16_oracle, (8) empty_hitting_long finite checks.
- D3 native removals (kernel, this loop):
  * (1)(2) wideTree evaluations: new lemma
    prec_succ_queryTree_empty (prec succ (queryTree L) rounds:
    value 0 and m*(L+1) queries for m>=1, fuel-indexed guards;
    proof by round induction with one-step prec equation) +
    queryTree_empty_eval (moved before Refutation section);
    wideTree_sq1/sq0_eval now kernel (guards by decide on
    pair literals, kernel-computable).
  * (3) conjBound inequalities: Nat.sqrt 17 = 4 by
    le_antisymm (Nat.le_sqrt both directions, kernel); the two
    inequalities in conjBound_false_sq1/sq0 now kernel.
  * (5) sq1K64_oracle (64,22): kernel via gadget2b_eval_from
    at a=2, M=6, T=17 (interval_cases guards by decide on
    Nat.pair literals).
- D4 native remainders (attempted, resist): (4) sq1K64_table
  and (6) sq0K16_table: kernel decide stuck on Nat.unpair of
  literals (measured this loop on phiTrip literal goals:
  decide reduction stuck at (Nat.unpair 7).2.ble; tables
  contain left/right codes over 134k/320 generated codes) -
  kept native, renumbered (1),(2) in header. (7) sq0K16_oracle:
  kernel simp/norm_num attempts stuck on Nat.rec unfolding of
  prec at literal rounds (measured: prec evals at j=0 kernel
  OK, j=1/j=2 and rfind assembly hit Nat.rec residuals /
  heartbeat timeouts) - kept native, renumbered (3).
  (8) empty_hitting_long finite checks: kernel decide stuck
  on Nat.unpair literals (same measurement) - kept native
  finite checks inside kernel-structured proof, renumbered (4).
- D5 units comparison (kernel arithmetic, sqbound_09/10):
  gadget value M(M+1)/2+1 <= k*k at k=M+2
  (gadget_sq_le_k_sq); candidate Phi_pair at depth>=2 reaches
  k^2 scale in clock units (candidate_pair_bound_ge_k_sq)
  before per-step query factors. Actual families: cf4L
  k^(11/8), depth-1 searches, witness 123 at k=63, deep towers
  replica k^(7/4) - all below gadget; no proved crossing.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-10. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  055727e1, edited this loop): all D1/D3 base lemmas.
- `papers/loop_collapse_10.md` (read sqbound_10): EBexact/
  stopIdx exact-step framework; same hitting wall from the
  exact-step side, no shortcut for within-block solvability.
- Lean kernel behaviour measured this loop: Nat.unpair does
  not reduce under kernel decide on literals (stuck at
  Nat.unpair 7), Nat.pair does (decide on pair literals OK);
  simp on prec at literal rounds unfolds to Nat.rec residuals
  (heartbeat timeouts observed).
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Item (1) within-block solvability: proved only at depths
  0, 1 and cf4 shape (D1). General succ/comp normal form and
  block-descent Phi_pair by coordDepth-sum induction: NOT
  proved. The exact remaining step is unchanged in kind:
  simultaneous solvability of succ-containing coordinate
  equations within block ranges (succ transitions give the
  case split, not the existence bound), with disjoint case
  degrading to the fuel term in psi_bound.
- Item (2) prec/rfind' composition: stands at sqbound_07
  (prec right query rounds + triangular composition, kernel
  for those shapes; D3 this loop adds prec succ (queryTree L)
  rounds as the wideTree family). General H assembly open.
- Item (3) integration/units: no Phi below gadget proved.
  Candidate Phi_pair crosses gadget scale at depth>=2 in
  clock units (bound-form crossing, D5 kernel lemmas), while
  actual proved families stay far below; no crossing family
  attaining gadget values is proved, and no depth threshold
  with proved separation is exhibited.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (same status;
  gadget family and finite gaps stand).
- DERIVED-ABOVE-B0: not earned either clock.
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Housekeeping (D3) removes four native
  chunks from this file; the remaining four are itemized with
  measured kernel-stuck reasons (D4), so downstream axiom
  audits now depend on native only for the two tables, the
  sq0 oracle witness, and finite unpair arithmetic.
- Native inventory after: (1) sq1K64_table, (2) sq0K16_table,
  (3) sq0K16_oracle, (4) empty_hitting_long finite checks.
  Before: eight chunks (sqbound_01 numbering (1)-(8)).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx in kernel parts; #print axioms shows
Lean.ofReduceBool only for the four remaining items above.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop; sister files untouched.

Closures searched: prec succ queryTree rounds lemma (kernel
induction, wideTree instances kernel); Nat.sqrt 17 by
antisymmetry (kernel); sq1K64 oracle via gadget2b_eval_from
(kernel); kernel decide/simp attempts on sq0 oracle, tables
and unpair literal checks (measured stuck, D4). Not searched:
pset symbolic table proofs, general Phi_pair induction,
Lean table at K=81, empty families attaining gadget values
at large k beyond replica ranges cited.
