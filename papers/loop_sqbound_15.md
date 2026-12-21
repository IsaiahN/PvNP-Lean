# WATSON loop sqbound_15 - squared clocks: sqbound_11 kernel proofs restored (wideTree/conjBound/sq1K64-oracle kernel again), sq1K64_table sole native chunk; solvability unchanged

QUESTION: Restore the sqbound_11 kernel proofs lost in the
sqbound_12 restructuring (wideTree evaluations, conjBound
Nat.sqrt inequalities, sq1K64 oracle: all currently
native_decide in the file despite sqbound_11 header claims),
with ordering fixes; then within-block solvability status
(succ/comp normal form) and integration vs gadget.

DOMAIN CENSUS (per object, never averaged):
- D1 restored kernel proofs (this loop): actors wideTree
  evaluations at fuels 2916/2809, conjBound inequalities at
  (37,16), sq1K64 oracle at (64,22); currency kernel proofs:
  prec_succ_queryTree_empty rounds lemma (prec succ
  (queryTree L): value 0, m*(L+1) queries for m>=1, fuel-indexed
  guards; proof by round induction with one-step prec equation
  + queryTree_empty_eval) for wideTree; Nat.sqrt 17 = 4 by
  le_antisymm via Nat.le_sqrt for conjBound; gadget2b_eval_from
  at a=2,M=6,T=17 for sq1K64_oracle (block moved after gadget
  section). All standard trio per #print axioms.
- D2 ordering fixes (this loop): psi-header lemmas (pair_eq,
  sq_*_le_pair, snd/fst_unpair_le_sqrt, eval_succ_guard) moved
  before Refutation section; queryTree_empty_eval moved before
  wideTree evals; sq1K64 oracle block moved after gadget
  families (gadget2b_eval_from available). No theorem statements
  changed.
- D3 remaining native (sole chunk): sq1K64_table over
  codesUpTo 7 (134285 codes) at fuel 64 - kernel decide measured
  stuck sqbound_12 (352s) and qB64 structural decide measured
  stuck sqbound_13 (46s at Nat.unpair literals). Kept native,
  renumbered (1); exact statement:
  (codesUpTo 7).all (costB empty != (64,22)) = true.
- D4 solvability status (unchanged): depths 0/1/cf4 proved
  (sqbound_10/04/06); eVal agreement + succ vacuity/shift
  bases (sqbound_14); general pair simultaneous solvability
  for succ-containing components unproved (succ zero-conditions
  are boundary-case equations via unpair_succ_* transitions,
  not pure path equations; disjoint case degrades to fuel term
  in psi_bound). Sister EBexact/EBT2 work (loop_collapse_10-15,
  read sqbound_14) hits the same guard-aware wall; no shortcut
  replayed this loop.
- D5 units/gadget (kernel, sqbound_02/09/10): gadget reach
  ~k^2/2 at k=M+2 both clocks; candidate Phi_pair reaches
  gadget scale at depth>=2 in clock units (bound-form
  crossing); actual families (cf4L k^(11/8), witness 123 at
  k=63, towers replica k^(7/4)) below gadget.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-14. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  29b22a0e, edited this loop): grep inventory showed stale
  DISCLOSED comments at wideTree evals/conjBound/oracle
  despite sqbound_11 header claims - the sqbound_12
  restructuring had reverted those proofs to native_decide.
  Prediction: re-applying sqbound_11 proofs with ordering
  fixes restores kernel status without statement changes.
  Corroborated (EXIT=0, axioms below).
- `papers/loop_collapse_10.md` (read sqbound_14): EBexact
  stopIdx exact-step framework; same hitting wall.
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Housekeeping: native chunks in this file now exactly one:
  (1) sq1K64_table. Removed/restored kernel this loop: wideTree
  evaluations (prec_succ_queryTree_empty), conjBound Nat.sqrt
  inequalities (antisymmetry), sq1K64_oracle
  (gadget2b_eval_from). Header inventory now matches file
  contents (grep native_decide: only sq1K64_table proof plus
  header/doc mentions).
- Solvability: unchanged from sqbound_14 (depths 0/1/cf4
  proved; general succ/comp simultaneous solvability within
  blocks open; disjoint case to fuel term).
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Audit surface for this file is now a
  single table chunk; a future EmptyPhi proof at k=8 would
  also subsume it.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0.
#Axiom audit: standard trio for all theorems except
sq1K64_table (Lean.ofReduceBool, chunk (1)); sq1K64_gap and
clockSq1_not_attainable' inherit that one native axiom via
the table, all other gap/attainability theorems kernel.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop; sister files untouched.

Closures searched: prec succ queryTree rounds lemma (kernel
induction, wideTree instances kernel); Nat.sqrt 17 by
antisymmetry (kernel); sq1K64 oracle via gadget2b_eval_from
(kernel); file-wide native inventory after restoration
(grep: one proof token). Not searched: pset implementation
for sq1K64 table, qB64 soundness formalisation, general
Phi_pair induction, Lean table at K=81.
