# WATSON loop sqbound_10 - squared clocks block stratum: depth-0 zero-independence proved, within-block solvability for succ-containing components open, units comparison kernel

QUESTION: Continue the block-coordinate stratum: (1) within-block
simultaneous solvability for pair predicates by induction on
coordDepth sum over Nat.pair blocks, succ boundary cases from
sqbound_09 fiber/succ lemmas, disjoint-equation fuel case;
(2) block descent assembly Phi_pair in search-index units,
translated to clock units (m<=x<=k, fuel k^2) against gadget
M(M+1)/2+1 at k=M+2; (3) prec/rfind' composition inputs from
sqbound_07. Cross-check sister collapse_10 EBexact/stopIdx.

DOMAIN CENSUS (per object, never averaged):
- D1 depth-0 zero-independence (kernel, this loop): actors
  cd0B codes (zero/succ/query leaves, pair/comp; no left/right/
  prec/rfind'); currency empty output vanishing is
  input-independent: eval => (y=0 <-> zeroCond cf), zeroCond
  recursive (True/False/and/comp-to-outer). Anchor
  `eval_zeroCond`. Corollary for pair: pair of cd0 predicates
  vanishes at the first searched index iff both zeroConds hold,
  else never (successful rfind' pair search then impossible);
  simultaneous hitting steps = 0 in the successful case.
- D2 fiber/succ geometry (sqbound_09, kernel): fiber intervals
  plus discrete tails, max-blocks [t^2,t^2+2t], succ
  transitions with midpoint/diagonal wraps.
- D3 depth-1/cf4 hitting (sqbound_04/06, kernel): triangular/
  square first hits; cf4 fourth-power first hit
  (sqrt(sqrt m)+1)^4, stops 2->16, 17->81.
- D4 representation (sqbound_08, kernel): straight-line empty
  values determined by iterated unpair paths to coordDepth.
- D5 prec/rfind' composition (sqbound_07, kernel): prec right
  query rounds, phiTrip inner search, outer triangular
  composition with phiSum; witness kernel-structured.
- D6 units arithmetic (kernel, this loop): gadget value at
  family points M(M+1)/2+1 <= k*k for k=M+2
  (`gadget_sq_le_k_sq`); sqbound_09 candidate bound
  k*k <= (sqrt k+2)^4 for k>=4.
- D7 sister cross-check (read this loop, files untouched):
  loop_collapse_10 EBexact (stopIdx exact-step sums over
  actual visited inputs, OEvalnQ_succ_persist/stopIdx_mono/
  stopIdx_of_eval kernel), straight_stop_determined replaying
  sqbound_08 representation, EBexact_rfindNest<=1 witness and
  the statement that general Phi^exact remains blocked at
  comp Bnd-cap / prec cg range sums. For squared clocks the
  EBexact rfind' sum runs over actual visited indices
  k<=stopIdx cf x: bounding it is exactly bounding hitting
  steps (this loop's question), so no shortcut is available
  from EBexact alone; its stopIdx determination for straight
  predicates is the same representation as D4.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-09. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  fa6a04c8, edited this loop): fiber/succ lemmas (sqbound_09),
  representation (sqbound_08), cf4 (sqbound_06).
- `papers/loop_collapse_10.md` (read this loop;
  BothCollapseShadow.lean read-only): EBexact/stopIdx exact-step
  framework and its named blockers (comp Bnd-cap deep ranks,
  prec cg intermediate range sums). Prediction: squared-clock
  hitting bounds must bound stopIdx for straight/pair
  predicates, which is D1-D3's content at depths 0,1,3.
- Sources not opened this loop: sister files beyond the
  collapse_10 record; never ABSENT.

VERDICT (per item, then per clock):
- Item (1) within-block solvability: PROVED at depth 0
  (D1: simultaneous hit at first index or never, steps 0),
  depth 1 (sqbound_04: triangular/square gaps), and cf4 shape
  (sqbound_06: fourth powers). NOT proved for general
  succ-containing components: succ(w) zero-conditions are not
  path equations in w (D2 transitions case-split on
  unpair(w) compare, with midpoint/diagonal wraps), so the
  induction on coordDepth sum breaks at the comp-with-succ
  zero-condition normal form. Disjoint case: if coordinate
  equations have no simultaneous solution in any block, no
  successful search exists and Phi_pair degrades to the fuel
  term (steps <= sqrt F by guard, in psi_bound); the
  min-form hit<=min(Phi_pair, fuel-term) is the correct shape
  but Phi_pair itself is unproved beyond depths above.
- Item (2) block descent assembly: NOT proved in general.
  Block descent (sum over blocks of perimeter + within-block
  W) is only formalised instance-wise (depth-1 blocks:
  interval length about sqrt m per block; cf4: fourth-power
  blocks). Units translation (D6): at sq1 reps m<=x<=k,
  gadget value <= k^2 (kernel) while candidate Phi_pair at
  depth>=2 already reaches k^2 steps scale before per-step
  query factors (sqbound_09 lemma), so even the candidate
  form cannot separate; actual families (cf4L k^(11/8),
  depth-1 triangular/square searches, deep towers replica
  k^(7/4)) stay below gadget at tested parameters. No
  depth threshold with proved crossing is exhibited: deep-cf
  hitting genuinely reaching gadget scale is not constructed
  (deep towers approach k^2 from below with shrinking
  constants in replica, unproved in Lean either way).
- Item (3) prec/rfind' composition: stands at sqbound_07
  (prec right query rounds + triangular composition, kernel
  for those shapes); general H(prec cf cg)/H(rfind' cf)
  assembly via Phi_pair inputs is open for the same
  simultaneity reason.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (D1/D6
  clock-independent; gadget family sqbound_02 stands).
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; no proved crossing family; bound-form crossing of
  the candidate Phi_pair at depth>=2 is weakness of the
  candidate, not empty reach).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Sister EBexact (loop_collapse_10)
  confirms the same wall from the exact-step side: bounding
  stopIdx for straight/pair predicates is the remaining
  lemma, now isolated to succ-containing simultaneous
  solvability within blocks.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged (items (1)-(8) header,
(8) kernel-structured sqbound_07); sqbound_10 additions
(cd0B, zeroCond, eval_zeroCond, gadget_sq_le_k_sq) are kernel
standard trio per #print axioms. Design/shadow only: no
filler existence claimed, no P=NP or P!=NP claim, no circuit
lower bound. Docs and ledger not updated this loop; sister
files untouched (BothCollapseShadow.lean working-tree
changes this loop are the sister room's, not staged here).

Closures searched: depth-0 zero-independence all constructors
(kernel induction); gadget<=k^2 units arithmetic (kernel);
sister EBexact/stopIdx cross-check (read, no replay needed
beyond D4 already present); candidate Phi_pair scaling at
clock reps per depth (calculation vs proved instances).
Not searched: succ/comp zero-condition normal form,
simultaneous solvability recursion over blocks, Lean table
at K=81, empty families attaining gadget values at large k
beyond replica ranges cited.
