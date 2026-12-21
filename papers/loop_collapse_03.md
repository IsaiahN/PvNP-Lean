# WATSON loop collapse_03 - Path A: two-rank bounds for clockProd, exponential oracle family, persistence still UNKNOWN

QUESTION: Decide product-clock attainability (kappa = s*(x+1)):
prove a tower-sharp empty-oracle bound Phi_prod(s,x) and an oracle
upper bound, and read off whether gap points persist at arbitrarily
large K (oracle reach above empty maximum at every representation
of K) or spectra coincide above a bound. Effect terms: persistence
for product plus persistence for linear would collapse slots 4/5
(minimum 6); saturation for product alone would separate them
(minimum 7, mechanism named). Either a kernel theorem or UNKNOWN
with the exact missing induction step.

DOMAIN CENSUS (per object, never averaged):
- D1 two-rank bound: actors all codes, all fuels, all oracles;
  currency query count q <= Bnd c F =
  codeSize c * (sqrt F + 1)^(rankR c) * (sqrt(sqrt F) + 2)^(rankP c),
  rankR/rankP the rfind'/prec nesting depths. Anchors
  `query_bound_aux`, `query_bound_prod`, `tmCost_query_bound_prod`,
  `EmptyBoundProd`, `OracleBoundProd`, `prec_iter_le` (kernel,
  standard trio, this loop). Proof pattern replayed from
  SquaredBoundShadow `query_bound` (sister room, read only) with
  unrolled prec/rfind induction hypotheses; prec iterations cost
  sqrt(sqrt F)+2 per level (`prec_iter_le`: top cg guard forces
  (m-1)^4 <= F), rfind steps cost sqrt F + 1 per level.
- D2 exponential oracle family: actors altCode d =
  comp succ (rfindAlt d), rfindAlt nesting rfind'(prec . query)
  d times over rfind' query; currency oracle reach at (size,0).
  Anchors `rfindAlt_eval`, `altCode_tmcost`,
  `altCode_oracleAttains`, `altQ_formula`, `codeSize_altCode`
  (kernel, this loop): under delta-at-0, altCode d attains
  altQ d = (5*3^d-1)/2 queries at clockProd value K = 3d+4
  (values 2,7,22,67,202 at d=0..4), exponential in d.
- D3 empty tower lower bounds: actors towerCode d (prec succ
  chain inside rfind'(comp right (rfind' .))); currency empty
  reach at (size,0). Anchors `tower1_empty` .. `tower4_empty`
  (disclosed native_decide): sizes 9,11,13,15 attain 14,17,20,23;
  `tower16_empty`: size-16 code attains 18 at (16,0). Any empty
  bound Phi(s,0) must allow at least 3t+11 at s=2t+7.
- D4 candidate Phi refutation: actor prec (prec query query)
  query (size 5) at input 278 = pair 16 6; currency empty q=69 at
  product fuel 1395 against candidate s*(m(x)+2) = 40 (m(278)=6).
  Anchor `phi_counterexample_eval` (disclosed native_decide).
  The candidate from loop_collapse_02 probes (no violations at
  sizes <= 6, x <= 40) is false at x=278: the inner prec is
  evaluated at a=16 with its own iteration count m(16)=4.
- D5 gated wide-rfind empty construction (PL replica, python
  re-implementation validated against D2/D3 kernel instances):
  actor rfind'(pair (subFrom T) (prec succ (queryTree n))) with
  subFrom T computing T-t by prec recursion on T (fuel guard
  forces T^4 <= F); at size 412 (T=4, n=170) empty q=1710 at
  (412,0), against 2s=824. Evidence grade only: refutes
  Phi(s,0) <= 2s and shows empty reach at (K,0) is at least
  of order K^(3/2) along this family (steps T ~ K^(1/4) times
  prec iterations times tree leaves ~ K/2). Not kernel-checked.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` and `papers/loop_sqbound_01.md`
  (sister room, read in full, READ ONLY): universal rank bound
  q <= s*(F+1)^rank by fuel+code induction with the unrolled
  prec/rfind forms; linear empty-bound candidate refuted there
  by wide query trees. Prediction: the same unrolled induction
  carries the sharper per-head iteration bounds (rfind steps
  <= sqrt F + 1 since step inputs are pair(a, m+t) >= (m+t)^2;
  prec iterations <= sqrt(sqrt F)+1 by the cg guard). Corroborated:
  D1 kernel proof goes through with bfR/bfP exponents in place of
  the uniform (F+1)+1 base.
- `papers/loop_collapse_02.md` (this room, previous loop): named
  EmptyBoundProd/OracleBoundProd, tower values, gated-reach
  questions. Prediction there: any Phi(K,0) must be at least
  linear with constant >= 3/2 if towers continue. Corroborated by
  D3 (constant 3/2 on the tower family) and exceeded by D5
  (superlinear gated reach, PL only).
- Compiled probes this loop (PL replica, evidence grade): D4/D5
  constructions, exhaustive empty spectra at sizes <= 6,
  x <= 300 at product fuel (Phi=s*(m+2) violations from
  prec(prec qq)q at x=278-type inputs), oracle structured-max at
  (s,0) for s <= 8 (delta0 alternating family R_d attains
  1,7,22,67,... at sizes 2,5,8,11,... matching D2 altQ shifted).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- BOUNDS PROVED (kernel): for every oracle O (in particular
  empty), every code c and fuel F, a successful evaluation with
  q queries satisfies q <= Bnd c F (`query_bound_prod`), with
  tmCost form and product-clock specializations EmptyBoundProd
  and OracleBoundProd. This sharpens the sister universal bound
  at prec levels (sqrt(sqrt F)+2 per prec rank instead of F+2).
- ORACLE FAMILY PROVED (kernel): altCode d attains
  altQ d = (5*3^d-1)/2 under delta-at-0 at clockProd value
  K = 3d+4 (`altCode_oracleAttains`), exponential in d.
- EMPTY LOWER BOUNDS: towers attain 3t+11 at size 2t+7, x=0
  (kernel instances t=1..4 plus size-16 instance, native);
  gated wide rfind attains superlinear empty reach at (K,0)
  (PL only, D5). The candidate Phi(s,x) = s*(m(x)+2) is REFUTED
  at product fuel (kernel instance, D4).
- PERSISTENCE FOR clockProd: UNKNOWN (neither direction proved).
  The kernel bound does not separate: at representations (K,0)
  empty codes have rankR+rankP up to about K/3, so Bnd grows like
  (sqrt K)^(rankR) * (K^(1/4))^(rankP), far above the oracle
  family's 3^(K/3); and empty lower bounds (D3, D5) show the
  empty spectrum at (K,0) is itself rich. Saturation is also
  unproved: the oracle family attains values above the pump
  interval [0,(K-1)/2] at large K (67 at K=13), so saturation
  would need those values empty-attained via towers/gated/pair
  constructions at (K,0) or other representations, unproved.
- EXACT MISSING INDUCTION STEPS (either would sharpen Bnd toward
  separation; neither is proved here):
  (M1) Head-sensitive rfind step bound: successful rfind' cf
  steps are at most sqrt(sqrt F)+1 when cf is prec-headed (step t
  is a successful prec evaluation at pair a (m+t), so
  `prec_iter_le` bounds m+t), not sqrt F + 1. The unrolled rfind
  hypothesis must therefore branch on the head constructor of cf
  (after pair/comp unwrapping), i.e. a bound Bnd2(c,F,head) with
  per-level factors bfP for prec-headed and bfR for
  query/leaf-headed rfind levels. Bnd as proved charges bfR for
  every rfind level.
  (M2) Empty-specific prec value bound: under the empty oracle,
  prec intermediate values i_k satisfy i_k = cg-output at
  pair a (pair (k-1) i_{k-1}); for query-headed cg, i_k in {0,1},
  forcing cg iteration counts pair(k-1, i) and guards
  pair a (pair (k-1) i) <= F. A lemma bounding i_k under empty by
  an explicit Out0(cg,a,k) (with Out0 <= sqrt F at successful
  levels) would give an empty-only Phi with per-prec factor
  min(m(input), sqrt(sqrt F)+1) and per-rfind factor governed by
  (M1) with empty cf outputs (cf output 0 stops the search:
  steps are exactly the initial segment where the empty cf
  output is nonzero, a cf-output-analysis question).
  (M3) Empty spectrum interval-filling at (K,0): pumps cover
  [0,(K-1)/2] (kernel, loop_collapse_01); towers and gated wide
  rfind reach isolated larger values (kernel instances D3, PL
  D5). Filling [0, oracle-max] would prove saturation jointly
  with an oracle bound of Bnd shape restricted by (M1); neither
  half is available.
- MINIMUM-SET CONSEQUENCE: attainability-level collapse of
  slots 4/5 remains UNDECIDED. RichPad-level collapse was proved
  in loop_collapse_01. Product persistence is UNKNOWN here for
  the same structural reason as the squared clocks in
  loop_sqbound_01 (rank-form bounds cannot separate; the
  separating bound must be head/output-sensitive). Minimum
  covering set stays at 7 as listed in clock_grouping_coverage.md,
  with slots 4 and 5 unified on the RichPad side only. Neither
  GAP-PERSISTS (minimum 6) nor DERIVED-ABOVE-B0-for-product
  (separation, minimum 7 with mechanism) is earned.
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. Axioms: standard trio on `query_bound_prod`,
  `tmCost_query_bound_prod`, `EmptyBoundProd`, `OracleBoundProd`,
  `prec_iter_le`, `rfindAlt_eval`, `altCode_oracleAttains`;
  disclosed Lean.ofReduceBool only on `prodK16/24/36_oracle`
  (previous loop), `tower1..4_empty`, `tower16_empty`,
  `phi_counterexample_eval`. PL replica values (D5, exhaustive
  probes) are evidence grade only. Design/shadow only: no filler
  existence claimed, no P=NP or P!=NP claim, no circuit lower
  bound. SlotIIAtom and docs not edited; sister files untouched.

REMAINING: (M1) head-sensitive unrolled bound; (M2) empty prec
value bound Out0; (M3) empty interval-filling at (K,0) including
nested gated towers (depth-d gated constructions were not
searched this loop; depth-1 gated reach is D5); the linear-clock
persistence question itself (loop_combinedclock_01 named
experiments still open).

Closures searched: two-rank bound for all codes/fuels/oracles
(kernel); altCode exponential oracle family at (3d+4, 0) for all
d (kernel); tower empty instances d<=4 and size16 (native);
Phi=s*(m+2) candidate at product fuel (refuted, kernel instance
plus PL exhaustive sizes <= 6, x <= 300); gated wide-rfind empty
construction at K=400/412 (PL); oracle structured maxima at
(s,0), s <= 8 (PL). Not searched: nested gated towers depth >= 2;
kernel empty interval-filling; (M1)/(M2) proof attempts beyond
the statement forms above; linear-clock analogues this loop.
