# WATSON loop collapse_07 - Path A item 2 continued: vBoundU replayed (kernel), plain (snd+2) potential induction obstructed at comp (kernel sqCode tower), PhiF-altQ arithmetic conditional only; persistence UNKNOWN

QUESTION: prove the depth-exponent/F-form invariant
q_empty(c,x,F) <= C*size(c)*(snd x+2)*(F+1) for successful empty
evaluations (snd = second unpair component), by induction on
fuel/code, using spine_depth_guard (loop_collapse_06) at prec
nodes, spine rfind steps at rfind nodes, and the sqbound room
vBoundU value bound at comp/pair nodes. If proved with C=8,
then at (K,0), K=3d+4, the bound 16*K*(K+1) is below
altQ d = (5*3^d-1)/2 for d>=8, giving GAP-PERSISTS for the
product clock (minimum 6). Otherwise name the exact failing
constructor case.

DOMAIN CENSUS (per object, never averaged):
- D1 vBoundU (comp ingredient), replayed from
  SquaredBoundShadow.lean sqbound_05 (attribution; sister file
  read-only, not edited): `vBoundU F c B` bounds successful
  empty outputs (prec via max of component bounds at fuel F,
  rfind' via sqrt F, pair via exact pairing, comp by feeding
  the inner bound into the outer). Anchors `vBoundU_mono`,
  `eval_empty_output_le_vBoundU` (KERNEL standard trio this
  loop): y <= vBoundU F c x for every successful empty eval.
  This closes the value-range ingredient only; by itself it
  does not improve any query bound (same status as in
  sqbound_05).
- D2 pair tradeoff guard: `pair_add_sq_four` (KERNEL):
  (a+b)*(a+b) <= 4*Nat.pair a b for all a b. Hence a guard
  pair a b <= F forces a+b <= 2*sqrt F. This is the quadratic
  tradeoff behind the prec cg guard (pair a (pair m i) <= F
  forces a and m jointly small), available for a future
  guard-aware invariant; it does not by itself close the
  prec cf-term in the plain potential (D4).
- D3 invariant status per constructor for the plain potential
  Q(c,x,F) <= C*size(c)*(snd x+2)*(F+1):
  * leaves (zero succ left right query): q is 0 or 1, closes.
  * pair cf cg: both components at the same x, IH sum;
    size(pair) = 1+size cf+size cg absorbs the sum. Closes.
  * rfind' cf: steps are at most sqrt F + 1 in general
    (sqrt(sqrt F)+1 for prec-spine predicates, loop_05/06
    kernel) and each step is a cf evaluation at pair a j
    with j <= sqrt F (guard pair a j <= F), so the IH factor
    (snd+2) = (j+2) <= sqrt F+2 per step; total extra factor
    (sqrt F+1)*(sqrt F+2) <= (F+1)*(snd x+2) up to the
    constant (snd x+2 >= 2). Closes in the plain potential.
  * prec cf cg: q = q_cf(a) + sum over m+1 iterations of
    (q_cf(a) + q_cg(pair a (pair j i))). The cf copies at a
    carry IH factor (snd a + 2) with snd a <= sqrt a <=
    sqrt F, and there are m+1 copies. The plain step needs
    (m+1)*(snd a+2) <= C'*(m+2), which is false as an
    arithmetic inequality (take m=1, a large with snd a ~
    sqrt F). The saving must come from the cg guard at the
    first iteration (pair a (pair m i) <= F, D2 tradeoff,
    plus spine_depth_guard when cg is on the spine), i.e.
    from a guard-aware cf bound at a, not from the plain
    potential. Named failing subcase for the plain
    induction: prec with m=1 and cf attaining its IH bound
    at an a with snd a ~ sqrt F.
  * comp cf cg: the outer cf IH is applied at the inner
    output yg = out0Val(cg,x,F), contributing factor
    (snd yg + 2). Kernel obstruction D4 below: snd yg can
    exceed any constant multiple of size(comp)*(snd x+2).
    The plain step fails at comp in general; the actual
    query count of cf at yg is smaller than its plain IH
    bound because cf's own guards restrict successful
    evaluations at large-snd inputs (prec_iter_le,
    spine_depth_guard, rfind step bounds), which is a
    guard-aware statement about cf, not the plain potential.
- D4 sqCode tower (KERNEL): `sqCode (k+1)` is
  comp (pair succ succ) (sqCode k), size <= 6k+1
  (`codeSize_sqCode_le`); its empty output at 0 is
  `sqVal k` (`sqCode_eval`, all fuels >= sqVal k + 1), with
  sqVal k + 1 >= 2^(2^k) (`sqVal_ge_pow`, via
  sqVal(k+1)+1 = (sqVal k + 2)^2) and
  snd(sqVal (k+1)) = sqVal k + 1 (`sqVal_snd_succ`).
  `comp_potential_obstruction` (KERNEL): for every C there
  is k with C * size(comp (prec query query) (sqCode k)) * 2
  < snd(sqVal (k+1)) + 2, via `exists_pow_tower_gt_linear`
  (2^(2^k) beats any linear bound, kernel). Reading: the
  comp IH bound for cf0 = prec query query at the
  transformed input z = sqVal (k+1) is proportional to
  snd z + 2, exceeding C times the comp target bound at
  input 0 (proportional to size(comp)*(snd 0 + 2) = 2*size)
  by an arbitrarily large factor. This is the pair
  simultaneous/squaring wall (pair succ succ iterated),
  the same mechanism the sqbound room recorded for their
  squared clock; here it is a kernel theorem for the
  product clock potential. It refutes the plain induction
  step at comp, NOT the F-form bound itself: no successful
  evaluation violating the F-form bound was found (the
  depth-3 prec(rfind) family of loop_collapse_06 attains
  ~s*F^(7/8), inside F-form), and cf0 at z does not attain
  its plain IH bound because its own prec guard fails for
  large snd z at fuel ~z.
- D5 conditional arithmetic (KERNEL): `altQ_eq`
  (2*altQ d + 1 = 5*3^d), `phiF_lt_altQ` (for d >= 8,
  16*(3d+4)*(3d+5) < altQ d; base d=8: 32*28*29+2 = 25986
  <= 32805 = 5*3^8, step by the polynomial factor bound
  32*(3d+7)*(3d+8)+2 <= 3*(32*(3d+4)*(3d+5)+2)), and
  `phiF_altQ_conditional`: IF the F-form bound held with
  C=8 for all successful empty evaluations, THEN every
  empty-attained q at (size c, 0) with size c = 3d+4,
  d >= 8, satisfies q < altQ d. The hypothesis is stated,
  not proved. `phiF_lt_altQ` uses disclosed
  set_option maxHeartbeats 400000 (omega finisher timed
  out at the default limit in trials; replaced by a
  term-mode finish, heartbeat allowance retained for the
  le_induction arithmetic).
- D6 M3-tail unchanged: [n+1,n+8] at (K,0) still open
  (excess obstruction, loop_05/06); gated instance above
  3n-1 stands. No new M3 work this loop (invariant first).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05/06. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` lines 1055-1095 (pair_eq,
  sq_snd_le_pair, unpair sqrt bounds, eval_succ_guard) and
  lines 2262-2464 (vBoundU definition, vBoundU_mono,
  eval_empty_output_le_vBoundU proof): replayed/adapted
  with attribution into this file (vBoundU_mono,
  eval_empty_output_le_vBoundU kernel). Their loop_sqbound_05
  record itself was not opened this loop beyond the commit
  status line; NOT FOUND here refers to that record, never
  ABSENT.
- `lean/SlotIIAtom.lean` lines 483-550 (OCode, OEvalnQ
  equations): confirms sibling subcalls share fuel k+1 and
  only prec/rfind recursion decreases fuel, the structural
  reason comp/preccf terms multiply.
- Own file history loop_collapse_03..06 (Bnd bound, spine
  steps, spine_depth_guard, sqrtF-form refutation): the
  depth-3 prec(rfind) ~s*F^(7/8) computation stands as PL
  evidence inside F-form; no new computation this loop.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- vBoundU ingredient: PROVED here by replay (kernel D1).
- Depth-exponent/F-form invariant in plain
  C*size(c)*(snd x+2)*(F+1) form: NOT PROVED. Induction
  closes at leaves, pair, rfind' (D3); fails at prec cf-term
  (named subcase D3, needs guard-aware cf bound at a) and
  at comp (kernel obstruction D4: sqCode tower). The
  product clock hits the same pair-simultaneous/squaring
  wall as the squared clock at comp.
- F-form bound itself: neither proved nor refuted. No
  counterexample found (depth-3 family inside it); the
  obstruction is to the plain potential induction, since
  actual cf counts at transformed inputs are guard-limited
  below their plain IH bounds.
- Conditional consequence (kernel D5): IF an F-form bound
  with C=8 held, GAP-PERSISTS at (K,0) for d>=8 would
  follow (phiF_altQ_conditional). This is a conditional
  theorem, not a persistence verdict.
- OVERALL: persistence UNKNOWN both directions. The single
  remaining lemma is now precisely: a guard-aware bound
  for successful empty evaluations of the form
  q <= C*size(c)*(F+1)*u_c(x), where u_c(x) is bounded by
  (snd x + 2) at the top level but is replaced at
  transformed inputs (comp inner outputs, prec cf inputs)
  by cf's own guard bound (spine_depth_guard /
  prec_iter_le / rfind step bounds applied to cf at that
  input, with vBoundU bounding the input range), such that
  the comp and prec-cf steps close and u_c(0) is constant.
  Minimum stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`pair_add_sq_four`, `vBoundU_mono`,
  `eval_empty_output_le_vBoundU`, `codeSize_sqCode_le`,
  `sqVal_ge_pow`, `sqCode_eval`,
  `exists_pow_tower_gt_linear`, `comp_potential_obstruction`,
  `altQ_eq`, `phiF_lt_altQ`, `phiF_altQ_conditional`);
  disclosed set_option maxHeartbeats 400000 on
  `phiF_lt_altQ` only; earlier native chunks unchanged
  (disclosed in file header). Design/shadow only: no filler
  existence claimed, no P=NP or P!=NP claim, no circuit
  lower bound. SlotIIAtom, docs, sister files untouched
  (SquaredBoundShadow sqbound room live in parallel; its
  landed vBoundU section read and replayed with
  attribution, file not edited).

REMAINING: guard-aware invariant (single named lemma
above) with comp/prec-cf steps closed via cf guard bounds
at transformed inputs; then phiF_altQ_conditional upgrades
to GAP-PERSISTS with d0=8, C=8, minimum 6. Also: M1
comp-cf-position prec heads; [n+1,n+8] excess
classification; general gated family kernel theorem;
even-K interval union; linear-clock persistence.

Closures searched: plain (snd+2) potential per constructor
(closes leaves/pair/rfind'; prec cf-term and comp named
failures, comp kernel-refuted as induction step via
sqCode tower); F-form bound refutation attempt (none
found; depth-3 family inside F-form); conditional
PhiF-altQ arithmetic with explicit d0=8, C=8 (kernel).
Not searched: the guard-aware two-factor invariant
(stated exactly above, proof not attempted beyond the
ingredient lemmas D1/D2 and loop_06 spine guard);
[n+1,n+8] at x>0 representations.
