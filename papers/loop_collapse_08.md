# WATSON loop collapse_08 - Path A item 2 continued: two-factor EB bound defined and proved sound (kernel, all constructors); sqCode disposition via Bnd-min; EBmax form crosses altQ (kernel rfindNest instance), corrected sum form named; persistence UNKNOWN

QUESTION: design a guard-aware two-factor invariant
q_empty(c,x,F) <= EB F c x (recursive guard-aware form),
prove it by fuel induction over constructors, dispose of the
sqCode tower obstruction (loop_collapse_07), and compare the
resulting top-level bound at product fuel (K,0) against
altQ d = (5*3^d-1)/2 at K=3d+4.

DOMAIN CENSUS (per object, never averaged):
- D1 EB definition (fuel-recursive, guard-aware): `EBmaxOf`
  (max of f c over z<=B) and `EBmaxOfC` (max of a plain
  Nat->Nat function over z<=B; needed so EBstep structural
  recursion applies the recursive call to a subcode).
  `EBstep prev F c x` at fuel stage F+1: leaves 1; pair =
  sum of components at x; comp = EBstep cg x + min
  (EBmaxOfC (EBstep cf) (vBoundU (F+1) cg x)) (Bnd cf (F+1));
  prec = (snd x+2)*EBstep cf (fst x) + (snd x+1)*EBmaxOfC
  (EBstep cg) F + EBmaxOf prev (prec cf cg) F; rfind' =
  (sqrt(F+1)+2)*EBmaxOfC (EBstep cf) F. `EB 0 = 0`,
  `EB (F+1) = EBstep (EB F) F`. Anchors (all KERNEL):
  `EB_succ`, `EBstep_pair/comp/prec/rfind/leaf` (rfl
  equations), `vBoundU_mono_F` (fuel monotonicity of the
  envelope, by code induction with vBoundU_mono in B),
  `EBstep_mono` (monotone in prev function and in F),
  `EB_mono_step`, `EB_mono_le`.
- D2 soundness per constructor: `eval_empty_le_EB_aux`
  (KERNEL): for all G<=F, successful empty evals at fuel G
  satisfy q <= EB G c x, by induction on F with code
  induction at top fuel; corollary `eval_empty_le_EB` and
  `tmCost_empty_le_EB` (KERNEL).
  * leaves/pair: code IH directly.
  * comp: outer cf bound at yg via code IH into EBmaxOfC
    over z <= vBoundU (F+1) cg x (yg <= vBoundU by
    eval_empty_output_le_vBoundU, loop_07) AND via
    query_bound_prod (Bnd); qf <= min of the two. Closes:
    the Bnd-min is what kills sqCode growth (D3).
  * prec: base copies bounded by (snd+2)*EBstep cf (fst)
    via code IH (the m=1, snd a ~ sqrt F subcase of
    loop_07 is absorbed here because the factor is
    (snd x+2) copies of the cf bound at a, matching EB's
    own prec term, not a plain (snd x+2) target); cg calls
    at pair a (pair j i) <= F (eval_succ_guard_local) into
    EBmaxOfC over z<=F; recursive prec call at pair a j
    <= F (pair monotone in snd) into EBmaxOf prev over
    z<=F via the fuel IH. Closes.
  * rfind': auxiliary statement by induction on fuel
    (inside the proof): steps from pair a m end at
    res<=sqrt(F+1) with qr <= (res+1-m)*EBmaxOfC
    (EB (F+1) cf) F; cf step inputs pair a j<=F by guard,
    cf bounds by fuel IH below top fuel and code IH at
    top fuel, transported by EB_mono_le. Closes.
- D3 sqCode disposition (KERNEL): raw output magnitude is
  the wrong factor (sqCode empty queries are 0,
  sqCode_eval loop_07). In EB, sqCode is small:
  `EB_sqCode_le`: EB F (sqCode k) 0 <= 5*(k+1) for all F.
  Proof: each squaring comp step adds at most
  Bnd (pair succ succ) (F+1) = 3 (codeSize 3, ranks 0;
  bound stated with 5 slack) via Nat.min_le_right on the
  comp min term, plus EB of sqCode k at the same fuel by
  induction on k. So the loop_07 comp obstruction to the
  plain potential does not transfer to EB: transformed
  inputs enter only through the guard range
  z <= vBoundU AND the Bnd cap, and the cap dominates for
  query-free squaring steps.
- D4 EBmax overestimate (KERNEL crossing for the bound
  form): `rfindNest d` (d nested rfind' over query,
  codeSize d+1). `EB_rfindNest_ge`: for d<G,
  (sqrt(G-d)+2)^d <= EB G (rfindNest d) 0, by induction
  on d using EB_rfind_step (EB at rfind' is
  (sqrt+2)*EBmaxOfC over z<=G-1, and EBmaxOfC >= value at
  0). `EB_rfindNest_crossing`: for d>=1,
  altQ d < EB (3d+4) (pair (rfindNest (3d+1)) zero) 0,
  since EB >= (sqrt(3)+2)^(3d+1) >= 3^(3d+1) > altQ d
  (27*3^d <= 3^(3d+1) and 2*altQ+1=5*3^d). The code
  pair (rfindNest (3d+1)) zero has size 3d+4, so at its
  own product fuel (3d+4, 0) the EB bound exceeds altQ d.
  This refutes EB (EBmaxOf form) as a sufficient
  invariant for GAP-PERSISTS. It is NOT a saturation
  witness: actual empty query counts for rfindNest are
  not computed here and the EBmax step (worst z<=F at
  every rfind level independently) is exactly where EB
  overestimates; no empty family attaining >= altQ is
  constructed.
- D5 corrected form named: replace EBmaxOfC at rfind'
  (and the cg max at prec) by sums over actual step
  inputs: rfind' term sum_{j<=sqrt(F+1)} EBstep cf
  (pair (fst x) j) with implicit guard pair (fst x) j<=F,
  prec cg term sum over (j,i) with pair a (pair j i)<=F.
  The sum form is the candidate W measuring
  guard-relevant intermediate magnitudes (step inputs
  actually visited, each <=F), not raw outputs and not
  worst-case-over-all-inputs maxima. Not formalized here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05/06/07. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Git log/status this loop: sister sqbound_06 landed
  (commit aad6a8d1, cf4 pair-simultaneous hitting proved
  kernel there; prec/right triangular composition still
  open on that side per its commit message). Only the
  commit message and a grep for def cf4 (line 2482) were
  inspected; the sqbound_06 record file itself was not
  opened. NOT FOUND here refers to that record, never
  ABSENT.
- Own file: Bnd/bfR/bfP definitions and Bnd_mono (line
  585-607), query_bound_prod signature, sqCode_eval and
  comp_potential_obstruction (loop_07), spine_depth_guard
  (loop_06): EB reuses Bnd_mono, query_bound_prod,
  eval_succ_guard_local, sq_le_pair_right from earlier
  sections of this file.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Two-factor invariant EB: DEFINED and PROVED SOUND
  (kernel, all constructors, D2). EB is monotone in fuel
  (kernel D1).
- sqCode obstruction: DISPOSED for EB (kernel D3,
  EB_sqCode_le); raw output was the wrong factor, the
  Bnd-min over the vBoundU guard range is the fix at comp.
- Top-level comparison: EB (EBmaxOf form) CROSSES altQ
  (kernel D4, EB_rfindNest_crossing at size/fuel 3d+4,
  all d>=1). So phiF_altQ_conditional does NOT become
  unconditional via EB; GAP-PERSISTS is not proved, and
  no saturation family is constructed (D4 is about the
  bound form). Persistence UNKNOWN both directions.
- Remaining single lemma, precisely: the sum-form bound
  (D5) q_empty(c,x,F) <= EBsum F c x, where EBsum is EB
  with rfind'/prec-cg EBmaxOfC terms replaced by sums
  over guard-admissible actual step inputs, together with
  EBsum (3d+4) c 0 < altQ d for all codes c of size 3d+4
  (equivalently EBsum K c 0 <= (K+1)^4 * something
  subexponential in K beating 3^(K/3)); the rfind sum
  estimate sum_{j<=sqrt(F+1)} (j+2) <= (F+1) is the key
  arithmetic replacing the EBmax factor sqrt F per level.
  Minimum stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`vBoundU_mono_F`, `EBstep_mono`, `EB_mono_le`,
  `EB_sqCode_le`, `codeSize_rfindNest`, `EB_rfind_step`,
  `EB_rfindNest_ge`, `EB_rfindNest_crossing`,
  `eval_empty_le_EB_aux`, `eval_empty_le_EB`,
  `tmCost_empty_le_EB`); earlier native chunks unchanged
  (disclosed in file header, incl. phiF_lt_altQ
  maxHeartbeats). Design/shadow only: no filler existence
  claimed, no P=NP or P!=NP claim, no circuit lower
  bound. SlotIIAtom, docs, sister files untouched
  (SquaredBoundShadow sqbound room live in parallel;
  nothing of theirs edited or imported beyond the
  loop_07 vBoundU replay already in this file).

REMAINING: EBsum sum-form invariant + its top-level
comparison vs altQ (single named lemma above); M1
comp-cf-position prec heads in step form; [n+1,n+8] excess
classification; general gated family kernel theorem;
even-K interval union; linear-clock persistence.

Closures searched: EBmaxOf two-factor form (defined,
monotone, sound all constructors, sqCode-small;
crosses altQ at rfindNest, kernel); plain potential
(loop_07, comp-refuted); Bnd hybrid min at comp (used in
EB, sound). Not searched: EBsum sum-form formalization
(named D5, key sum estimate stated); actual empty query
counts for rfindNest (only EB lower bound computed);
[n+1,n+8] at x>0 representations.
