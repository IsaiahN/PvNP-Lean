# WATSON loop collapse_11 - Path A item 2 continued: EBexact2 comp-at-actual-output + prec exact intermediate sequences proved sound (kernel); straight cf at tower inputs <= size; rfindNest stopIdx=0 at all inputs; witness comp(sqCode->rfindNest) < altQ (kernel); general Phi^exact2 still open at prec depth factor; persistence UNKNOWN

QUESTION: remove the two remaining range mechanisms from
EBexact: comp min(vBoundU-range, Bnd) replaced by
evaluation at the actual inner output out0Val cg x, and
prec cg double range-sum replaced by sums over the actual
intermediate sequence i_j (out0Val of the recursive prec).
Then compare Phi^exact2 at product fuel against altQ.

DOMAIN CENSUS (per object, never averaged):
- D1 straight-line query counts (KERNEL): `qCount cf`
  counts query leaves. `straight_query_count`: straightB
  cf = true and a successful empty eval has q = qCount cf
  exactly (each query leaf executes once; no loops).
  `EBexact2Step_straight_le`: straight cf implies
  EBexact2Step prev F cf z <= codeSize cf for every prev,
  F, z (induction: comp term at arbitrary out0Val input
  bounded by IH at that input). Consequence: comp into
  straight cf at tower outputs (sqCode values) costs at
  most size cf, magnitude-independent. This uses the
  loop_10 coordinate replay stratum (straightB/pathVal):
  straight values are path-determined, and query count
  is static.
- D2 rfindNest stop analysis (KERNEL):
  `rfindNest_eval_eq`: successful eval of rfindNest (k+1)
  at pair a m has value y=m and (k=0 or m=0), by
  lexicographic induction on (fuel, nest index): pred
  value m (IH at same fuel, smaller nest) forces stop
  only at m=0, else recursion contradicts the fuel IH.
  `stopIdx_rfindNest_zero`: stopIdx (rfindNest k) z F = 0
  for all k, z, F (success gives y=snd z; failure gives
  the 0 default). `EBexactStep_rfindNest_le`:
  EBexactStep prev F (rfindNest k) z <= 1 for all inputs
  (stopIdx=0, single term, induction on k).
  `EBexact2Step_rfindNest_le`: same for EBexact2Step.
  So rfind-nesting is controlled at every input, not
  only at pair a 0 (loop_10).
- D3 EBexact2 definition: `EBexact2Step prev F`:
  leaves 1; pair sum; comp = EBexact2Step cg x +
  EBexact2Step cf (out0Val cg x (F+1)) (actual output,
  no range, no Bnd min); prec = (snd x+1)*EBexact2Step
  cf (fst x) + sum_{j<=snd x -1} EBexact2Step cg
  (pair (fst x) (pair j (out0Val (prec cf cg)
  (pair (fst x) j) F))) (actual intermediate sequence
  i_j = out0Val of recursive prec at fuel F) + prev
  (prec cf cg) (pair (fst x) (snd x-1)); rfind' =
  loop_10 EBexactStep terms over k<=stopIdx. `EBexact2`
  fuel-recursive. `EBexact2Step_mono_prev` (KERNEL):
  monotone in prev at fixed fuel (out0Val/stopIdx terms
  use the same fuel on both sides). Fuel monotonicity of
  EBexact2 itself FAILS in general (named mechanism:
  out0Val cg x (F+1) jumps from failure default x to
  actual output yg as F grows; EBexact2Step cf is not
  input-monotone) and is not needed (below).
- D4 soundness per constructor (`eval_empty_le_EBexact2`,
  `tmCost_empty_le_EBexact2`, aux kernel): comp via code
  IH at yg=out0Val cg x (F+1) (out0Val_spec identifies
  yg, no range/Bnd); prec via cf copies (snd+1 factor,
  same-fuel code IH), last-round cg term identified with
  sequence term j=snd-1 (out0Val_spec on the recursive
  eval at fuel F gives i_{snd-1}=i), recursive term by
  fuel IH exactly; rfind' via loop_10 EBexact auxiliary
  (EBexact2Step rfind' terms are EBexactStep terms;
  cf bounds by EBexact soundness + EBexact_mono_le, no
  EBexact2 fuel monotonicity used). Closes all
  constructors.
- D5 sqCode under EBexact2 (KERNEL): `EBexact2_sqCode_le`:
  EBexact2 F (sqCode k) 0 <= 2k+1 for all F (each squaring
  comp step adds EBexact2Step (pair succ succ) _ = 2 at
  the actual output, magnitude-independent by D1/D3 pair
  clause). `codeSize_sqCode_eq`: size = 4k+1.
- D6 witness comparison (KERNEL):
  `EBexact2_comp_witness_lt_altQ`: for k>=1,
  EBexact2 (4k+4) (comp (rfindNest 1) (sqCode k)) 0
  < altQ k. Proof: size = 4k+4 (codeSize computations);
  EBexact2Step comp = EBexact2Step (sqCode k) 0 (<=2k+1
  by D5 at fuel 4k+4) + EBexact2Step (rfindNest 1)
  (out0Val (sqCode k) 0 _) (<=1 by D2 at every input);
  altQ_gt_linear: 2k+2 < altQ k for k>=1 (le_induction).
  The tower value sqVal k enters only through out0Val
  into rfindNest 1, where stopIdx=0. Explicit threshold
  k>=1 for this family.
- D7 general Phi^exact2_prod: not proved below altQ for
  all codes of size K at (K,0). Remaining depth factors
  in closed form: prec cf-copy factor (snd x+1) with
  snd x <= sqrt F on successful trajectories gives a
  sqrt F factor per prec level in any uniform closed
  form; comp with prec/rfind-headed cf at tower yg
  (EBexact2Step prec at yg has the (snd yg+1) cf factor,
  snd yg <= sqrt F on success); prec sequence sums have
  snd x terms each potentially carrying cf/cg depth
  factors. EBexact2 values on specific deep families
  (rfindNest, sqCode comp) are small (D2/D5/D6), so
  closed-form crossing would again be bound-form, not
  construction; no empty family attaining altQ-scale
  found (rfindNest actual 1, loop_09; sqCode actual
  queries 0, loop_07). Distinguishing these needs
  trajectory-level computation per family, not a
  uniform potential.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-10. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_sqbound_09.md` lines 1-60 (fiber/block
  stratum: fst/snd fiber intervals, succ transitions,
  candidate units k^2<=(sqrt k+2)^4; simultaneous
  solvability open there). No sqbound_10 record exists
  yet (git log: latest sister commit fa6a04c8 sqbound_09
  plus a README commit). Sister file not edited.
- Own file: EBexact/stopIdx/coordinate replay
  (loop_10), EBsum (loop_09), sqCode/rfindNest
  (loop_07-09), out0Val/evalB spec (loop_06).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Comp exact (actual out0Val input): DONE, sound
  (kernel D4); straight cf at tower inputs bounded by
  size/qCount (kernel D1).
- Prec exact sequence: DONE, sound (kernel D4): cg
  terms over actual i_j = out0Val prec (pair a j) F,
  identified at the last round by out0Val_spec.
- rfindNest stratum: stopIdx=0 at all inputs (kernel
  D2); EBexactStep/EBexact2Step <=1 at all inputs.
- Witness comparison: EBexact2 < altQ on
  comp(rfindNest 1, sqCode k) at own size fuel, all
  k>=1 (kernel D6, threshold k=1).
- General Phi^exact2_prod(K) < altQ for all size-K
  codes: NOT proved. Remaining blockers named (D7):
  prec (snd+1) cf-copy factor per prec level in closed
  form, comp into prec/rfind-headed cf at tower yg.
  No saturation construction found; actual attainments
  on all tested families (rfindNest 1, sqCode 0) are
  far below altQ. Persistence UNKNOWN both directions.
  Minimum stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`straight_query_count`, `rfindNest_eval_eq`,
  `stopIdx_rfindNest_zero`, `EBexactStep_rfindNest_le`,
  `EBexact2Step_mono_prev`, `EBexact2Step_straight_le`,
  `EBexact2Step_rfindNest_le`, `codeSize_sqCode_eq`,
  `EBexact2_sqCode_le`, `altQ_gt_linear`,
  `EBexact2_comp_witness_lt_altQ`,
  `eval_empty_le_EBexact2_aux`, `eval_empty_le_EBexact2`,
  `tmCost_empty_le_EBexact2`); earlier native chunks
  unchanged (disclosed in file header). Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP
  claim, no circuit lower bound. SlotIIAtom, docs,
  sister files untouched.

REMAINING: uniform closed form for EBexact2 at (K,0)
over all size-K codes (prec depth factor problem D7) or
trajectory computation showing a deep family attains
altQ-scale empty queries (saturation); M1 comp-cf
prec heads in step form; [n+1,n+8] excess
classification; general gated family kernel theorem;
even-K interval union; linear-clock persistence.

Closures searched: EBexact2 comp-at-actual + prec
exact-sequence (defined, prev-monotone, sound all
constructors kernel); straight query counts and size
bounds at tower inputs (kernel); rfindNest stopIdx=0
all inputs (kernel); sqCode/witness EBexact2 small
(kernel, <altQ k>=1). Not searched: uniform
Phi^exact2 closed form over all codes (prec depth
factor D7 named); actual attainments of deep
prec/comp families at altQ scale.
