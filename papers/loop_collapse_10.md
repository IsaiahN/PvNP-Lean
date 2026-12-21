# WATSON loop collapse_10 - Path A item 2 continued (magnification change): EBexact exact-step bound proved sound (kernel); coordinate representation replayed from sqbound_08; rfindNest witness now computes <=1 (kernel) vs EBsum crossing; general Phi^exact still blocked at comp Bnd-cap and prec cg range sums; persistence UNKNOWN

QUESTION: move from range sums to exact visited-step
sums indexed by the actual stop index at the
coordinate/hitting stratum: define EBexact with
rfind' summing over k <= stopIdx cf x (actual stop
distance), prove soundness, replay the sister
coordinate representation (sqbound_08), verify the
rfindNest witness computes small, and compare
Phi^exact at (3d+4, 0) against altQ d.

DOMAIN CENSUS (per object, never averaged):
- D1 stopIdx and persistence (KERNEL): `stopIdx cf x F`
  = (successful result y) - snd x if
  OEvalnQ empty F (rfind' cf) x = some (y,_), else 0
  (read off OEvalnQ directly, not out0Val: raw out0Val
  distances are not fuel-monotone since failure defaults
  to x). `OEvalnQ_succ_persist`: success at fuel F
  persists to F+1 with same value/queries (fuel induction,
  code induction inside; prec recursive call via fuel IH,
  unfolded once then subcall equations rewritten).
  `stopIdx_succ_le`, `stopIdx_mono_le`,
  `stopIdx_of_eval` (all KERNEL).
- D2 coordinate representation, replayed from
  SquaredBoundShadow.lean sqbound_08 lines 3022-3209
  (attribution, sister file read-only): `pathVal`
  (iterated unpair fst/snd paths), `coordDepth`,
  `straightB` (no prec/rfind'), `eval_value_determined`
  (straight-line empty values determined by path values
  up to coordDepth; comp via inner value equality, pair
  componentwise), `coordDepth_pair_le` (all KERNEL).
  Corollary `straight_stop_determined` (KERNEL): for
  straight-line cf, zero-stopping at pair a j1 transfers
  to pair a j2 whenever all path values up to
  coordDepth agree: stopping is a coordinate/path
  condition at this stratum. prec/rfind' predicates are
  excluded (their values depend on search/iteration
  history: round indices / search patterns, sister
  sqbound_07 triangular shapes are the proved cases).
- D3 EBexact definition: `EBexactStep prev F` = EBsumStep
  (loop_09) except rfind': sum_{k<=stopIdx cf x (F+1)}
  EBexactStep cf (pair (fst x) (snd x+k)) (actual visited
  inputs from snd x to the actual stop). prec/comp/pair/
  leaves as EBsum (prec double range sum over
  intermediates i<=sqrt F and exact recursive term;
  comp min of vBoundU range sum and Bnd). `EBexact`
  fuel-recursive. Monotonicity (KERNEL): EBexactStep_mono
  (rfind' case via stopIdx_mono_le + EBSumOfC_mono_f/B),
  EBexact_mono_step, EBexact_mono_le.
- D4 soundness per constructor (`eval_empty_le_EBexact`,
  `tmCost_empty_le_EBexact`, `eval_empty_le_EBexact_aux`,
  all KERNEL): leaves/pair/comp as EBsum (comp min via
  le_EBSumOfC over vBoundU range + Bnd); prec as EBsum
  (double sum, i<=sqrt F guard, exact recursive term);
  rfind' auxiliary sums over k<=res-m for the actual
  result res of the given evaluation (no sqrt range):
  fuel induction, first step term at k=0, recursion
  split by EBSumOfC_succ_split (res-m =
  (res-(m+1))+1 from m+1<=res), main step identifies
  stopIdx with res-m via stopIdx_of_eval. Closes.
- D5 rfindNest computation (KERNEL): `rfindNest_eval_pair0`:
  for pair a 0 <= F, OEvalnQ empty (F+1) (rfindNest k)
  (pair a 0) = some (0,1) (induction on k: predicate
  value 0 at first step at every level).
  `EBexact_rfindNest_le`: EBexact (F+1) (rfindNest k)
  (pair a 0) <= 1 (induction on k: stopIdx=0 via
  stopIdx_of_eval on the successful eval, single term,
  IH). Contrast EBsum = (sqrt G+1)^k (loop_09 crossing):
  magnification change reproduces the actual stratum
  (stop at step 0) on this witness.
- D6 witness comparison (KERNEL):
  `EBexact_pair_rfindNest_lt_altQ`: for all d>=1,
  EBexact (3d+4) (pair (rfindNest (3d+1)) zero) 0 <= 2
  < altQ d (altQ_eq + 3^d>=3 gives altQ>=7). Explicit
  d0=1 for this witness. This is a statement about the
  witness code, not all size-(3d+4) codes.
- D7 where exponentials can still enter Phi^exact
  generally (named constructors): (i) comp: the min cap
  is Bnd cf (F+1), and Bnd at fuel K for rank-deep cf is
  (sqrt K)^{rankR}*(sqrt sqrt K)^{rankP} scale, above
  altQ for rank comparable to K/3; EBexactSoundness only
  gives q <= EBexact, and EBexact comp term can be as
  large as the Bnd cap on deep codes through other
  constructors feeding it. (ii) prec: cg double sum
  ranges over all i<=sqrt F per round (actual
  intermediates i_j are out0Val-determined specific
  values; an exact prec form would sum over the actual
  i_j sequence, PrecStep-style), so nested prec levels
  multiply range factors sqrt F. (iii) comp cg->cf
  input yg range via vBoundU (tower values) inside the
  sum before the Bnd min. No general
  Phi^exact_prod(K) < altQ theorem is proved; no
  empty family attaining altQ-scale is constructed
  (rfindNest actual = 1, loop_09).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-09. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` lines 3022-3209 read
  directly (pathVal/coordDepth/straightB/
  eval_value_determined/coordDepth_pair_le, sqbound_08
  coordinate representation) and replayed with
  attribution; sqbound_08 commit message (085c836f) via
  git log. The loop_sqbound_08.md record file itself
  was not opened (directory listing only). Sister file
  not edited.
- Own file history: EB (loop_08), EBsum (loop_09),
  spine_depth_guard (loop_06), evalB_eq_OEvalnQ/out0Val
  (loop_06), sqCode and rfindNest families.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EBexact: DEFINED (stopIdx exact-step sums at rfind'),
  monotone, SOUND all constructors (kernel D3/D4).
- Coordinate stratum: replayed (kernel D2);
  straight-line stopping is path-determined
  (straight_stop_determined). prec/rfind' predicates
  remain history-dependent (named boundary).
- rfindNest witness: EBexact <= 1 at pair a 0 inputs,
  <=2 for the pair witness at (3d+4,0), < altQ d for
  all d>=1 (kernel D5/D6, d0=1 for the witness).
  Magnification change works where EBmax/EBsum crossed.
- General Phi^exact_prod: NOT proved below altQ.
  Named remaining blockers (D7): comp Bnd-cap at deep
  ranks, prec cg intermediate range sums, comp
  vBoundU-range sums. Next exact forms needed:
  prec exact-intermediate sums (sum over actual i_j
  sequence from out0Val recursion) and comp evaluation
  at the actual inner output yg (not range/min), i.e.
  EBexact(comp) <= EBexactStep cg x + EBexact cf (out0Val
  cg x F) with out0Val range controlled by D2 path
  bounds for straight-line cg and triangular/round
  bounds otherwise. Persistence UNKNOWN both
  directions; no construction crossing found
  (rfindNest actual 1). Minimum stays 7
  (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`OEvalnQ_succ_persist`, `stopIdx_mono_le`,
  `stopIdx_of_eval`, `eval_value_determined` (replayed),
  `straight_stop_determined`, `EBexact_mono_le`,
  `rfindNest_eval_pair0`, `EBexact_rfindNest_le`,
  `EBexact_pair_rfindNest_lt_altQ`,
  `eval_empty_le_EBexact_aux`, `eval_empty_le_EBexact`,
  `tmCost_empty_le_EBexact`); earlier native chunks
  unchanged (disclosed in file header). Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP
  claim, no circuit lower bound. SlotIIAtom, docs,
  sister files untouched.

REMAINING: exact prec intermediate sums; comp at actual
inner output with coordinate path bounds on yg;
EBexact general comparison vs altQ (or saturation
construction at comp/prec blockers, tested by actual
attainments); M1 comp-cf-position prec heads in step
form; [n+1,n+8] excess classification; general gated
family kernel theorem; even-K interval union;
linear-clock persistence.

Closures searched: stopIdx exact-step rfind' (defined,
monotone via persistence, sound; rfindNest small
kernel); coordinate replay + straight stopping
determination (kernel); EBexact soundness all
constructors (kernel); witness Phi^exact < altQ d>=1
(kernel). Not searched: prec exact-intermediate sums;
comp at actual yg with path bounds; general
Phi^exact_prod(K) comparison; actual attainments at
comp/prec blockers beyond rfindNest.
