# WATSON loop collapse_13 - Path A item 2 continued (zoom stratum): EBtraj/EBT guard-only trajectory bound proved sound (kernel, all constructors + tmCost form); uniform closed form PsiU crosses altQ in bound-form (kernel); precChain snd=0 prev-chain weakness quantified vs actual 1 (kernel); persistence UNKNOWN

QUESTION: bound only successful empty evaluations
(tmCost charges 0 on failure) with a guard-only closed
form EBtraj(c,x,F) (no out0Val/oracle calls in the
definition except guard quantities), prove
(tmCost empty F c x).2 <= EBtraj, and compare
Phi^traj(K) against altQ d at K=3d+4.

DOMAIN CENSUS (per object, never averaged):
- D1 PsiU uniform closed form (KERNEL): `ΨU c F` by
  recursion on c: leaves qCount-style (query 1 else 0);
  pair/comp sum components; prec multiplies by
  (F+sqrt F+1)*(sqrt F+2); rfind' multiplies by
  (sqrt F+1). `ΨU_mono`, `ΨU_mono_le` (kernel).
  `ΨU_le_closed`: ΨU c F <= codeSize c *
  (F+2)^(rankR+rankP) * (F+1)^rankP * (sqrt F+2)^rankP
  (kernel: prec case via (F+sqrt F+1)(sqrt F+2) <=
  (F+2)(F+1)(sqrt F+2) and pow_succ bookkeeping; pair/
  comp via max-rank monotonicity; rfind' via
  sqrt F+1 <= F+2). `ranks_le_size`: ranks <= codeSize.
  `ΨU_K_bound`: codeSize c <= F implies
  ΨU c F <= F*(F+2)^(2F)*(F+1)^F*(sqrt F+2)^F.
  `altQ_lt_ΨUbound` (KERNEL): for all d>=1,
  altQ d < (3d+4)*((3d+4)+2)^(2(3d+4))*((3d+4)+1)^(3d+4)
  *(sqrt(3d+4)+2)^(3d+4): the uniform closed form
  exceeds altQ at the same clock (bound-form crossing;
  factors per prec level: (F+sqrt F+1) fuel-chain times
  (sqrt F+2) copy factor, rank exponents up to size).
- D2 EBT definition (guard-only): `EBTStep prev F`:
  leaves 0/1 by query; pair sum; comp = EBTStep cg x +
  ΨU cf (F+1) (uniform cap replaces actual-yg term; no
  out0Val, no vBoundU range); prec = (snd x+1)*
  EBTStep cf (fst x) + (snd x)*ΨU cg (F+1) + prev prec
  exact input (no i_j sequence, no out0Val); rfind' =
  (sqrt(F+1)+1)*ΨU cf (F+1) (no stopIdx). `EBT`
  fuel-recursive via EBTStep. No oracle/out0Val/stopIdx
  calls anywhere in the definition: only ΨU (itself a
  closed recursion on c,F), sqrt, snd/fst, size/ranks
  through ΨU. `EBTStep_mono` (joint prev+fuel, kernel):
  comp via ΨU_mono_le, prec via ΨU_mono_le on the cg
  cap, rfind' via sqrt/ΨU monotonicity. Hence
  `EBT_mono_step`, `EBT_mono_le` hold for ALL inputs
  (`EBT_mono_le` kernel) - the EBexact2 fuel-monotonicity
  obstruction (out0Val jump) is absent by construction.
- D3 EBT_le_ΨU (KERNEL): for x<=F, EBT F c x <= ΨU c F,
  no success hypothesis. Induction on F+code: comp by
  IH on cg + ΨU cf cap = ΨU comp; prec by hw: cf term
  via code IH at fst<=F, cg cap term as-is, prev term
  via fuel IH at pair fst (snd-1) < x <= F (snd>=1:
  lt_of_le_of_ne via pair snd-injectivity; snd=0: prev
  input = x, handled by inline fuel induction `key`:
  EBT t (prec cf cg) (pair a 0) <= t*ΨU cf (F+1) using
  mono_le + code IH per stage, total <= ΨU prec
  (F+1) by the coefficient bound); rfind' by rfl
  against ΨU rfind' clause; pair/leaves direct.
  Coefficient arithmetic: (sqrt(F+1)+1) cf copies +
  sqrt(F+1) cg cap + (F+sqrt(F+1)+1)(sqrt(F+1)+2)
  prev-chain <= (F+sqrt(F+1)+2)(sqrt(F+1)+2) target
  (nlinarith step, difference 2*ΨU cg >= 0).
- D4 soundness (KERNEL): `rfind_step_inputs_lt`:
  successful rfind' evals visit only inputs pair a j < F
  (fuel induction on the eval derivation).
  `eval_empty_le_EBT_aux` / `eval_empty_le_EBT`: fuel
  induction + code induction; comp cf term via
  EBT_le_ΨU at actual yg (guard yg<=F from cf success,
  no range needed); prec cg last-round term via
  EBT_le_ΨU at guard input (pair a (pair m i)<=F);
  rfind' via shifted EBT sum auxiliary (stage
  conversion by general EBT_mono_le), bounded by
  (res-m+1)*ΨU cf <= (sqrt(F+1)+1)*ΨU cf via
  rfind_out_le_sqrt and EBT_le_ΨU at step inputs
  (rfind_step_inputs_lt). `tmCost_empty_le_EBT`
  (KERNEL): (tmCost empty F c x).2 <= EBT F c x for
  all c x F (failure case tmCost.2 = 0 by tmCost
  definition; success case by eval form).
- D5 precChain snd=0 weakness (KERNEL pair):
  `precChain_eval_pair0` + `tmCost_precChain_pair0`:
  actual empty queries at input 0 are exactly 1 for
  every depth d and fuel F>=1 (m=0: prec eval is the
  cf eval alone, induction on d). `EBT_precChain_ge`:
  F <= EBT F (precChain d) (pair 0 0) for d>=1 (the
  prev term EBT (F-1) prec (pair 0 0) is charged at
  snd=0 although no recursion occurs there; induction
  on fuel+depth). So at product fuel K=size=2d+1,
  EBT bound value >= 2d+1 while actual queries = 1:
  the uniform ΨU/EBT still overcharges by the fuel
  chain per prec level at snd=0 inputs. Named fix
  (not applied): gate the prev term by snd>=1
  (term := if snd x = 0 then 0 else prev ...), which
  would make EBT precChain at pair 0 0 equal 1.
- D6 Phi^traj verdict: Φtraj(K) := ΨU c K over
  codeSize c <= K. Closed form (D1) crosses altQ in
  bound-form at every d>=1 (kernel altQ_lt_ΨUbound).
  Actual EBT values on tested families stay far below
  (rfindNest <=1 via EBexact2Step loop_11 and EBT<=EBexact2?
  not compared here; precChain actual 1 vs EBT>=F
  D5). No saturation family: precChain actual queries
  at (K,0) are 1 (D5), sqCode 0, rfindNest 1 (loop_09).
  The depth threshold question resolves negatively for
  prec chains at snd=0 inputs (actual 1), positively
  only as bound-form growth (D5 EBT>=F).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-12. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_sqbound_10.md` lines 1-55 (depth-0
  zero-independence eval_zeroCond, fiber/succ geometry
  sqbound_09, gadget units k^2<=(sqrt k+2)^4; their D7
  cross-check of collapse_10 EBexact/stopIdx). Sister
  file not edited; eval_zeroCond not replayed (EBT
  rfind' uses the sqrt cap + ΨU, D2).
- Own file: EBexact2 (loop_11), EBexact/stopIdx
  (loop_10), EBsum (loop_09), prec_rec_le_sqrt /
  rfind_out_le_sqrt (loop_04/05), spine_depth_guard
  (loop_06), coordinate replay (loop_10).
- Infrastructure note: SlotIIAtom.olean loss from
  concurrent sister lake builds recurred; rebuilt via
  `lake build SlotIIAtom` (artifacts only).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EBtraj (=EBT): DEFINED guard-only (D2), fuel-monotone
  (kernel), SOUND for tmCost.2 on all inputs (kernel
  D4). EBT <= ΨU at inputs <=F (kernel D3).
- Φtraj closed form: ΨU c K <= K*(K+2)^(2K)*(K+1)^K*
  (sqrt K+2)^K (kernel D1), and this closed form
  EXCEEDS altQ d at K=3d+4 for all d>=1 (kernel
  altQ_lt_ΨUbound): no d0 for GAP-PERSISTS from the
  uniform closed form. Bound-form crossing, driven by
  the per-prec-level (F+sqrt F+1)(sqrt F+2) ΨU factor
  and rank exponents <= size.
- Saturation test by depth: precChain actual queries
  at (K,0) are 1 at every depth (kernel D5), while
  EBT charges >=F (kernel D5): the crossing is bound
  weakness at snd=0 prev chains, not construction.
  No saturation family found in any tested family.
- OVERALL: persistence UNKNOWN both directions.
  Minimum stays 7 (RichPad-level collapse only).
  Remaining single induction named: snd-gated prev
  term in EBTStep prec (drop prev term at snd=0) plus
  trajectory-snd ΨU (prec factor (snd+F+1) with actual
  snd from the input, D5/D6 fix), after which the
  prec-chain EBT at (K,0) is O(size) and the top-level
  comparison must be re-run per constructor depth.
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`ΨU_mono_le`, `ΨU_le_closed`, `ranks_le_size`,
  `ΨU_K_bound`, `altQ_lt_ΨUbound`, `EBTStep_mono`,
  `EBT_mono_le`, `EBT_le_ΨU`, `rfind_step_inputs_lt`,
  `eval_empty_le_EBT_aux`, `eval_empty_le_EBT`,
  `tmCost_empty_le_EBT`, `precChain_eval_pair0`,
  `tmCost_precChain_pair0`, `EBT_precChain_ge`);
  earlier native chunks unchanged (disclosed in file
  header). Design/shadow only: no filler existence
  claimed, no P=NP or P!=NP claim, no circuit lower
  bound. SlotIIAtom, docs, sister files untouched.

REMAINING: snd-gated prev term + trajectory-snd ΨU
closed form and re-run top-level comparison (named
above); saturation search via actual attainments on
prec/comp families at (K,0); M1 comp-cf prec heads in
step form; [n+1,n+8] excess classification; general
gated family kernel theorem; even-K interval union;
linear-clock persistence.

Closures searched: EBT guard-only trajectory bound
(defined, monotone, sound for tmCost.2 kernel);
EBT<=ΨU at inputs<=F (kernel, snd=0 inline fuel
induction); ΨU closed form + K-bound + altQ crossing
of the closed form (kernel); precChain actual=1 vs
EBT>=F at snd=0 (kernel pair). Not searched: snd-gated
prev term variant (named fix); trajectory-snd ΨU;
saturation families beyond precChain/rfindNest/sqCode.
