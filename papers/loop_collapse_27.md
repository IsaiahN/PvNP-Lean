# WATSON loop collapse_27 - Psi-v5 recursive-rfind variant SOUND (kernel tmCost <= Psi-v5 forall c x F via guarded fuel monotonicity: naive fuel mono is FALSE for Psi-v4/Psi-v5 by kernel counterexample comp precChain1 succ x=29 fuels 30/31, but success-guarded mono holds); Psi-v5 <= Psi-v4 pointwise FALSE (kernel instance rfind' precChain1 pair 0 6 fuel 8: Psi-v5 >=64 > Psi-v4 <=56); loop_26 rfind crossing family collapses under Psi-v5 (<=4 < altQ kernel, actual (K,3)); precSatCode/satCode/precChain-nested/rfindNest transfer < altQ kernel via Psi-v5=Psi-v4 on rfind-free codes; general forall-codes Phi^v5 < altQ at K=3d+4 NOT proved (Env5 clock arithmetic with size*(x+1) invariant remains); verdict UNKNOWN, minimum stays 7

DIAL-OR-ZOOM DECISION: ZOOM (structural). Ψv4's rfind
clause inherited EBT2 verbatim (loop_26 crossing
driver); Ψv5 charges cf recursively at visited inputs
instead. The blocker was fuel-nonmonotonicity of the
comp clamp — resolved by success-guarded mono, not
by dialing constants.

DOMAIN CENSUS (per object, never averaged):
- D1 Psi-v5 def (kernel): `Psi-v5aux prev F d` mirrors
  Psi-v4aux (pair/comp clamped/prec EBprecG) except
  rfind': `EBSumOfC (fun k => Psi-v5aux prev F d cf
  (pair fst (snd+k))) (stopIdx cf x F)` — structural
  recursion on codeSize budget d (EBT2Step pattern).
  Irrelevance/eq lemmas kernel (pair/comp/rfind/prec_aux,
  prec_snd0, leaves, straight ≤ codeSize).
- D2 fuel mono FALSE unconditional (kernel):
  `Psi-v5_comp29_val`/`Psi-v4_comp29_val`: at
  `.comp (precChain 1) .succ`, x=29:
  value at fuel 31 = 1 (min(out0Val succ 29 31,30)=30,
  snd(30)=0, precChain1 = query =1) but value at
  fuel 30 ≥ 32 (min(30,29)=29, snd(29)=5,
  `Psi-v4_precChain1_ge_pow` 2^5≤Ψv4 precChain1,
  kernel). Hence `Psi-v5_not_mono`/`Psi-v4_not_mono`:
  Ψ(F) ≤ Ψ(F+1) is false in general — the comp clamp
  min(out0Val,F-1) is fuel-nonmonotone in bound form.
  This kills every naive Ψv5 soundness route via
  fuel mono at the rfind cf step.
- D3 guarded mono (kernel): `OEvalnQ_persist_le`
  (banked succ_persist iterated); `prec_eval_levels`
  (decomposition package: at every snd level j≤M of a
  successful prec eval, cf/prec/cg evals exist at
  fuel F-(M-j) resp. F-(M-(j+1))); `rfind_eval_cf_levels`
  (cf evals at visited inputs at decreasing fuels);
  `Psi-v5aux_guard_mono` (aux mono on successful evals,
  prev hyp at fuel F1-1; prec case by EBprecG level
  induction using package + persistence: round inputs
  equal at both fuels via out0Val_spec on persisted
  prev evals; rfind case by visited levels + stopIdx
  equality); `Psi-v5_step_mono` (fuel induction,
  prev hyp = step IH); `Psi-v5_guard_mono`:
  eval at F1 success ⇒ Ψv5 F1 ≤ Ψv5 F2 ∀F2≥F1.
  Guarded mono is true exactly where naive mono
  fails vacuously (comp29 eval at fuel 30 is none:
  precChain1@29 cg guard fails in actual eval).
- D4 soundness (kernel): `eval_empty_le_Psi-v5_aux`,
  `eval_empty_le_Psi-v5`, `tmCost_le_Psi-v5` ∀c x F.
  Mirrors Ψv4 (loop_24) except rfind cf step: actual
  cf cost at fuel G+1 ≤ Ψv5(G+1) cf z (fuel/code IH)
  ≤ Ψv5(F+1) cf z (guarded mono, eval success at
  G+1) = Ψv5aux charge (aux_eq). Failure case 0.
- D5 Psi-v5 ≤ Psi-v4 FALSE (kernel):
  `Psi-v5_not_le_Psi-v4`: at `.rfind' (precChain 1)`,
  x=pair 0 6, fuel 8: stopIdx=0 (guard 36>7, eval
  none), Ψv5 = Ψv5 precChain1 term ≥2^6=64
  (`Psi-v5_precChain1_eq_Psi-v4` + ge_pow), Ψv4 =
  EBT2 term ≤(6+1)(6+2)=56 (`EBT2_precChain1_le_quad`,
  kernel: EBT2 prec recurrence (m+1)+m·ΨU2(query=1)
  +prev ≤ (m+1)(m+2)). Recursive rfind charges MORE
  than EBT2 at large snd (prev-sum exponential vs
  EBT2 quadratic) — Psi-v5 is not dominated by Psi-v4.
- D6 comparison families (kernel): rfind-free codes
  agree: `Psi-v5_tpCode_eq`, `Psi-v5_precChain_eq`
  (∀F d x, via EBprecG_congr2 + double induction),
  `Psi-v5_precSatCode_eq` ⇒ `Psi-v5_precSatCode_lt_altQ`
  < altQ(4s+2) ∀s≥2 (loop_24 value); satCode transfer
  < altQ ∀s≥2 (`Psi-v5_satCode_lt_altQ` via comp/pair
  eqs + tpCode/precChain1 eqs); precChain-nested
  transfer < altQ ∀d≥2 (`Psi-v5_precChain_nest_lt_altQ`);
  `Psi-v5_rfindNest_le` ≤1 (stopIdx nest=0, recursive
  term = smaller nest). Loop_26 crossing family under
  Ψv5: `Psi-v5_rfindPrecChain_le` ≤4 (stopIdx=0 via
  kernel eval some(1,3); k=0 term: EBprecG level1 =
  query1 + guarded precChain@0 (≤1, precChain_eq +
  loop_24 zero bound) + prev snd0 =1 + tail1) and
  `Psi-v5_rfindPrecChain_lt` < altQ(4t+4) ∀t with
  clockProd identity. Actual (K,3) (loop_26 kernel).
  `Psi-v5_le_Env5` (kernel): recursive-rfind envelope
  Env5aux/Env5 (rfind clause (√F+1)·Env5aux cf at
  visited bound Bv — no ΨU2/EBT2 term anywhere).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-26. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Psi-v4 defs/soundness (loop_24), Env4/EnvE2
  (loop_26), EBprecG_congr (loop_24 shape for congr2),
  OEvalnQ_succ_persist (loop_10), stopIdx_of_eval
  (loop_12), precChain_eval_pair0 (loop_13),
  query_eval_zero proof pattern, rfindPrecChain_tmCost
  (loop_26, eval components reused).
- papers/loop_collapse_23.md.._26.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope.
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Psi-v5 def + DIRECT soundness tmCost ≤ Psi-v5
  ∀c x F: PROVED kernel (D4, via guarded mono D3).
  Psi-v5 ≤ Psi-v4 pointwise: FALSE (kernel D5).
  Unconditional fuel mono Ψv4/Ψv5: FALSE (kernel D2);
  guarded mono: PROVED kernel (D3).
- Comparison: every bound-form crossing family of
  loops_19-26 is < altQ under Ψv5 (kernel D6:
  precSatCode, satCode, nest, rfindNest, and the
  loop_26 rfind family ≤4). No saturation family:
  actuals GAP-side on all families (banked kernel
  actuals loops_15-26; crossing family actual (K,3)).
- General GAP-PERSISTS (Ψv5 (3d+4) c x < altQ d
  ∀c x d≥d0): NOT proved. Exact remaining term:
  Env5 quantitative clock bound — Env5 recursion
  (prec (m+1) factors, cg reset to B:=F-1, rfind
  (√F+1) factor over visited bound) evaluated at
  B,F ≤ K=3d+4 with the joint invariant
  codeSize(c)·(x+1) ≤ K propagated through comp
  clamp (B:=F-1) and prec cg guard (B:=F-1 resets)
  vs cf √-descent; the (size,x) clock arithmetic
  closing Env5(K,c,B,m) < altQ d is the open lemma.
  Minimum stays 7. Claiming 6 needs that arithmetic;
  claiming saturation needs an attainment family —
  none exists in tested families (kernel actuals).
  No filler claim, no P=NP/P≠NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  all new theorems (Part A commit 2dd1d2a9 +
  OEvalnQ_persist_le, eval_guard_le, prec_eval_levels,
  rfind_eval_cf_levels, Ψv5aux_guard_mono, Ψv5_step_mono,
  Ψv5_guard_mono, eval_empty_le_Ψv5_aux/_le, tmCost_le_Ψv5,
  Ψv5_le_Env5, Ψv5_tpCode_eq, Ψv5_precChain_eq,
  Ψv5_precSatCode_eq/_lt_altQ, Ψv5_precChain_nest_lt_altQ,
  Ψv5_rfindNest_le, Ψv5_satCode_lt_altQ,
  rfindPrecChain_eval, Ψv5_rfindPrecChain_le/_lt);
  no new native_decide. Sister files untouched.

REMAINING: Env5 clock arithmetic (joint
codeSize·(x+1) invariant through comp/cg B-resets,
prec (m+1) products along cf √-descent chains,
rfind (√F+1) factors — close vs altQ d at K=3d+4
∀d≥d0 or find Ψv5 bound-form crossing family with
kernel actuals deciding); altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence;
general gated family kernel theorem.

Closures searched: Ψv5 definition (kernel D1);
naive fuel mono (REFUTED kernel D2); guarded mono
(kernel D3); direct Ψv5 soundness (kernel D4);
Ψv5≤Ψv4 (REFUTED kernel D5); driver-family
comparisons under Ψv5 incl. loop_26 crossing family
collapsing to ≤4 (kernel D6); Env5 recursive
envelope (kernel D6). Not searched: Env5 clock
arithmetic (named term); Ψv5 bound-form crossing
families beyond rfindPrecChain (none found; Ψv5
precChain1 lower bound 2^m at snd m is the largest
known driver, at clock m≤√K ≪ altQ).
