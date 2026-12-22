# WATSON loop collapse_24 - ZOOM to successful-trajectory inputs: Psi-v4 guard-clamped prec-cg variant (EBprecG cg term charged only at guard-admissible round inputs <= F-1, else 0) proved sound for tmCost forall c x F by direct trajectory induction (kernel, prec case via eval_succ_guard on cg success); Psi-v4 <= Psi-v3 pointwise (kernel); precSatCode crossing collapses: Psi-v4 <= 18s+3 < altQ(4s+2) forall s>=2 (kernel, guarded cg term drops tower input); satCode/precChain-nested/straight/rfindNest transfer < altQ kernel; general forall-codes Phi^v4 < altQ at K=3d+4 NOT proved - exact remaining terms: prev-chain joint (snd,fuel) envelope at cf positions + rfind EBT2 visited-input envelope; bound-crossing on driver families closed, no attainment family; minimum stays 7; loop_23 native witness replaced by kernel computation

DIAL-OR-ZOOM DECISION: ZOOM (not dial). Blocker is
structural: Ψv3 charges prec cg rounds at tower pair
inputs that guard-fail on every successful trajectory
(loop_23 D3/D5). No constant tightening fixes a charge
at a guard-failing input; the clamp must move inside
EBprec's cg term, charged only at guard-admissible
(successful-trajectory) inputs.

DOMAIN CENSUS (per object, never averaged):
- D1 EBprecG/Psi-v4 defs (kernel): `EBprecG U prev F cf cg a`
  mirrors EBprec (loop_21) except the cg round term:
  `if pair a (pair m (out0Val prec (pair a m) (F-1))) <= F-1
  then U cg (that input) else 0` — the exact entry guard
  of cg at clause fuel F (OEvalnQ prec, SlotIIAtom:533-540).
  cf once per level, prev per level unchanged.
  `Psi-v4aux` mirrors Psi-v3aux (comp clamp
  min(out0Val,F-1), rfind' EBT2 stopIdx sum) with EBprecG
  prec clause; `Psi-v4 (F+1) c x = aux (Psi-v4 F) (F+1)
  (codeSize c) c x`. Irrelevance + eq lemmas kernel
  (`Psi-v4aux_irrel/eq`, pair/comp/rfind_eq, prec_aux,
  prec_snd0_succ, leaves).
- D2 soundness DIRECT (kernel): `eval_empty_le_Psi-v4_aux`
  + `eval_empty_le_Psi-v4` + `tmCost_le_Psi-v4`
  forall c F x: fuel induction mirroring loop_22's Psi-v3
  proof, NOT via EBT3 <= Psi-v4 (loop_18 clamp
  counterexample closes that route). Prec succ case: cg
  success hg at round input gives
  `pair a (pair m i) <= F` by `eval_succ_guard_local`,
  so the EBprecG guard is the identity on the actually
  visited cg input (`if_pos`), termwise matching the
  trajectory decomposition qb+qi+qz. Comp case: clamp
  identity on successful cf inputs (loop_22 argument).
  rfind': loop_15/22 aux verbatim (EBT2 sums, stopIdx).
  Failure case 0 by tmCost definition.
- D3 Psi-v4 <= Psi-v3 (kernel): `EBprecG_le_EBprec`
  (guarded cg term <= unguarded termwise; congr/mono
  hypotheses pointwise on U/prev) + aux induction
  `Psi-v4aux_le_Psi-v3aux` + fuel induction
  `Psi-v4_le_Psi-v3` forall F c x. Transfers loop_23
  upper bounds: `Psi-v4_precChain1_le` <= 3*2^m-2,
  `Psi-v4_precChain_nest_lt_altQ` < altQ at nest clock
  forall d>=2, `Psi-v4_satCode_lt_altQ` < altQ forall s>=2.
  Lower driver bound retained: `Psi-v4_precChain1_ge`
  m+1 <= Psi-v4 precChain1 at snd m (EBprecG_query_ge,
  cf copies every level regardless of guard) — linear,
  no tower resurrection.
- D4 precSatCode recomputation (kernel): 
  `Psi-v4_precSatCode_lt_altQ`: Psi-v4 (12s+10)
  (precSatCode s) (pair 0 1) < altQ (4s+2) forall s>=2,
  d = 4s+2 >= 10. EBprecG snd=1 cg guard fails:
  pair 0 (pair 0 tpVal(3s)) >= tpVal >= 2^(2^(3s-1))
  >= 2^(3s) >= 12(s-2)+34 = 12s+10 > 12s+9 (kernel pow
  chain, aux_pow12_exp loop_23 + aux_pow_le_exp19), so
  the cg term drops to 0. Remaining three charges are
  tpCode straight terms <= 6s+1 each (cf level term,
  EBprecG 0 base, prev-fuel snd0 term via
  Psi-v4_prec_snd0_succ), total <= 18s+3
  < 3^(4s+2) <= altQ (`aux18_lt_pow3` + `altQ_ge_pow3`).
  `Psi-v4_precSatCode_lt` at K=3(4s+2)+4 with clockProd
  identity. The loop_23 crossing on this family is
  closed; actual was (K,0) (loop_23 kernel) and now the
  bound itself is at guard-fail scale (< altQ, and in
  fact O(K) on this family).
- D5 straight/rfind/precChain-0 (kernel): 
  `Psi-v4_straight_le` straightB => <= codeSize,
  `prod_straight_Psi-v4` <= altQ forall d>=1;
  `Psi-v4_rfindNest_le` <= 1 forall F k x (rfind' term
  identical to Psi-v3's, stopIdx nest = 0);
  `Psi-v4_precChain_zero_le` <= 1 at input 0.
  Actuals banked unchanged: precChain-nested actual
  < altQ forall d>=2 (loop_16), depth-3 < altQ forall
  T>=512 (loop_15), precSatCode/satCode actual (K,0)
  (loops_19/23). No attainment family >= altQ in actual
  empty tmCost at product clock (kernel, all families).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-23. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Psi-v3 defs/eqs/soundness (loop_22),
  EBprec/EBprec_le_linear (loop_21), Psi-v4 design vs
  loop_23 remaining term, tpCode/tpVal/precSatCode/
  precChain/altQ_ge_pow3/aux_pow12_exp (loops_13/19/23),
  eval_succ_guard_local, EBT3_comp_chain1_pairss_four_three
  (loop_18 instance, reused for D6).
- SlotIIAtom.lean OEvalnQ prec lines 533-540 (guard
  semantics) via own-file soundness proofs mirroring.
- papers/loop_collapse_19.md, _20.md, _21.md, _22.md,
  _23.md. SquaredBoundShadow untouched (own room);
  ClockFreePhiShadow read-only scope, not needed.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Psi-v4 def + DIRECT soundness tmCost <= Psi-v4
  forall c x F: PROVED kernel (D1/D2). Guard-clamped
  prec-cg is sound by the trajectory guard identity,
  not by EBT3 domination.
- Driver-family comparison: precSatCode bound now
  < altQ forall s>=2 (d0 instance d=10, D4 kernel);
  satCode/nest/straight/rfindNest all kernel < = altQ
  side (D3/D5). Every crossing family of loops_19-23
  is closed for Psi-v4.
- General GAP-PERSISTS (Psi-v4 (3d+4) c x < altQ d
  forall c x d>=d0): NOT proved. Exact remaining terms:
  (i) prev-per-level chain at cf positions — needs the
  joint (snd, fuel) envelope (snd decreases along the
  prev chain; precChain1 exact-cancellation shape of
  loop_23 D2 generalized to arbitrary cf/cg budgets);
  (ii) rfind' EBT2 sum over visited inputs
  pair a (m+k), k <= stopIdx <= sqrt F — EBT2 uniform
  envelope at clock scale (loop_14 PsiU2 machinery is
  above altQ scale in general). No crossing family for
  Psi-v4 was found (precChain1_ge linear only; nested
  families transfer < altQ), and no saturation family
  exists in actuals (D5).
- OVERALL: UNKNOWN for the general product bound with
  exact terms (i)/(ii) named; minimum stays 7.
  Claiming minimum 6 would need the joint envelope
  lemma; claiming saturation would need an attainment
  family — none exists in tested families (kernel).
  No filler claim, no P=NP/P!=NP claim.
- D6 native cleanup (kernel): loop_23's
  `Psi-v3_comp_witness_val` native_decide replaced by
  kernel proof (EBT3 half = banked
  `EBT3_comp_chain1_pairss_four_three` loop_18;
  Psi-v3 half = comp_eq + precChain1 EBprec unfold at
  pair 1 1). No new native_decide this loop; the
  earlier EBonce_not_sound native chunk (loop_21,
  disclosed there) is unchanged above this section.
- Build: `lake env lean BothCollapseShadow.lean` (in
  lean/, serialized — checked no lean/lake process
  before building; SlotIIAtom.olean present from
  loop_23 rebuild) EXIT=0, 0 sorryAx. New theorems
  kernel standard trio (EBprecG_congr/le_EBprec/
  query_ge, Psi-v4aux_irrel/eq, Psi-v4_pair/comp/rfind/
  prec_aux, Psi-v4_prec_snd0_succ, Psi-v4aux_le_Psi-v3aux,
  Psi-v4_le_Psi-v3, Psi-v4_straight_le, prod_straight_Psi-v4,
  Psi-v4_rfindNest_le, Psi-v4_precChain_zero_le,
  Psi-v4_precChain1_ge/le, Psi-v4_precChain_nest_lt_altQ,
  Psi-v4_satCode_lt_altQ, eval_empty_le_Psi-v4_aux/_le,
  tmCost_le_Psi-v4, Psi-v4_precSatCode_lt_altQ/_lt,
  Psi-v3_comp_witness_val now kernel). Sister files
  untouched.

REMAINING: joint (snd,fuel) prec envelope for Psi-v4
(prev chain with decreasing snd, arbitrary cf/cg
budgets, size accounting per prec node); rfind EBT2
visited-input envelope at clock scale (stopIdx <= sqrt F
visited snd bounds + EBT2 precChain-type closed forms);
altCode empty-oracle exact actuals; small-T depth-3
exact actuals; even-d guard-fail family parity;
general gated family kernel theorem; linear-clock
persistence.

Closures searched: guard-clamped prec-cg variant
definition (kernel EBprecG); direct tmCost soundness
(kernel, guard identity in prec/comp cases); Psi-v4 <=
Psi-v3 transfer (kernel); precSatCode recomputation
(kernel < altQ forall s>=2, cg term drops); straight/
rfindNest/precChain-0 sharpness (kernel); loop_23
native witness -> kernel (done). Not searched: joint
(snd,fuel) envelope (named term i); EBT2 rfind visited
envelope at clock scale (named term ii).
