# WATSON loop collapse_34 - sharp2-own fuel-indexed budgets in EnvPrec3' composition PROVED kernel for cf slot (Env5sharp2_prec_le_EnvPrec3's: Bf F' = sum_{f<=F'} sharp2aux cf values at bound (size cf+size cg), budget stopSumB f (size sum) cf (fst x) — cf term at fuel F+1 EQUALS the f=F+1 summand by stopSumB prec clause defeq, le_EBSumOfC; no Env5 majorant, no uniformity hyp, snd=0 cumulation from loop_33 survives by construction); cg slot remains Env5-valued by sharp2 clause definition (named term, no claim); precSatCode via sharp2-own cf budget < altQ (4s+2) forall s>=4 (d0=4 this route, banked Psi-v5 route loop_32 d0=2 unchanged); general forall-codes Phi^sharp(K) < altQ NOT closed (cg Bg and rfind Bsup still Env5-tower); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: budget-source stratum. The cf
budget in EnvPrec3' composition is now sharp2's
OWN fuel-indexed value (sum over fuels of sharp2aux
cf summands at the prec subcall bound/budget), so
the cf slot carries no Env5-tower term. The cg
slot cannot follow suit inside the current
Env5sharp2 definition: its prec clause charges cg
through the Env5aux-form value by definition
(loop_29/31), so Bg remains Env5-valued — named
exact term below, not hidden.

DOMAIN CENSUS (per object, never averaged):
- D1 sharp2-own prec composition (kernel):
  `Env5sharp2_prec_le_EnvPrec3's`: Env5sharp2 F
  (prec cf cg) x <= EnvPrec3' Bf Bg F (snd x) with
  Bf F' = EBSumOfC (fun f => Env5sharp2aux
  (fun c x => Env5sharp2 (f-1) c x) f
  (codeSize cf + codeSize cg) cf (fst x)
  (stopSumB f (codeSize cf + codeSize cg) cf
  (fst x))) F' (fuel-indexed sum-form budget,
  monotone in F' by EBSumOfC_mono_B — no fuel
  monotonicity of Env5sharp2 needed) and
  Bg F' = Env5 F' cg (F'-1) (sqrt (F'-1)).
  Fuel induction generalizing x: cf term EQUALS
  f=F+1 summand of Bf (F+1) (budget equality by
  stopSumB prec clause defeq: stopSumB (F+1)
  (codeSize prec) prec x = stopSumB (F+1)
  (size sum) cf (fst x); prevE match by
  (F+1)-1 = F defeq) hence <= Bf (F+1) by
  le_EBSumOfC; cg term identical Env5aux-form
  value = Bg (F+1) by Env5aux_eq; prevsum
  termwise IH at fuel F-1 with F-1 budgets
  (snd=0 cumulation clause of EnvPrec3' matches
  sharp2 clause (cf + Bg + prevterm) exactly).
  Unfolding via heq lemma (codeSize prec rw +
  set V for stopSumB budget term).
- D2 closed form (kernel): `Env5sharp2_prec_le_closed's`:
  <= (F+snd+2)*2^snd*(Bf F + Bg F) via banked
  EnvPrec3'_le_EnvPrec slack (loop_33, budgets
  mono: Bf by EBSumOfC_mono_B, Bg by Env5_mono)
  + EnvPrec_le_pow2. Bf F is sharp2-own (sum of
  sharp2aux cf values); Bg F Env5-valued.
- D3 precSatCode via sharp2-own cf budget (kernel):
  `Env5sharp2_precSatCode_lt_altQ's`: s>=4 =>
  Psi-v5 (12s+10) (precSatCode s) (pair 0 1)
  < altQ (4s+2) (d0=4 this route). Via D2 at
  snd=1: (12s+13)*2*(Bf+Bg) with Bf <=
  (12s+11)*(6s+1) (termwise: sharp2aux tpCode
  <= Env5aux tpCode via Env5sharp2aux_le_Env5aux
  + Env5aux_eq (fuel-0 summand vanishes:
  aux at fuel 0 on tpCode = 0 by bound induction)
  + Env5_tpCode_le loop_33) and Bg
  <= (16s+18)*2^(2s+4) (loop_32 EnvPrec2 bound);
  arithmetic (12s+13)*(16s+18)*2^(2s+6)
  < 3^(4s+2) forall s>=4 by le_induction
  (ratio <= 16 < 81), altQ_ge_pow3. Consistent
  with banked actuals (precSatCode (K,0) loop_23,
  nestedRfind (K,3) loop_28); banked Psi-v5
  route (loop_32, d0=2) unchanged and stronger.
- D4 budget-source status: cf slot sharp2-own
  (D1, no Env5 term); cg slot Env5-valued by
  sharp2 clause definition (Env5aux-form Bg,
  loop_29/31) — replacing it needs Env5sharp3
  (sharp2aux cg summand Bg, sum-form lossy per
  prec node) or max-form Bg via List.maximum
  (not formalized; sum-form Bg in EnvPrec3'
  composition would reintroduce an (F+1) factor
  per prec level, worse than Env5 Bg at clock
  scale for precChain1-type cg). rfind Bsup
  Env5-valued (loop_30/31 D3 unchanged).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-33. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EnvPrec3'/Env5sharp2_prec_le_EnvPrec3'
  (loop_33), Env5sharp2aux_le_Env5aux +
  Env5sharp2_le_Env5 (loop_31), Env5aux_eq/irrel,
  Env5_tpCode_le (loop_33), Env5_prec_le_EnvPrec2
  (loop_28a), stopSumB def/clauses (loop_31),
  Psi-v5aux_irrel pattern (loop_27, not needed:
  budget equality is definitional here).
- papers/loop_collapse_23.md.._33.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- sharp2-own cf budgets in EnvPrec3' composition
  (Env5sharp2_prec_le_EnvPrec3's + closed form):
  PROVED kernel (D1/D2). precSatCode via sharp2
  < altQ forall s>=4: PROVED kernel (D3, d0=4).
- Comparison: no saturation family: actuals GAP-side
  on all tested families (banked kernel actuals
  loops_15-33; precSatCode/nestedRfind reps
  consistent above). Bound-form crossing under
  Env5 majorant remains non-saturation.
- General GAP-PERSISTS (Phi^sharp (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining terms: (i) cg/prev budgets under
  prec composition are Env5-valued by sharp2
  clause definition (D4) — sharp3 with max-form
  cg summand budget (List.maximum over round
  inputs z<=F-1 of sharp3aux cg z) composed in
  EnvPrec3' is the remaining formalization;
  (ii) rfind Bsup Env5-tower in visited bound
  (loops_30-31). Minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; loop_33 stderr-artifact EXIT=1
  runs disclosed there, final clean run EXIT=0
  with $PSNativeCommandUseErrorActionPreference
  off in command). Kernel EXIT=0 on final run,
  0 sorryAx, axioms standard trio printed for new
  theorems (Env5sharp2_prec_le_EnvPrec3's,
  Env5sharp2_prec_le_closed's,
  Env5sharp2_precSatCode_lt_altQ's); no
  native_decide added. Sister files untouched.
  Build logs deleted after use.

REMAINING: Env5sharp3 with max-form cg budget
(List.maximum summand in prec clause) composed
in EnvPrec3' with sharp2-own cf AND cg budgets,
+ Bsup replacement by sharp3-base closed form,
closing Psi-v5(K) < altQ d forall codes at
K=3d+4 (minimum 6), or a saturation family with
kernel attainments; altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence;
general gated family kernel theorem.

Closures searched: sharp2-own sum-form cf budget
in EnvPrec3' (kernel D1/D2); precSatCode via
sharp2-own budgets d0=4 (kernel D3); budget
equality via stopSumB prec clause defeq (kernel
D1, no irrel/mono lemmas needed). Not searched:
max-form cg budget / Env5sharp3 prec clause
(named term i); general Phi^sharp closed form
< altQ (open); saturation families (none found).
