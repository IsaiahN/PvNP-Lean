# WATSON loop collapse_35 - Env5sharp3 sharp-form cg budget + Bsup3 PROVED kernel (maxUpTo cg budget over round inputs, BudOk3 with cg clause, stopSumB3 admissibility; Psi-v5aux <= Env5sharp3aux under BudOk3 with NO Env5-envelope hyp; Psi-v5 <= Env5sharp3 <= Env5, tmCost <= Env5sharp3); prec uniformity with sharp3-OWN budgets both slots (Env5sharp3_prec_le_EnvPrec3's3: Bf sum-form sharp3 cf summands via stopSumB3 prec-clause budget equality, Bg3 maxUpTo sharp3 cg values at prec budget — no Env5aux term anywhere in sharp3 clauses); nested Bsup3 delta-free ((min(stopIdx,v)+1)*Bsup3, Bsup3 maxUpTo-form over visited snds); precSatCode via sharp3 < altQ (4s+2) forall s>=4 (d0=4 route; banked Psi-v5 route loop_32 d0=2 unchanged); general forall-codes Phi^sharp(K) < altQ NOT closed (numeric bounds on Ba^/Bg^/Bsup3 still pass through Env5 majorant — sharp3 values bounded via Env5sharp3aux_le_Env5aux termwise); verdict UNKNOWN, minimum stays 7

PRIORITY NOTE (user, 2026-12-22): P VS NP VERDICT is the sole critical path; classification (this A2 line) fills in after the verdict. This loop finishes collapse_35 to its done-when and stops; no collapse_36 starts until main session signals. Build-slot priority goes to P-critical rooms (lockstep R1/bump, T4bind, T7-sim); this loop's builds go through the global slot wrapper only, no tight retry loop under contention.

ZOOM DECISION: budget-value stratum. The cg
budget in the prec clause is now valued in
sharp-form (max over round inputs of sharp3aux cg
values at the prec budget), replacing loop_29-34's
Env5aux-form Bg; rfind visited bound Bsup3 is
likewise sharp-form (maxUpTo over visited snds).

DOMAIN CENSUS (per object, never averaged):
- D1 maxUpTo (kernel def + lemmas): `maxUpTo g`
  (max of g over [0..n] by recursion);
  `le_maxUpTo` (term <= max), `maxUpTo_le`
  (all terms <= M => max <= M), `maxUpTo_congr`,
  `maxUpTo_mono_B` (monotone in bound).
- D2 BudOk3/stopSumB3 (kernel defs + admissibility):
  `BudOk3` = BudOk (loop_31) with prec clause
  cf component AND cg component forall y <= F-1;
  `stopSumB3` prec clause = max(stopSumB3 cf
  (fst x), maxUpTo (stopSumB3 cg .) (F-1));
  rfind/pair/comp clauses as loop_31.
  `BudOk3_of_stopSumB3` (kernel): stopSumB3 <= v
  => BudOk3 v (prec cg component via
  le_maxUpTo + max_right).
- D3 Env5sharp3 soundness (kernel):
  `Env5sharp3aux` = Env5sharp2aux (loop_31) with
  prec cg budget maxUpTo (fun z => aux cg z v)
  (F-1) in place of the Env5aux-form value.
  `Psi-v5aux_le_Env5sharp3aux` under BudOk3 with
  ONLY pointwise hp (no Env5-envelope hp5 —
  dropped, cg budget is sharp-form bounded via
  IH at round inputs + le_maxUpTo; prec via
  EBprecG_le_sum_at; rfind via BudOk3 telescope
  budgets v-k). `Psi-v5_le_Env5sharp3`
  (stopSumB3 budget), `tmCost_le_Env5sharp3`.
  `Env5sharp3aux_le_Env5aux` + `Env5sharp3_le_Env5`
  (kernel majorant: cg max-term termwise
  <= Env5aux at (F-1, sqrt (F-1)) via IH +
  Env5aux_mono + maxUpTo_le).
  `Env5sharp3aux_irrel` (kernel, prec case via
  maxUpTo_congr).
- D4 prec uniformity sharp3-own (kernel):
  `Env5sharp3_prec_le_EnvPrec3's3`: Env5sharp3 F
  (prec cf cg) x <= EnvPrec3' Bf Bg3 F (snd x)
  with Bf F' = sum_{f<=F'} sharp3aux cf summands
  at bound (size cf+size cg), budget V f =
  max (stopSumB3 f (size sum) cf (fst x),
       maxUpTo (fun y => stopSumB3 f (size sum) cg y) (f-1))
  (the FULL stopSumB3 prec-clause value written
  in fst-only form: the cf term at f=F+1 EQUALS
  the summand by hbud — stopSumB3 (F+1)
  (codeSize prec) prec x = V (F+1) after rewriting
  codeSize prec = (size sum)+1 — so no separate
  cf-only budget equality is claimed, since
  stopSumB3's prec clause is a max, not cf alone;
  fst-only form also makes the ihF step at
  pair (fst x) j typecheck without snd-dependent
  budgets) and Bg3 F' = maxUpTo (fun z =>
  sharp3aux cg z (V F')) (F'-1) (sharp3-form,
  NO Env5aux term). Closed form
  `Env5sharp3_prec_le_closed's3` (kernel):
  <= (F+snd+2)*2^snd*(Ba^ F + Bg^ F), Ba^/Bg^
  max envelopes over fuels (maxUpTo Bf/Bg3,
  monotone by maxUpTo_mono_B) via banked
  EnvPrec3'_mono_budgets_pw (kernel this loop:
  pointwise budget mono for EnvPrec3') +
  EnvPrec3'_le_EnvPrec slack (loop_33) +
  EnvPrec_le_pow2. Numeric bounds on Ba^/Bg^
  still pass through Env5 (sharp3<=Env5
  termwise) — structural Env5-freedom, not
  numeric gain yet.
- D5 nested Bsup3 (kernel):
  `Env5sharp3aux_nestedRfind_le` (+hp):
  Env5sharp3aux (nestedRfind delta cf) x v
  <= (min(stopIdx cf x F, v) + 1) * Bsup3(x,v)
  for ALL delta, Bsup3(x,v) = maxUpTo (fun t =>
  sharp3aux cf (pair fst t) (v-(t-snd x)))
  (snd x + stopIdx cf x F) (level 1 exact
  min-sum + irrel to codeSize cf bound;
  levels >=2 collapse via stopIdx_nestedRfind_
  eq_zero loop_30). `Env5sharp3_nestedRfind_le_gen`
  fuel form. Bsup3 <= Env5aux visited bound
  (sharp3<=Env5aux termwise + maxUpTo_le) —
  delta-free as loops_30/31, Env5-free form.
- D6 precSatCode via sharp3 (kernel):
  `Env5sharp3_precSatCode_lt_altQ's3`: s>=4 =>
  Psi-v5 (12s+10) (precSatCode s) (pair 0 1)
  < altQ (4s+2) (d0=4 this route). Via D4 closed
  form at snd=1: (12s+13)*2*(Ba^ + Bg^) with
  Ba^ <= (12s+11)*(6s+1) (maxUpTo of sum-form
  Bf, termwise Env5sharp3aux<=Env5aux +
  Env5aux_eq + fuel-0 tpCode vanishing +
  Env5_tpCode_le) and Bg^ <= (16s+18)*2^(2s+4)
  (maxUpTo termwise <= Env5 precChain1 bound
  loop_32 via sharp3aux<=Env5aux + Env5mono);
  arithmetic le_induction ratio <= 16 < 81
  (as loop_34). Consistent with banked actuals
  (precSatCode (K,0), nestedRfind (K,3));
  banked Psi-v5 route (loop_32, d0=2) and
  sharp2 route (loop_34, d0=4) unchanged.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-34. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Env5sharp2aux/BudOk/stopSumB
  (loop_31), stopIdx telescope + nested collapse
  (loop_30), EnvPrec3' + slack (loop_33),
  sharp2-own cf budget pattern (loop_34),
  Env5sharp3aux_le_Env5aux pattern (loop_31 D3),
  Psi-v5aux_irrel pattern (loop_27).
- papers/loop_collapse_23.md.._34.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Env5sharp3 def + soundness under BudOk3 (no
  Env5-envelope hyp) + Psi-v5 <= Env5sharp3
  <= Env5 + tmCost <= Env5sharp3: PROVED kernel
  (D2/D3). Prec uniformity with sharp3-own
  Bf/Bg3 in EnvPrec3' (no Env5aux term):
  PROVED kernel (D4). Bsup3 nested delta-free
  bound: PROVED kernel (D5). precSatCode via
  sharp3 < altQ forall s>=4: PROVED kernel
  (D6, d0=4 this route).
- Comparison: no saturation family: actuals
  GAP-side on all tested families (banked kernel
  actuals loops_15-34; precSatCode/nestedRfind
  reps consistent above). Bound-form crossing
  under Env5 majorant remains non-saturation.
- General GAP-PERSISTS (Phi^sharp (3d+4) c x
  < altQ d forall c x d>=d0, hence minimum 6):
  NOT proved. Exact remaining terms: (i) numeric
  bounds on Ba^/Bg^/Bsup3 still pass through
  Env5 majorant (sharp3<=Env5 termwise) — the
  sharp3 closed form is structurally Env5-free
  but its clock-scale estimate inherits the
  EnvY tower via Bg^ <= Env5 precChain1-type
  bounds and Ba^ <= (F+1)*Env5-value bounds;
  a sharp3-native closed form (BudOk budgets
  stopSumB3_le loop_32-style numeric bound
  composed through EnvPrec3' without Env5
  intermediate values) is the remaining
  formalization; (ii) rfind Bsup3 numeric value
  at clock reps (maxUpTo over visited snds of
  sharp3aux cf — bounded here only via Env5).
  Minimum stays 7. No filler claim, no
  P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; slot priority to P-critical
  rooms respected, no tight retry under
  contention). Disclosure: the first loop_35
  build exposed errors in the loop_34 block of
  the same file (hbud rfl at non-succ depth,
  htp0 show depth, harith step16 exponent/e2,
  zero/succ show summand fuel, term-mode
  hclosed swallowing the next simp); these were
  repaired minimally in this loop (rw codeSize
  prec = sum+1, t-induction for htp0, loop_35-style
  calc for step16, f-form summands, by-exact
  hclosed) alongside the loop_35 fixes (V-form
  budgets above, le_maxUpTo explicit g, haux0
  arity, nestedRfind explicit g + simpa).
  Kernel EXIT=0, 0 sorryAx, axioms
  standard trio printed for new theorems
  (Psi-v5aux_le_Env5sharp3aux, Psi-v5_le_Env5sharp3,
  tmCost_le_Env5sharp3, Env5sharp3aux_le_Env5aux,
  Env5sharp3_le_Env5, Env5sharp3aux_irrel,
  Env5sharp3_prec_le_EnvPrec3's3,
  Env5sharp3_prec_le_closed's3,
  Env5sharp3aux_nestedRfind_le,
  Env5sharp3_nestedRfind_le_gen,
  Env5sharp3_precSatCode_lt_altQ's3;
  BudOk3_of_stopSumB3 and maxUpTo lemmas transitive
  via Psi-v5_le_Env5sharp3aux trio);
  no native_decide added (pre-existing native items
  in older sections untouched). Sister files
  untouched. Build logs deleted after use.
  Disclosure: one redirected run reached EOF with
  0 errors and full axioms output but wrapper
  EXIT=1 (PowerShell NativeCommandError artifact
  from lake stderr warnings); rerun plain via
  wrapper gave clean EXIT=0.

REMAINING: sharp3-native numeric closed form
(Ba^/Bg^/Bsup3 bounded via stopSumB3/BudOk3
accounting WITHOUT Env5 intermediate values,
composed through EnvPrec3' prec nesting and
rfind telescope), closing Psi-v5(K) < altQ d
forall codes at K=3d+4 (minimum 6), or a
saturation family with kernel attainments;
altCode empty exact actuals; small-T depth-3
actuals; linear-clock persistence; general
gated family kernel theorem. (Per priority
note: no new collapse loop starts until main
session signals; P VS NP verdict critical path
first.)

Closures searched: max-form cg budget in sharp3
clause (kernel D3); BudOk3 telescoping soundness
without Env5 envelope (kernel D3); sharp3-own
Bf/Bg3 in EnvPrec3' composition (kernel D4);
Bsup3 delta-free nested bound (kernel D5);
precSatCode via sharp3 d0=4 (kernel D6).
Not searched: sharp3-native numeric closed form
(named term i); general Phi^sharp < altQ (open);
saturation families (none found).
