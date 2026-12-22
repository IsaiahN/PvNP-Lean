# WATSON loop collapse_33 - Env5sharp2 prec uniformity REPAIRED kernel (EnvPrec3' cumulated snd=0 clause: Env5sharp2 F (prec cf cg) x <= EnvPrec3' Bf Bg F (snd x) with fuel-indexed Env5 budgets, prevsum at fuel F-1 using F-1 budgets — no uniformity hypothesis; closed form <= (F+snd+2)*2^snd*(Bf F + Bg F) via EnvPrec3'_le_EnvPrec slack); precSatCode recomputed through sharp2 (< altQ (4s+2) forall s>=4, d0=4 for this route; banked Psi-v5 route loop_32 d0=2 unchanged); general forall-codes Phi^sharp(K) < altQ NOT closed (Env5sharp2 <= Env5 <= EnvY^(10^(size+4)) majorant still crosses; prec closed form composes through Env5 budgets which tower in visited bound); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: guarded fuel-indexed budget stratum.
The loop_32 EnvPrec3 pattern is imported into
Env5sharp2 with the snd=0 defect repaired by
cumulation: EnvPrec3' at snd 0 charges
(Bf+Bg) at every fuel level down the prev chain,
matching sharp2's clause exactly (cf term + cg
budget + prev term), so no uniformity hypothesis
is needed and fuel-nonmonotonicity of Env5sharp2
(comp clamp) is bypassed by indexing budgets by
remaining fuel throughout.

DOMAIN CENSUS (per object, never averaged):
- D1 EnvPrec3' (kernel def): `EnvPrec3' Bf Bg F m`
  fuel-indexed budgets: |0,_ => 0;
  |F+1,0 => (Bf (F+1)+Bg (F+1)) + EnvPrec3' F 0;
  |F+1,m+1 => (m+2)*(Bf (F+1)+Bg (F+1))
  + EBSumOfC (fun j => EnvPrec3' F j) m.
  `EnvPrec3'_le_EnvPrec` (kernel): fuel-monotone
  budgets => EnvPrec3' Bf Bg F m <= EnvPrec (Bf F)
  (Bg F) F m + (F+1)*2^m*(Bf F+Bg F) (induction on
  F: snd=0 cumulation bounded by (F+1) terms each
  <= budget at F via monotonicity, with EnvPrec
  F 0 = Bf F slack absorbed; succ step prevsum
  slack geometric via EBSumOfC_pow2 (kernel:
  sum 2^j = 2^(m+1)-1) + EnvPrec_mono_budgets).
- D2 sharp2 prec uniformity (kernel):
  `Env5sharp2_prec_le_EnvPrec3'`: Env5sharp2 F
  (prec cf cg) x <= EnvPrec3' Bf Bg F (snd x) with
  Bf F' = Env5 F' cf (fst x) (snd (fst x)),
  Bg F' = Env5 F' cg (F'-1) (sqrt (F'-1))
  (fuel induction generalizing x: cf term via
  Env5sharp2aux_le_Env5aux + Env5aux_eq to Bf
  (F+1) — budget stopSumB prec x EQUALS stopSumB
  cf (fst x) by stopSumB prec clause, no mono
  needed; cg term identical Env5aux-form Bg;
  prevsum termwise IH at fuel F-1 with F-1
  budgets; snd=0 case cumulated clause matches
  sharp2 clause (cf + Bg + prevterm) exactly).
  `Env5sharp2_prec_le_closed` (kernel):
  <= (F + snd x + 2)*2^(snd x)*(Bf F + Bg F)
  (D1 + EnvPrec_le_pow2, slack absorbed).
- D3 precSatCode via sharp2 (kernel):
  `Env5sharp2_precSatCode_lt_altQ`: s>=4 =>
  Psi-v5 (12s+10) (precSatCode s) (pair 0 1)
  < altQ (4s+2) (d0=4 this route). Via D2 closed
  form at snd=1: (12s+13)*2*(Bf+Bg) with
  Bf = Env5 (12s+10) (tpCode (3s)) 0 0 <= 6s+1
  (`Env5_tpCode_le` kernel: Env5 tpCode <= 2t+1
  by t-induction + Env5aux_irrel) and Bg
  <= (16s+18)*2^(2s+4) (loop_32 EnvPrec2 bound
  reused); arithmetic (12s+13)*(16s+18)*2^(2s+6)
  < 3^(4s+2) forall s>=4 by le_induction
  (ratio <= 16 < 81), altQ_ge_pow3. Consistent
  with banked actuals: precSatCode actual
  (K,0) (loop_23 kernel), nestedRfind actual
  (K,3) (loop_28) — sharp2 bounds stay gap-side
  on both reps; banked Psi-v5 route (loop_32,
  d0=2) is stronger and unchanged.
- D4 telescope lifting status: BudOk soundness
  for arbitrary cf is loop_31
  (Psi-v5aux_le_Env5sharp2aux under BudOk);
  stopSumB numeric bound loop_32
  (<= (2d+3)*(sqrt F+1)^(d+2)). No new BudOk
  content needed this loop; Env5sharp2 prec
  budgets above are Env5-valued (fuel-indexed),
  not stopSumB-valued — BudOk remains the
  rfind-side accounting only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-32. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EnvPrec3/EnvPrec_le_pow2/EnvPrec_mono_
  budgets (loops_25/28a/32), Env5sharp2aux/clause
  forms + Env5sharp2aux_le_Env5aux (loop_31),
  Env5_prec_le_EnvPrec2 + Env5_query_le_one
  (loops_28a/32), Psi-v5_le_Env5sharp2,
  Env5aux_eq/irrel, tpCode/Psi-v4_tpCode_le,
  altQ_ge_pow3, stopSumB/stopIdx telescope
  (loops_30-31).
- papers/loop_collapse_23.md.._32.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EnvPrec3' def + Env5sharp2_prec_le_EnvPrec3' +
  EnvPrec3'_le_EnvPrec slack + closed form
  Env5sharp2_prec_le_closed: PROVED kernel (D1/D2).
  precSatCode via sharp2 < altQ forall s>=4:
  PROVED kernel (D3, d0=4 this route).
- Comparison: no saturation family: actuals GAP-side
  on all tested families (banked kernel actuals
  loops_15-32; precSatCode (K,0), nestedRfind
  (K,3) consistent above). Bound-form crossing
  under Env5 majorant remains non-saturation.
- General GAP-PERSISTS (Phi^sharp (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining terms: (i) Env5sharp2 closed form
  composes through Env5 budgets Bf/Bg (D2), which
  tower (EnvY^(10^(size+4)), loops_28-29) in
  visited bound — needs sharp2-own budgets in the
  SAME EnvPrec3' composition (Bf F' := Env5sharp2
  F' cf (fst x) — circular only through prev E:
  sharp2aux prevE is Env5sharp2 (F-1) by def, so a
  fuel-induction with Bf := sharp2 values at
  subcode sizes is the remaining formalization,
  with snd-entry budgets from BudOk/stopSumB
  (loop_31/32) at cf/cg reset inputs);
  (ii) rfind-side Bsup still Env5-valued
  (loop_30/31 D3). Minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; two wrapper EXIT=1 artifacts
  from stderr-as-error conversion of lake warnings
  with full elaboration + 0 errors in log,
  disclosed; final wrapper run EXIT=0 with
  0 errors, 0 sorryAx); axioms standard trio
  printed for new theorems (Env5sharp2_prec_le_
  EnvPrec3', EnvPrec3'_le_EnvPrec,
  Env5sharp2_prec_le_closed, Env5_tpCode_le,
  Env5sharp2_precSatCode_lt_altQ, EBSumOfC_pow2
  transitive); no native_decide added. Sister
  files untouched. Build logs deleted after use.

REMAINING: Env5sharp2_prec_le_EnvPrec3' with
sharp2-own fuel-indexed budgets (subcode sizes,
BudOk budgets at cf/cg reset inputs) composed to
a (codeSize,snd,F) closed form for Env5sharp2
below altQ at K=3d+4 (minimum 6), or a saturation
family with kernel attainments; altCode empty
exact actuals; small-T depth-3 actuals;
linear-clock persistence; general gated family
kernel theorem.

Closures searched: EnvPrec3' cumulated snd=0
repair (kernel D1); sharp2 prec uniformity with
Env5 fuel-indexed budgets (kernel D2);
precSatCode via sharp2 d0=4 (kernel D3);
Env5_tpCode_le (kernel D3). Not searched:
sharp2-own budgets in prec composition (named
term i); general Phi^sharp closed form < altQ
(open); saturation families (none found).
