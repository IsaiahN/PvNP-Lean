# WATSON loop collapse_32 - EnvPrec3 guarded prec uniformity PROVED kernel (fuel-indexed budgets Bf/Bg via Env5 values, fuel-monotone; Psi-v5 prec term <= EnvPrec3 Bf Bg F m by fuel induction via EBprecG_le_sum_at + Psi-v5aux_eq, composed with EnvPrec3_le_EnvPrec + EnvPrec_le_pow2 to <= (m+1)*2^m*(Bf F + Bg F) closed form); precSatCode recomputed through EnvPrec3 (guarded cg budget drops tower as loop_24: total < altQ (4s+2) forall s>=2, d0=2, kernel arithmetic); stopSumB numeric bound PROVED kernel (stopSumB F d c x <= (2d+3)*(sqrt F + 1)^(d+2)); general forall-codes Phi^sharp(K) < altQ NOT closed (Env5sharp2 <= Env5 <= EnvY^(10^(size+4)) majorant still crosses; prec closed form composes through Env5 budgets which tower in visited bound); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: visited-trajectory stratum with
guarded fuel-indexed budgets. The loop_31 EnvPrec2
blockage is repaired not by fuel-uniform budgets
(impossible: Env5sharp2 is fuel-nonmonotone) but by
indexing budgets by remaining fuel and taking them
through Env5, which IS fuel-monotone (Env5_mono):
EnvPrec3's prev recursion at F-1 uses budgets at
fuel F-1, dominated by budgets at F via monotonicity
(EnvPrec3_le_EnvPrec), then banked EnvPrec_le_pow2.

DOMAIN CENSUS (per object, never averaged):
- D1 EnvPrec3 (kernel def): `EnvPrec3 Bf Bg F m`
  with Bf Bg : Nat -> Nat fuel-indexed budgets:
  |0,_ => 0; |F+1,0 => Bf (F+1);
  |F+1,m+1 => (m+2)*(Bf (F+1)+Bg (F+1))
  + EBSumOfC (fun j => EnvPrec3 Bf Bg F j) m.
  Joint (fuel,snd) descent as EnvPrec, budgets at
  current fuel. `EnvPrec3_le_EnvPrec` (kernel):
  fuel-monotone budgets => EnvPrec3 Bf Bg F m
  <= EnvPrec (Bf F) (Bg F) F m (induction on F:
  prevsum termwise IH + EnvPrec_mono_budgets).
- D2 prec uniformity (kernel): `Psi-v5_prec_le_EnvPrec3`:
  hf (forall F' a, Psi-v5 F' cf a <= Bf F') and
  hg (forall F' y <= F'-1, Psi-v5 F' cg y <= Bg F')
  imply Psi-v5 F (prec cf cg) (pair a m)
  <= EnvPrec3 Bf Bg F m (fuel induction:
  snd0 by Psi-v5_prec_snd0_succ + hf; succ by
  Psi-v5_prec_aux + EBprecG_le_sum_at with
  hf' via Psi-v5aux_eq, hg' similarly, prevsum
  termwise IH — mirrors Psi-v4_prec_le_EnvPrec
  loop_25 with fuel-indexed budgets).
  `Psi-v5_prec_le_closed`: <= (m+1)*2^m*(Bf F + Bg F)
  (D1 + EnvPrec_le_pow2 loop_28a).
  Instantiation used below: Bf F' = 6s+1 constant
  (tpCode via Psi-v5_tpCode_eq + Psi-v4_tpCode_le
  <= 2t+1), Bg F' = Env5 F' (precChain 1) (F'-1)
  (sqrt (F'-1)) (via Psi-v5_le_Env5 + snd_sq bound);
  fuel-monotonicity of Bg by Env5_mono.
- D3 precSatCode recompute (kernel):
  `Psi-v5_precSatCode_lt_altQ3`: s>=2 =>
  Psi-v5 (12s+10) (precSatCode s) (pair 0 1)
  < altQ (4s+2). Via D2 at snd=1: EnvPrec3 form
  collapses (EnvPrec at m=1: 2*(Bf+Bg)+Bf);
  Bg bound Env5 (12s+10) (precChain 1) (12s+9)
  (sqrt (12s+9)) <= (16s+18)*2^(2s+4) via
  Env5_prec_le_EnvPrec2 (loop_28a) + EnvPrec2_mono_
  budgets with Env5_query_le_one (kernel: Env5
  query <= 1) + EnvPrec_le_pow2 + sqrt bound
  sqrt(12s+9) <= 2s+3; arithmetic
  2*((16s+18)*2^(2s+4)) + (18s+3) < 3^(4s+2)
  forall s>=2 by le_induction (ratio 8 < 81),
  altQ_ge_pow3. Guarded cg budget drops the tower
  exactly as loop_24's Psi-v4 guard-clamp did,
  now inside EnvPrec3 composition. (Banked
  Psi-v5_precSatCode_lt_altQ loop_27 unchanged.)
- D4 telescope lifting status: BudOk soundness for
  arbitrary cf is loop_31 (Psi-v5aux_le_Env5sharp2aux
  under BudOk, budgets v-k at rfind visited inputs
  via stopIdx_le_of_eval telescope loop_30);
  `stopSumB_le` (kernel, this loop):
  stopSumB F d c x <= (2d+3)*(sqrt F + 1)^(d+2)
  (induction on d: rfind step sum_{k<=s} termwise
  <= (sqrt F + 1) * (sqrt F + (2d+3)*(sqrt F+1)^(d+2))
  folded into (2d+5)*(sqrt F+1)^(d+3) by pow_succ';
  pair/comp/prec by max/mono). Budgets exist with
  this explicit bound; it is super-altQ at clock
  scale and is NOT used for the comparison.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-31. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EnvPrec/EnvPrec2 + EnvPrec_le_pow2 +
  EnvPrec_mono_budgets (loop_25/28a),
  Psi-v4_prec_le_EnvPrec proof pattern (loop_25),
  Psi-v5_prec_snd0_succ/Psi-v5_prec_aux/Psi-v5aux_eq,
  Env5_prec_le_EnvPrec2, Env5_mono, Psi-v5_tpCode_eq,
  Psi-v4_tpCode_le, altQ_ge_pow3, stopSumB/BudOk
  (loop_31), stopIdx telescope (loop_30).
- papers/loop_collapse_23.md.._31.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EnvPrec3 def + Psi-v5_prec_le_EnvPrec3 + closed
  form Psi-v5_prec_le_closed: PROVED kernel (D1/D2).
  precSatCode recompute < altQ forall s>=2 (d0=2):
  PROVED kernel (D3). stopSumB_le numeric bound:
  PROVED kernel (D4).
- Comparison: no saturation family: actuals GAP-side
  on all tested families (banked kernel actuals
  loops_15-31; precSatCode actual-side < altQ by
  loop_24 Psi-v4 <= 18s+3). Bound-form crossing
  under Env5 majorant remains non-saturation.
- General GAP-PERSISTS (Phi^sharp (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining terms: (i) Env5sharp2/Env5 base
  tower in visited bound Bsup (loops_28-31): prec
  closed form D2 composes through Env5 budgets
  Bf/Bg which themselves tower (EnvY^(10^(size+4)))
  at visited/deep inputs — needs subcode-size
  budgets for cf/cg FROM Env5sharp2's own closed
  form (fuel-indexed, guarded-mono Env5sharp2_prec
  <= EnvPrec3 with Bf/Bg = Env5sharp2 values at
  subcode sizes, not Env5 values; blocked at snd=0
  by prevsum term, loop_31 D5 analysis);
  (ii) stopSumB numeric bound D4 is super-altQ at
  clock (budget existence only). Minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  new theorems (Psi-v5_prec_le_EnvPrec3,
  EnvPrec3_le_EnvPrec, Psi-v5_prec_le_closed,
  Env5_query_le_one, Psi-v5_precSatCode_lt_altQ3,
  stopSumB_le); no native_decide. Sister files
  untouched.

REMAINING: Env5sharp2_prec_le_EnvPrec3 with
fuel-indexed Env5sharp2 budgets (guarded prevsum
at snd=0 repair, e.g. EnvPrec3 variant with
prevterm absorbed in Bf slack) composed to a
(codeSize,Snd,F) closed form for Env5sharp2 below
altQ at K=3d+4 (minimum 6), or a saturation family
with kernel attainments; altCode empty exact
actuals; small-T depth-3 actuals; linear-clock
persistence; general gated family kernel theorem.

Closures searched: EnvPrec3 fuel-indexed budgets
(kernel D1); Psi-v5 prec uniformity closed form
(kernel D2); precSatCode recompute d0=2 (kernel D3);
stopSumB numeric bound (kernel D4). Not searched:
Env5sharp2 prec <= EnvPrec3 with sharp2 budgets
(named term i); general Phi^sharp closed form
< altQ (open); saturation families (none found).
