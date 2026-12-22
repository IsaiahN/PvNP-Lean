# WATSON loop collapse_23 - Psi-v3 vs altQ comparison finished: comp clamp kills satCode crossing (kernel Psi-v3 satCode < altQ forall s>=2), but prec cg round at snd>=1 resurrects bound-form crossing (kernel Psi-v3 >= altQ (4s+2) on precSatCode forall s>=2) while actual tmCost there is (K,0) (kernel guard fail); straight/rfindNest/precChain sharpness kernel; bound-form crossing alone = UNKNOWN, exact term = unclamped EBprec cg round + prev-per-level sum; minimum stays 7

CONTEXT: loop_22 (4abcfa4f) banked Psi-v3 defs + direct
soundness `eval_empty_le_Psi-v3`/`tmCost_le_Psi-v3` (comp cf
at `min (out0Val cg x F) (F-1)`, prec = EBprec per-level
linear, rfind' = EBT2 stopIdx sum), comparison NOT claimed.
This loop decides Psi-v3 (Phi^v3) vs `altQ d = (5*3^d-1)/2`
at `K = 3d+4` per constructor. Calibration actuals banked:
satCode actual 0 (loop_19), precChain-nested < altQ forall
d>=2 (loop_16), depth-3 < altQ forall T>=512 (loop_15).
Merge note: a concurrent loop_collapse_22-continued append
to the same file landed during this loop; both sections are
banked here (duplicate straight lemmas renamed `_22`),
errors in both fixed, whole file EXIT=0 below.

DOMAIN CENSUS (per object, never averaged):
- D1 comp (clamped, crossing DEAD on satCode): their
  `Psi-v3_satCode_lt_altQ` (kernel): Psi-v3 (6s+7)
  (satCode s) 0 < altQ (2s+1) forall s>=2. Clamp
  min(tpVal(3s), 6s+6) = 6s+6 (kernel tower lower bound),
  snd (6s+6) <= s+3 (kernel: snd^2 <= input + sqrt bound),
  precChain1 <= 3*2^(s+3)-2 (D2), tpCode straight <= 6s+1;
  arithmetic 6s+1+(3*2^(s+3)-2) < 3^(2s+1) <= altQ.
  The loop_19/21 unclamped-comp crossing does not survive
  the clamp on this family.
- D2 precChain1 closed form (kernel): their
  `Psi-v3_precChain1_le`: Psi-v3 F (precChain 1) (pair a m)
  <= 3*2^m - 2 forall F a m (EBprec query unfold: 2m+1 unit
  terms + prev sum, exact cancellation
  sum_{j<m}(3*2^j-2) = 3*(2^m-1)-2m; fuel induction).
  precChain-nested (kernel): `Psi-v3_precChain_nest_le`
  <= 2*3^d-1 forall F d, hence < altQ at its clock
  forall d>=2 (`Psi-v3_precChain_nest_lt_altQ`), matching
  the loop_16 actuals side. `Psi-v3_precChain_zero_le`
  (kernel, this loop): at input 0, <= 1 forall d F.
- D3 prec cg driver (crossing RESURRECTED, kernel):
  `precSatCode s = .prec (tpCode (3s)) (precChain 1)` at
  x = pair 0 1, clock 12s+10 = 3(4s+2)+4 (kernel
  clockProd_precSatCode). EBprec snd=1 cg term charges
  cg at `pair 0 (pair 0 i0)`, i0 = out0Val prec (pair 0 0)
  = tpVal(3s) (kernel `precSatCode_eval_pair00`:
  snd=0 prec = cf tpCode eval). precChain1 lower bound
  m+1 <= Psi-v3 (precChain 1) at m = pair 0 tpVal(3s)
  (kernel `Psi-v3_precChain1_ge`, EBprec_query_ge), and
  pair 0 tpVal >= tpVal >= 2^(2^(3s-1)) >= altQ(4s+2)
  (kernel pow chain). Hence `Psi-v3_precSatCode_ge`:
  altQ (4s+2) <= Psi-v3 (12s+10) (precSatCode s) (pair 0 1)
  forall s>=2, and `Psi-v3_not_lt_altQ_all`: the all-codes
  bound Psi-v3 (3d+4) c x < altQ d is FALSE (d0 instance
  d=10). Driver exactly: prec levels snd>=1, cg round at
  unclamped tower i0 (comp clamp does not reach inside
  EBprec's cg term), one cf copy per level is enough
  (linear snd term, loop_21 shape).
- D4 rfind' / straight (kernel, this loop): rfind' term
  unchanged (EBT2 stopIdx sum, `Psi-v3_rfind_eq`,
  stopIdx <= sqrt F banked loop_12/15);
  `Psi-v3_rfindNest_le`: Psi-v3 F (rfindNest k) x <= 1
  forall F k x. `Psi-v3_straight_le`: straightB c =>
  Psi-v3 F c x <= codeSize c; `prod_straight_Psi-v3`:
  <= altQ d at clockProd = 3d+4 forall d>=1 (straight
  codes GAP-side at every d, as loops 20/21).
- D5 actuals on crossing families (kernel): precSatCode
  actual tmCost = (K,0) forall s>=2
  (`precSatCode_tmCost_zero`: snd=1 cg input
  pair 0 (pair 0 tpVal) > K-1 fails cg guard, prec eval
  none; the Psi-v3 charge there is pure bound-form
  inflation at a guard-failing visited input, relocated
  from comp (loop_19) to prec-cg). satCode actual 0
  (loop_19); precChain-nested actual < altQ forall d>=2
  (loop_16); depth-3 actual < altQ forall T>=512
  (loop_15); straight <= altQ (D4). No family attains
  >= altQ in actual empty tmCost at product clock.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-22. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Psi-v3 defs/eqs/soundness (loop_22),
  EBprec/EBsharp (loop_21), Psi-v2/U (loop_19/20),
  tpCode/tpVal/satCode (loop_19), precChain (loop_13/14),
  altQ_formula (loop_03), EBT2/stopIdx (loops_12/14/15).
- papers/loop_collapse_19.md, _20.md, _21.md, _22.md.
- ClockFreePhiShadow read-only (not needed this loop);
  SquaredBoundShadow untouched (its room live).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- GAP-PERSISTS for Psi-v3 ((Psi-v3 bound < altQ forall
  d>=d0, kernel): FALSE as a bound - REFUTED kernel D3
  (precSatCode, d=4s+2>=10, all s>=2). The comp clamp
  alone does not restore it: crossing driver moved to
  the prec cg round at snd>=1.
- Saturation (kernel attainment family >= altQ infinitely
  often in ACTUAL tmCost): REFUTED on every crossing
  family by kernel actuals (D5: precSatCode (K,0),
  satCode (K,0), nest/straight GAP-side). No attainment
  family known.
- OVERALL: bound-form crossing alone = UNKNOWN. Exact
  remaining term: EBprec's cg round
  `U cg (pair a (pair m (out0Val prec (pair a m) (F-1))))`
  at snd>=1 levels charges cg at unclamped, guard-failing
  pair inputs (tower i0), plus the prev-per-level sum at
  unbounded snd in cf positions. Named next lemma:
  guard-clamped prec-cg variant (clamp cg round input
  at F-1 like the comp clamp, direct tmCost soundness
  not via EBT3 - loop_18 obstruction) and its
  precSatCode/straight comparison. Minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
- Build: `lake env lean BothCollapseShadow.lean` (in
  lean/, serialized, sister processes cleared first;
  SlotIIAtom.olean rebuilt serialized after concurrent
  deletion, artifact only) EXIT=0, 0 sorryAx. New/merged
  theorems kernel standard trio (Psi-v3_straight_le,
  prod_straight_Psi-v3, Psi-v3_rfindNest_le,
  Psi-v3_precChain_zero_le, Psi-v3_precChain1_ge,
  Psi-v3_precSatCode_ge, Psi-v3_precSatCode_saturation,
  Psi-v3_not_lt_altQ_all, precSatCode_tmCost_zero,
  Psi-v3_precChain1_le, Psi-v3_precChain_nest_le/_lt_altQ,
  Psi-v3_satCode_lt_altQ/_lt); disclosed native_decide:
  Psi-v3_comp_witness_val (EBT3=24, Psi-v3=4 loop_18
  instance, concurrent append). Sister files untouched.

REMAINING: guard-clamped prec-cg variant + direct
soundness and comparison (named above); successful-
trajectory saturation candidates passing guards at every
prec level (none found; tower families guard-fail at
comp or prec-cg); altCode empty-oracle exact actuals;
small-T depth-3 exact actuals; even-d Psi-v3 crossing
parity (precSatCode gives d=4s+2; satCode-closed odd
family now < altQ); general gated family kernel theorem;
linear-clock persistence.

Closures searched: Psi-v3 closed forms per constructor
(comp clamp satCode < altQ kernel; precChain1 3*2^m-2
kernel; precChain-nest < altQ kernel; straight/rfindNest/
precChain-0 kernel); Psi-v3 bound-form < altQ all codes
(REFUTED kernel via precSatCode prec-cg tower driver);
actual saturation on crossing families (REFUTED kernel:
precSatCode (K,0), satCode (K,0), nest/straight GAP-side).
Not searched: guard-clamped prec-cg variant (named term).
