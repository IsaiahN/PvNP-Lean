# WATSON loop collapse_29 - Env5sharp size-aware visited envelope SOUND (kernel: Psi-v5 <= Env5sharp <= Env5 pointwise, tmCost <= Env5sharp); rfind charged by EXACT stopIdx sums at visited inputs (no uniform sqrtF factor), prec via EBprecG_le_sum form with cg budget the banked Env5aux value at (F-1, sqrt(F-1)) from subcode budgets; strict improvement at rfind nesting PROVED kernel (nestedRfind clock family: Env5sharp <= 2(3d+4) < altQ d forall d>=2, vs Env5 >= altQ loop_28 separation; Env5sharp collapses through stopIdx=0 levels to precChain1 at 0 <= 2F); general forall-codes Psi-v5 < altQ at K=3d+4 NOT proved (Env5sharp <= Env5 <= EnvY^(10^(size+4)) closed form still crosses altQ; bound-form crossing families under Env5sharp not decided in general); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: visited-input stratum (structural), not
exponent dial. Env5's uniform (sqrt F + 1) rfind factor
and quadratic visited-bound reset are replaced by
actual stopIdx accounting along the trajectory being
charged: successive rfind levels pay only for visited
inputs actually enumerated (stopIdx cf x F), and prec
cg budgets come from the banked Env5 value at the
reset input (F-1, sqrt(F-1)) — subcode budgets, not a
uniform B.

DOMAIN CENSUS (per object, never averaged):
- D1 Env5sharp def (kernel): `Env5sharpaux prevE F`
  mirrors `Psi-v5aux` clause-by-clause (pair/comp
  identical incl. comp clamp input
  min(out0Val cg x F, F-1)); rfind': exact sum
  `EBSumOfC (fun k => aux cf (pair fst (snd+k)))
  (stopIdx cf x F)` (visited inputs, exact count);
  prec: `(snd x + 1)*(aux cf (fst x) + Env5aux
  (fun c B m => Env5 (F-1) c B m) F d cg (F-1)
  (sqrt (F-1))) + EBSumOfC (fun j => prevE (prec cf cg)
  (pair (fst x) j)) (snd x - 1)` (EBprecG_le_sum form).
  `Env5sharp` by fuel recursion mirroring Psi-v5.
  `Env5sharp_rfind_eq` kernel (codeSize succ form).
- D2 soundness (kernel): `Psi-v5aux_le_Env5sharpaux`
  (hyps: prevS <= prevE pointwise; prevS <= Env5 (F-1)
  envelope — the latter only for the prec cg budget,
  discharged in application by banked `Psi-v5_le_Env5`;
  prec case by `EBprecG_le_sum_at`: cf term by IH at
  fst x, cg term uniform over y <= F-1 by
  `Psi-v5aux_le_Env5aux` + irrel to the Env5aux-form
  Bg value, prevsum termwise by hp; rfind case
  termwise IH at visited inputs, sums identical).
  `Psi-v5_le_Env5sharp` forall c x F (fuel induction);
  `tmCost_le_Env5sharp` (via banked tmCost_le_Psi-v5).
- D3 majorant (kernel): `Env5sharpaux_le_Env5aux` +
  `Env5sharp_le_Env5`: Env5sharp F c x <= Env5 F c x
  (snd x) — prec cf budget via IH + Env5aux_mono to
  (sqrt x, sqrt (sqrt x)) (fst/snd sqrt bounds),
  cg budget EQUAL to Env5's cg term (Env5aux form),
  prevsum via hp + Env5_mono (pair a j <= x);
  rfind via IH termwise + Env5aux_mono to visited
  bound ((sqrt x + snd x + sqrt F + 1)^2, snd x +
  sqrt F) + stopIdx <= sqrt F count.
- D4 nestedRfind strict improvement (kernel):
  `Env5sharp_nestedRfind_le` (Env5sharp F
  (nestedRfind delta (precChain 1)) 0 <= Env5sharp F
  (precChain 1) 0 forall F delta: stopIdx=0 at every
  level by banked nestedRfind_eval_zero +
  stopIdx_of_eval, sum collapses to k=0 term, fuel
  induction on delta); `Env5sharp_precChain1_zero_le`
  (<= 2F: prec clause at snd 0 = 1*(1 + Env5 query
  value 1) + prev term at fuel F-1, so +2 per fuel
  level); `Env5sharp_nestedRfind_clock_lt`:
  Env5sharp (3d+4) (nestedRfind (3d+1) (precChain 1)) 0
  < altQ d forall d >= 2 (explicit d0 = 2; bound
  2(3d+4) < altQ d by le_induction, altQ(d+1) =
  3 altQ d + 1) with clockProd identity = 3d+4.
  Contrast loop_28: Env5 >= altQ on the same family.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-28. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Psi-v5aux/Env5aux defs + Psi-v5aux_le_Env5aux
  proof patterns (loop_27/28), EBprecG_le_sum_at
  (loop_26), Env5aux_eq/irrel + Env5_mono (loop_28a),
  nestedRfind_eval_zero/stopIdx_of_eval/
  Psi-v5_nestedRfind_le_one proof pattern (loop_28),
  stopIdx_le_sqrt_rfind, pair_le_sq_add/
  fst_le_sqrt_of_pair_le/snd_sq_le_pair/pair_mono_local
  (banked pair-bound package).
- papers/loop_collapse_23.md.._28.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch files not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Env5sharp def + soundness Psi-v5 <= Env5sharp and
  tmCost <= Env5sharp forall c x F: PROVED kernel (D2).
  Env5sharp <= Env5 pointwise: PROVED kernel (D3).
  Strict improvement at rfind nesting (nestedRfind
  clock family < altQ forall d>=2 vs Env5 >= altQ):
  PROVED kernel (D4, d0 = 2 explicit).
- Comparison: no saturation family under Env5sharp:
  actuals GAP-side on all tested families (banked
  kernel actuals loops_15-28; nestedRfind actual
  tmCost (K,3) with Psi-v5 <= 1 and now Env5sharp
  <= 2(3d+4) < altQ). Bound-form crossing ALONE under
  the Env5 majorant (D3 + loop_28 closed form
  EnvY^(10^(size+4))) is NOT saturation — the family
  that crossed under Env5 is decided GAP-side under
  Env5sharp by D4.
- General GAP-PERSISTS (Env5sharp (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining term: joint visited bound across
  rfind nesting in Psi-v5/Env5sharp bound form —
  stopIdxs at successive nested levels along one
  charged trajectory must telescope (sum of visited
  counts bounded by fuel descent / output bound,
  binomial-style accounting for nested sums), and
  prec cg budget uniformity (Env5-value Bg at reset
  input, still uniform over cg round inputs) must be
  replaced by subcode-size budgets propagated
  through prec nesting; closing either gives a
  (codeSize, x, K) closed form for Env5sharp below
  altQ d at K=3d+4. Minimum stays 7. Claiming 6 needs
  that joint bound; claiming saturation needs a
  kernel attainment family >= altQ infinitely often —
  none in tested families (kernel actuals). No filler
  claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  new theorems (Psi-v5aux_le_Env5sharpaux,
  Psi-v5_le_Env5sharp, tmCost_le_Env5sharp,
  Env5sharpaux_le_Env5aux, Env5sharp_le_Env5,
  Env5sharp_precChain1_zero_le,
  Env5sharp_nestedRfind_le,
  Env5sharp_nestedRfind_clock_lt; Env5sharp_rfind_eq
  covered transitively); no native_decide. Sister
  files untouched.

REMAINING: joint visited (stopIdx telescope) bound
across rfind nesting for Env5sharp bound form +
subcode-size prec cg budgets, closing
Env5sharp(K) < altQ d forall codes at K=3d+4
(minimum 6) or a saturation family with kernel
attainments; altCode empty exact actuals; small-T
depth-3 actuals; linear-clock persistence; general
gated family kernel theorem.

Closures searched: x-exact stopIdx-exact rfind sums
(kernel D1/D2); prec cg budget via banked Env5aux
value (kernel D2/D3); Env5sharp <= Env5 majorant
(kernel D3); nestedRfind collapse < altQ forall
d>=2 (kernel D4, d0=2). Not searched: stopIdx
telescoping across nesting (named term);
subcode-size prec budgets beyond Env5-value Bg;
Env5sharp bound-form crossing families beyond
nestedRfind (none found; largest known driver
remains precChain1 2^m at snd m, clock-controlled
by size*(x+1) <= K).
