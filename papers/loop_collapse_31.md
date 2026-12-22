# WATSON loop collapse_31 - BudOk budget predicate + Env5sharp2 SOUND (kernel: stopSumB budget exists for every (c,x) via BudOk_of_stopSumB; Psi-v5aux <= Env5sharp2aux under BudOk by telescope-descending budgets v-k at rfind nodes; Psi-v5 <= Env5sharp2 <= Env5 pointwise, tmCost <= Env5sharp2); nested-rfind joint bound carries to sharp2 delta-free ((min(stopIdx,v)+1)*Bsup, nesting free beyond level 1); prec EnvPrec2' composition NOT closed (blocked: Env5sharp2 fuel-nonmonotonicity via comp clamp — EnvPrec2 needs fuel-uniform budgets, sharp2 prev budgets are fuel-indexed stopSumB); general forall-codes Psi-v5 < altQ at K=3d+4 NOT proved (closed form via Env5 majorant still crosses altQ bound-form; Bsup Env5-tower in visited bound remains); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: visited-trajectory stratum
(structural): the telescope accounting of loop_30 is
lifted from nestedRfind chains to arbitrary cf via
an explicit budget predicate BudOk closed under
constructors, with Env5sharp2 charging rfind sums
only to min(stopIdx, v) and descending budgets v-k
along visited inputs.

DOMAIN CENSUS (per object, never averaged):
- D1 BudOk/stopSumB (kernel defs + admissibility):
  `BudOk F d c x v` by recursion on bound d: leaves
  True; pair: both subcalls at (x,v); comp: cg at
  (x,v), cf at clamped input (min(out0Val,F-1),v);
  prec: cf at (fst x, v) only (cg budget-free via
  Env5 value, prev via pointwise hp — no BudOk
  needed there); rfind': stopIdx cf x F <= v and
  forall k <= stopIdx, BudOk cf (visited k) (v-k)
  (telescope accounting, loop_30). `stopSumB F d c x`
  (kernel def): recursive sum-form budget
  (rfind: stopIdx + sum_k (k + stopSumB(cf,visited
  k)) >= true max stopIdx-sum along trajectories).
  `BudOk_of_stopSumB` (kernel): stopSumB <= v =>
  BudOk v (induction on d; rfind visited via
  le_EBSumOfC term bound + omega). Every (c,x)
  admits budget stopSumB (F) (codeSize c) c x.
- D2 Env5sharp2 soundness (kernel): `Env5sharp2aux`
  (rfind sum to min(stopIdx,v), subcall budgets
  v-k; prec as loop_29 with Env5aux-form Bg; prevE
  x-only pointwise). `Psi-v5aux_le_Env5sharp2aux`
  (kernel): under hp (prevS <= prevE pointwise),
  hp5 (prevS <= Env5 (F-1) envelope, only for prec
  cg budget), BudOk F d c x v: Psi-v5aux <= sharp2aux
  (prec by EBprecG_le_sum_at: cf IH at fst x under
  BudOk prec clause, cg uniform bound via banked
  Psi-v5aux_le_Env5aux + irrel to Env5aux-form Bg,
  prevsum by hp; rfind: min = stopIdx by BudOk
  clause 1, termwise IH at budgets v-k by clause 2).
  `Psi-v5_le_Env5sharp2` (fuel induction; budget =
  stopSumB at fuel F+1, BudOk_of_stopSumB);
  `tmCost_le_Env5sharp2` (banked tmCost_le_Psi-v5).
- D3 majorant (kernel): `Env5sharp2aux_le_Env5aux`
  (induction on d forall v: rfind sum to
  min(stopIdx,v) <= sum to stopIdx <= (sqrt F +1)*
  Env5 cf at visited bound via mono + stopIdx<=sqrt F;
  prec/comp/pair as loop_29 D3) +
  `Env5sharp2_le_Env5`: Env5sharp2 F c x <= Env5 F c x
  (snd x) forall c x F.
- D4 nested bound at sharp2 (kernel):
  `Env5sharp2aux_nestedRfind_le` (+hp):
  Env5sharp2aux (nestedRfind delta cf) x v
  <= (min(stopIdx cf x F, v) + 1) * Bsup(x) for ALL
  delta (level 1 exact min-sum; levels >=2 collapse
  via stopIdx_nestedRfind_eq_zero loop_30);
  `Env5sharp2_nestedRfind_le_gen` fuel form with
  v = stopSumB. Consistent with loop_29/30:
  precChain1 family <= 2F < altQ (d>=2).
- D5 prec EnvPrec2' composition: NOT closed.
  EnvPrec2 (loop_28a (m+1)2^m form) needs
  fuel-uniform budgets Bf/Bg (EnvPrec prev recursion
  at F-1 with same budgets); Env5sharp2 budgets are
  fuel-indexed stopSumB and Env5sharp2 is not
  fuel-monotone (comp clamp min(out0Val,F-1),
  loop_27 D2 refutation at Psi-v5 level), so the
  guarded-mono repair would need EnvPrec2' with
  max-prefix fuel envelope and a guarded
  Env5sharp2_prec_le lemma — not formalized here.
  Prec budgets remain loop_29's Env5-value Bg.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-30. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: stopIdx telescope + nested collapse
  (loop_30), Env5sharpaux/Env5sharp + prec/rfind
  proof patterns (loop_29), EBprecG_le_sum_at,
  Psi-v5aux_le_Env5aux, Env5aux_eq/irrel/mono,
  EBSumOfC_le/le_EBSumOfC, pair bound package.
- papers/loop_collapse_23.md.._30.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- BudOk def + closure under constructors (pair/
  comp/prec/rfind clauses as defined; admissibility
  BudOk_of_stopSumB): PROVED kernel (D1).
  Env5sharp2 soundness under BudOk + Psi-v5 <=
  Env5sharp2 <= Env5 + tmCost <= Env5sharp2:
  PROVED kernel (D2/D3). Nested delta-free bound
  at sharp2: PROVED kernel (D4).
- Comparison: no saturation family: actuals GAP-side
  on all tested families (banked kernel actuals
  loops_15-30; nestedRfind actual (K,3), Env5sharp
  <= 2(3d+4) < altQ d>=2 loop_29, sharp2 inherits
  via D3/D4). Bound-form crossing under Env5
  majorant remains non-saturation.
- General GAP-PERSISTS (Env5sharp2 (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining terms: (i) Bsup still Env5-tower
  in visited bound (EnvY base, loops_28-29) —
  telescope/BudOk removes nesting factors, not the
  cf-base Env5 value; (ii) prec EnvPrec2'
  composition with fuel-indexed budgets (D5):
  needs guarded fuel-mono form of EnvPrec2
  (max-prefix envelope) for Env5sharp2 prec nodes,
  giving subcode-size budgets through prec nesting
  with exponent linear in prec depth. Minimum
  stays 7. No filler claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  new theorems (BudOk_of_stopSumB,
  Psi-v5aux_le_Env5sharp2aux, Psi-v5_le_Env5sharp2,
  tmCost_le_Env5sharp2, Env5sharp2aux_le_Env5aux,
  Env5sharp2_le_Env5, Env5sharp2aux_nestedRfind_le,
  Env5sharp2_nestedRfind_le_gen; BudOk/stopSumB/
  Env5sharp2aux/Env5sharp2 defs kernel-checked);
  no native_decide. Sister files untouched.

REMAINING: EnvPrec2' guarded composition for
Env5sharp2 prec (fuel-indexed budgets, max-prefix
envelope) + sharp2-base closed form replacing
Env5-tower Bsup (subcode-size budgets through prec
nesting), closing Psi-v5(K) < altQ d forall codes
at K=3d+4 (minimum 6) or a saturation family with
kernel attainments; altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence;
general gated family kernel theorem.

Closures searched: BudOk predicate + stopSumB
admissibility (kernel D1); Env5sharp2 soundness
under BudOk (kernel D2); Env5 majorant (kernel D3);
nested delta-free bound at sharp2 (kernel D4).
Not searched: EnvPrec2' guarded prec composition
(blocked D5, named term ii); stopSumB numeric bound
(not needed for soundness; budget exists but no
closed-form bound on stopSumB itself claimed);
general closed form Phi^sharp2(K) < altQ (open).
