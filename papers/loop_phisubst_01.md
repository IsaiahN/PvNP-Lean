# WATSON loop phisubst_01 - Phi substitutions: squared closed components cross at actual reps (unconditional, precTower 4 and erank/rankR thresholds); Phi min-form squared crossing banked at ks m^2+m+10/+9 but actual reps are m^2+2m+10/+9 (PhiRec-at-rep input named, not banked at reps); product closed components and K-bound form cross altQ for all d>=1 (unconditional), sharp form crosses at odd d>=5 conditional on banked altQ_PhiSharp_cross_odd; actuals gap-side on every named family; minimum 7 conditional on the cited product inputs (6 iff both gaps, conditional)

QUESTION: from the banked Phi closed forms, compute Phi at the
squared clocks (sq1 `(s+x+1)^2`, representation `s+x+1 = k`;
sq0 `(s+x)^2`, representation `s+x = k`, fuel `F = k*k`) against
the gadget values `M(M+1)/2+1` (sq1, `k = M+2`) and
`(M-1)M/2+1` (sq0, `k = M+2`), and at the product clock
(`F = K = 3d+4`, representation `size*(x+1) = K`) against
`altQ d = (5*3^d-1)/2`: GAP-PERSISTS (bound below gadget/altQ
for all large parameters, explicit thresholds) or crossing
(bound-form crossing recorded at named parameters, actuals
decide saturation). Then the minimum covering consequence
(6 vs 7) per outcome combination, conditional on the cited
Phi inputs. File: `lean/PhiSubstShadow.lean` (import
SlotIIAtom only; sister files read-only, closed-form
definitions replayed locally as `phiPsiC`/`bndC`).

DOMAIN CENSUS (per object, never averaged):
- D0 gadget arithmetic (KERNEL, new): `gadgetSq1 k =
  (k-2)(k-1)/2+1`, `gadgetSq0 k = (k-3)(k-2)/2+1` (local defs).
  `gadgetSq1_eq_of : gadgetSq1 (M+2) = M(M+1)/2+1`,
  `gadgetSq0_eq_of : gadgetSq0 (M+2) = (M-1)M/2+1` (M>=1), the
  banked `gadget2b_family_sq1`/`gadget2b_family_sq0` values
  (SquaredBoundShadow, oracle attains). `gadgetSq1_le_sq`
  (k>=2), `gadgetSq0_le_sq` (k>=3): gadget <= k*k.
  `lt_gadgetSq1` (k>=5), `lt_gadgetSq0` (k>=6): k < gadget.
  `sqrt_mul_self_eqC : Nat.sqrt (k*k) = k` (replay of banked
  `sqrt_mul_self_eq`).
- D1 squared Psi component per depth (KERNEL, new):
  `phiPsiC_sq_eq : phiPsiC (k*k) c x = codeSize c *
  (k+3)^(erankC c) * fFacC (k*k) c x`.
  Crossing side: `phiPsiC_sq_gt_gadgetSq1_of_erank_ge_two`:
  at a representation (x <= k*k), erankC c >= 2 forces
  gadgetSq1 k < phiPsiC for every k >= 2 (component >=
  (k+3)^2 > k*k >= gadget; uses `one_le_fFacC` at reps).
  Gap side, explicit k0: `phiPsiC_sq_lt_gadgetSq1_of_erank_eq_zero`:
  erankC c = 0 and codeSize c <= S force phiPsiC < gadgetSq1 k
  for all k >= 2*S+10 (component <= S*(k+3)).
  erankC c = 1 is size/fFac dependent (component between
  size*(k+3)*1 and size*(k+3)^2 at reps); no uniform verdict,
  none claimed.
- D2 squared Bnd component per ranks (KERNEL, new):
  `bndC_sq_eq : bndC c (k*k) = codeSize c * (k+1)^(rankRC c) *
  (sqrt k + 2)^(rankPC c)`.
  Gap side: `bndC_sq_lt_gadgetSq1_of_ranks_zero`: rankRC =
  rankPC = 0 gives bndC = codeSize <= k < gadgetSq1 k at sq1
  reps, k >= 5.
  Crossing side: `gadgetSq1_lt_bndC_sq_of_rankR_ge_two`:
  rankRC c >= 2 forces gadgetSq1 k < bndC for every k >= 2.
- D3 squared family crossings, closed components (KERNEL, new,
  condensed replays): `gadget_lt_phiPsiC_precTower4_sq` and
  `gadget_lt_bndC_precTower4_sq`: for EVERY k (no range
  restriction) and every m, both closed components at
  (precTower 4, pair m m) exceed gadgetSq1 k and gadgetSq0 k
  (replays of the hPsi/hBnd parts of banked
  `sq_cross_precTower4`; erank = 3, size = 9, rankR = 0,
  rankP = 4, fFac = m+1).
  `gadgetSq1_lt_phiPsiC_rfindNest_sq` /
  `gadgetSq1_lt_bndC_rfindNest_sq`: both components cross
  gadgetSq1 (t+3) on rfindNest (t+1) at fuel (t+3)^2, t >= 2
  (replays of banked `psi_rfindNest_sq_cross` /
  `bnd_rfindNest_sq_cross`).
- D4 representation correction (KERNEL, new): `pair_self_eq :
  Nat.pair m m = m*m + 2*m`, hence `precTower4_sq1_rep :
  codeSize (precTower 4) + pair m m + 1 = m*m + 2*m + 10` and
  `precTower4_sq0_rep : codeSize (precTower 4) + pair m m =
  m*m + 2*m + 9`. The banked `sq_cross_precTower4` range is
  `m*m+m+9 <= k <= m*m+m+10`, and banked `sq1_cross`/`sq0_cross`
  are at k = m*m+m+10 / m*m+m+9. Those ks are NOT the sq1/sq0
  representations of (precTower 4, pair m m) (off by m).
  Recorded as a discrepancy in the banked comments (which call
  m*m+m+10 / +9 the representations), not smoothed over: the
  banked crossing does not literally refute SqGap at the
  representation. What is banked at reps unconditionally is
  the closed-component crossing (D3); the PhiRec component at
  reps is the named missing input.
- D5 squared Phi (min-form) verdicts (CONDITIONAL on cited
  inputs): definitions `SqGap1 Phi := forall k c x, 5 <= k ->
  codeSize c + x + 1 = k -> Phi (k*k) c x < gadgetSq1 k` and
  `SqGap0` analogously (k >= 6).
  (a) Crossing at banked ks: `sq_cross_banked_of_input`
  restates the banked `sq1_cross`/`sq0_cross` shapes
  (input named `hSqCrossBanked`).
  (b) Crossing at ACTUAL reps: `not_sqGap_of_cross_rep`:
  conditional on `hPhiRecCrossRep` (the PhiRec-component
  statement at k = m*m+2*m+10 sq1 / m*m+2*m+9 sq0, m >= 4;
  NOT banked at reps, banked only in the D4 range), then
  `not SqGap1 Phi` and `not SqGap0 Phi`. This input is not
  assumed anywhere else; D3 shows the other two components
  already cross at reps, so only the PhiRec component at reps
  is open in this fragment.
  (c) Gap on subfamilies, conditional on banked straight-le
  (`PhiRec_straight_le` composed with `Phi_le_PhiRec`) and
  nest-le (`Phi_rfindNest_le`, `Phi_precChain_zero_le`)
  shapes: `sq1_straight_gap_of_le_size` (k >= 5, strict),
  `sq0_straight_gap_of_le_size` (k >= 6, strict),
  `sq1_rfindNest_gap_of_le_one` (k = t+2, t >= 3),
  `sq0_rfindNest_gap_of_le_one` (k = t+1, t >= 5),
  `sq1_precChain_zero_gap_of_le_one` (k = 2d+2, d >= 2).
  So on straight/rfindNest/precChain families the min-form
  stays below the gadgets at every representation (PhiRec
  rescue), while the closed components cross (D2/D3).
- D6 squared actuals (saturation check): at the banked ks the
  actuals are 0 (banked `sq_cross_precTower4` second
  component `tmCost (fun _ => false) (k*k) (precTower 4)
  (pair m m) = (k*k, 0)`); conditional form here:
  `sq_actual_zero_lt_gadget_of_input`. Bound-form crossing
  there is guard-failure inflation, not saturation.
  Finite SqSpectra witnesses (banked `sqw_k8`..`sqw_k16`,
  `sqw_k13_s12`, `sqw_k14_s13`): empty query counts
  8, 8, 21, 29, 37, 35 (43 at s=12), 44 (52 at s=13), 49, 72
  at k = 8..16, all strictly below gadgetSq1 k =
  22, 29, 37, 46, 56, 67, 79, 92, 106
  (`sqw_vals_lt_gadgetSq1`, KERNEL numeric; linkage shape
  `sqw_k16_gap_of_witness`). SqSpectra has no precTower-4
  witness; saturation at the crossing ks is decided by the
  banked tmCost component above, not by SqSpectra.
- D7 product closed components (KERNEL, new, condensed
  replays): `altQP_lt_phiPsiC_rfindNest_prod` and
  `altQP_lt_bndC_rfindNest_prod`: both closed components
  exceed altQP d on rfindNest (3d+3) at fuel 3d+4 for all
  d >= 1 (replays of banked `psi_rfindNest_prod_cross` /
  `bnd_rfindNest_prod_cross`; erank = 3d+2, rankR = 3d+3,
  size = 3d+4).
- D8 product K-bound form (KERNEL, new): `kBoundForm` is the
  RHS form of banked `ΨU3m2m_Kbound` (itself from banked
  `ΨU3m2_le_phi3form_aux` COMPLETE + `ΨU3m2m_le_phi3form` +
  `ΨU3m2m` wrapper). `altQP_lt_kBoundForm_prod`: altQP d <
  kBoundForm (3d+4) for all d >= 1 (replay of the numeric
  content of banked `altQ_lt_Phi3m2_bound`):
  altQP d < 3^(3d+1) <= 10^(2*(3d+5)+1) <= kBoundForm (3d+4).
  So the ΨU3m2m upper form cannot witness ProdGap for any d0.
- D9 product Phi verdicts (CONDITIONAL on cited inputs):
  `ProdGap Phi := forall d c x, 1 <= d -> codeSize c *
  (x+1) = 3d+4 -> Phi (3d+4) c x < altQP d`.
  (a) Crossing at d = 7: `not_prodGap_of_cross_d7`,
  conditional on banked `prod_cross_d7_Phi` shape
  (altQ 7 < Phi 25 crossCode 0); representation exact
  (`crossCodeC_prod_rep_d7`, size 25, input 0).
  (b) Crossing at odd d >= 5: `not_prodGap_of_cross_odd`,
  conditional on banked `altQ_PhiSharp_cross_odd` shape
  (Ψv2 on satCode s, s >= 2, d = 2s+1; representation
  `satCodeC_prod_rep`). Hence no d0 for ProdGap of the sharp
  bound function.
  (c) Gap on subfamilies, conditional on banked shapes:
  `prod_straight_gap_of_le_size` (strict, d >= 2; banked
  `prod_straight_persistence`/`prod_straight_Ψv2` give the
  non-strict form at d = 1 as well),
  `prod_rfindNest_gap_of_le_one` (all d >= 1, conditional on
  `Phi_rfindNest_le`/`Ψv2_rfindNest_le` shape; closed
  components cross on the same family, D7).
- D10 product actuals (generalization check): precChain-nested
  actuals stay below altQ: conditional form
  `prod_precChain_nest_lt_altQP_of_le` on the banked
  `ΨU3m2_precChain_nest_le` shape (`<= 2*3^d-1 < altQP d` for
  all d; banked `tmCost_precChain_nest_lt_altQ` /
  `ΨU3m2_precChain_nest_lt_altQ` give the d >= 2 actual form
  at the nested clock value). satCode actuals are 0
  (banked `satCode_tmCost_zero`; conditional form
  `prod_satCode_actual_zero_lt_altQP`), crossCode actual at
  d = 7 is 0 (banked `prod_cross_d7_tmCost`; conditional form
  `prod_cross_d7_actual_zero_lt_altQP`), finite witnesses
  `prodw_d1` = 5 < 7 and `prodw_d2` = 17 < 22 are gap-side
  (`prodw_vals_lt_altQP`); `prodw_d0` = 2 = altQP 0 is the
  d = 0 boundary, outside the d >= 1 predicate.
  Extending the actual-side argument to ALL codes via a Phi
  closed form is impossible: D7/D8 cross altQP for all
  d >= 1 unconditionally and D9(b) crosses at odd d >= 5
  conditional on the banked sharp input. The remaining
  all-codes product lemma is the cf-once EBsharp term named
  in loop_collapse_20, not a substitution of these forms.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_20. TRIANGULATED.
Application here: the closed forms are worse instruments
returning a bound; substitution arithmetic (D0-D3, D7-D8)
shows exactly which components cross and at which named
parameters, and the remaining fragments (D5(b)
`hPhiRecCrossRep`, D9 inputs, cf-once term in D10) are
unreachable-at-budget terms already in the closure, named
lemma by lemma, not new atoms.

WORLD (secondary, only sources actually opened this loop):
- `lean/ClockFreePhiShadow.lean` slices 1-6 (read-only):
  Phi/PhiPsi/Bnd defs and `Phi_le_PhiRec`, `psi_bound`,
  `sq_cross_precTower4`, `sq1_cross`, `sq0_cross`,
  `psi_rfindNest_sq_cross`, `bnd_rfindNest_sq_cross`,
  `prod_cross_d7`, `sq1_straight_persistence`,
  `sq0_straight_persistence`, `prod_straight_persistence`,
  `Phi_rfindNest_le`, `Phi_precChain_zero_le`,
  `psi_rfindNest_prod_cross`, `bnd_rfindNest_prod_cross`.
- `lean/BothCollapseShadow.lean` (read-only):
  `altQ_eq`, `ΨU3m2_le_phi3form_aux`, `ΨU3m2m_Kbound`,
  `altQ_lt_Phi3m2_bound`, `ΨU3m2_precChain_nest_le`,
  `ΨU3m2_precChain_nest_lt_altQ`, `EBT3_le_Ψv2`,
  `Ψv2_saturation`, `altQ_Φsharp_cross_odd`,
  `satCode_tmCost_zero`, `Ψv2_straight_le`,
  `Ψv2_rfindNest_le`, `Ψv2_precChain_zero_le`.
- `lean/SquaredBoundShadow.lean` (read-only):
  `gadget2b_family_sq1`, `gadget2b_family_sq0`.
- `lean/SqSpectraShadow.lean` (read-only): `sqw_k8`..`sqw_k16`,
  `sqw_k13_s12`, `sqw_k14_s13`, `prodw_d1`, `prodw_d2`.
- Papers: `loop_clockfreephi_06.md`, `loop_collapse_20.md`,
  `loop_sqbound_01.md`, `loop_sqbound_02.md` (minimum context).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT TABLE (conditionality labels exact; "KERNEL" = proved
in PhiSubstShadow.lean from local defs only):
- sq1, Psi component: CROSSING for erank >= 2 (all k >= 2,
  KERNEL D1); CROSSING on precTower 4 at pair m m for every k
  (KERNEL D3); GAP-PERSISTS for erank = 0, size <= S, all
  k >= 2S+10 (KERNEL D1, explicit k0 = 2S+10); erank = 1 open.
- sq1, Bnd component: CROSSING for rankR >= 2 (all k >= 2,
  KERNEL D2); GAP-PERSISTS for rankR = rankP = 0, k >= 5
  (KERNEL D2).
- sq1, Phi (min): CROSSING at banked k = m*m+m+10, m >= 4
  (CONDITIONAL on `sq1_cross` shape, D5(a)); CROSSING at
  actual reps k = m*m+2*m+10 (CONDITIONAL on
  `hPhiRecCrossRep`, D5(b), PhiRec component at reps not
  banked); GAP-PERSISTS on straight (k >= 5), rfindNest
  (t >= 3), precChain-at-0 (d >= 2) subfamilies
  (CONDITIONAL on banked straight-le/nest-le shapes, D5(c)).
  Actuals at banked ks: 0, saturation refuted (CONDITIONAL
  on banked tmCost shape, D6); SqSpectra finite witnesses
  k=8..16 gap-side (KERNEL numeric D6).
- sq0: same verdicts with gadgetSq0, thresholds k >= 6
  (straight), banked k = m*m+m+9, actual reps
  k = m*m+2*m+9, rfindNest k = t+1 t >= 5 (D5, CONDITIONAL
  labels as above; closed components KERNEL D3).
- product, Psi/Bnd components: CROSSING on rfindNest (3d+3)
  for all d >= 1 (KERNEL D7).
- product, ΨU3m2m K-bound form: CROSSING for all d >= 1
  (KERNEL D8; replay of `altQ_lt_Phi3m2_bound` numeric half).
- product, Phi/Ψv2 (min/sharp): CROSSING at d = 7
  (CONDITIONAL on `prod_cross_d7_Phi` shape, D9(a)) and at
  odd d >= 5 (CONDITIONAL on `altQ_PhiSharp_cross_odd`
  shape, D9(b)); no d0 for ProdGap of those bound functions.
  GAP-PERSISTS only on straight (d >= 2 strict) and
  rfindNest (all d >= 1) subfamilies (CONDITIONAL on banked
  shapes, D9(c)).
- product actuals: GAP-SIDE on precChain-nested (all d in the
  ΨU3m2 conditional form; banked actual d >= 2), satCode 0,
  crossCode-at-7 0, prodw d=1,2 (D10). All-codes extension
  via Phi closed forms: REFUTED (D7+D8 unconditional, D9(b)
  conditional).
- MINIMUM (section D of the Lean file, `minCoverOf`):
  both gaps (SqGap1 and SqGap0 for the squared Phi, ProdGap
  for the product bound) give 6 (`minCoverOf_eq_six_of_gaps`,
  CONDITIONAL); squared crossing at reps gives 7 for any
  product verdict (`minCoverOf_eq_seven_of_sq_cross_rep`,
  CONDITIONAL on `hPhiRecCrossRep`);
  product d=7 crossing gives 7 for any squared verdict
  (`minCoverOf_eq_seven_of_prod_cross_d7`, CONDITIONAL on
  `prod_cross_d7_Phi` shape);
  product odd crossing gives 7 (`minCoverOf_eq_seven_of_prod_cross_odd`,
  CONDITIONAL on `altQ_PhiSharp_cross_odd` shape).
  With the banked product inputs alone, the minimum is 7
  conditional on those cited shapes; the squared route to 7
  additionally needs `hPhiRecCrossRep` at actual reps (D4/D5).
  The 6 branch is exactly the conjunction of the two
  GAP-PERSISTS predicates (`minCoverOf_cases`).

Build: `lake env lean PhiSubstShadow.lean` EXIT=0, serialized
(waited until no sister lean/lake processes ran before each
build), 0 sorryAx. `#print axioms` on the headline theorems
(`gadget_lt_phiPsiC_precTower4_sq`, `gadget_lt_bndC_precTower4_sq`,
`altQP_lt_phiPsiC_rfindNest_prod`, `altQP_lt_bndC_rfindNest_prod`,
`altQP_lt_kBoundForm_prod`, `phiPsiC_sq_gt_gadgetSq1_of_erank_ge_two`,
`phiPsiC_sq_lt_gadgetSq1_of_erank_eq_zero`, `not_sqGap_of_cross_rep`,
`not_prodGap_of_cross_odd`, `not_prodGap_of_cross_d7`,
`minCoverOf_eq_six_of_gaps`, `minCoverOf_eq_seven_of_sq_cross_rep`,
`minCoverOf_eq_seven_of_prod_cross_odd`): standard trio
[propext, Classical.choice, Quot.sound];
`sqw_vals_lt_gadgetSq1`: no axioms. No native_decide, no
native chunks (kernel decide only on closed gadget/witness
numerics). Warnings are deprecation/linter notices only.
No filler claim, no P=NP/PNEQNP claim, no circuit lower bound.

REMAINING: PhiRec component at actual squared reps
(`hPhiRecCrossRep`, k = m*m+2*m+10/+9; banked range is
m*m+m+9..m*m+m+10, D4); erank = 1 Psi threshold per
size/fFac; cf-once EBsharp variant + size accounting for the
all-codes product lemma (loop_collapse_20); altCode
empty-oracle exact actuals; saturation candidates on
successful trajectories at visited snd >= 1 (none in tested
families, D6/D10).

Closures searched: squared closed-component crossings at
actual reps (KERNEL, D3); per-depth/per-rank thresholds with
explicit k0 (KERNEL, D1/D2); product closed-component and
K-bound crossings for all d >= 1 (KERNEL, D7/D8);
representation arithmetic for precTower 4 (KERNEL, D4);
finite witness numerics sqw/prodw (KERNEL, D6/D10).
Conditional on cited banked shapes: Phi min-form crossings
(D5(a), D9(a), D9(b)), subfamily gaps (D5(c), D9(c)),
actual-side precChain-nested bound (D10), minimum outcomes
(section D). Not searched: PhiRec at actual reps beyond the
banked range (named input `hPhiRecCrossRep` above).
