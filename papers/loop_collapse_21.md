# WATSON loop collapse_21 - Path A continued (cf-once EBsharp): EBsharp prec charges cf once PER snd level, coefficient 1 (kernel EBprec_le_linear invariant: (m+1) unit copies at level m, vs Ψv2prec quadratic (m+1)(m+2)/2); literal cf-once-TOTAL unsound (disclosed native_decide instance: prec query zero at pair 1 2 fuel 10, actual tmCost 3 > once-form 1); tmCost ≤ EBsharp proved kernel ∀c x F (via EBT3 ≤ EBsharp snd induction); EBsharp bound-form still crosses altQ at odd d≥5 via satCode (kernel, linear-in-snd lower bound at tower snd) while actuals remain GAP-side (satCode actual 0 loop_19, straight ≤altQ kernel); GAP-PERSISTS for EBsharp false as a bound, saturation still unattained, minimum stays 7

QUESTION: define cf-once EBsharp (prec charges cf
once per prec node, cg sums at actual rounds, size
budget global across recursion: subcode sizes sum to
parent size, no per-level size(cf) multiplier), prove
tmCost_empty ≤ EBsharp ∀c x F kernel (failure 0), and
decide Φ^sharp2(K) vs altQ d at K=3d+4 ∀d≥d0:
GAP-PERSISTS (minimum 6) or kernel attainment family
≥altQ infinitely often (saturation, minimum 7).
Bound-crossing alone is not saturation.

DOMAIN CENSUS (per object, never averaged):
- D1 EBprec/EBsharp definitions (kernel): EBprec
  U prev F cf cg a : Nat → Nat by snd recursion:
  m=0: U cf a; m+1: U cf a + U cg at round m
  (pair a (pair m (out0Val prec (pair a m) (F-1))))
  + prev (prec cf cg) (pair a m) + EBprec m.
  cf coefficient is 1 per level; total cf copies
  m+1 across the snd chain. EBsharpaux mirrors
  Ψv2aux (loop_19) with EBprec prec clause, comp at
  unclamped out0Val cg x F, rfind' EBT2 stopIdx sum;
  EBsharp (F+1) c x = aux (EBsharp F) (F+1)
  (codeSize c) c x. Eq lemmas kernel (pair/comp/
  rfind/prec_aux/leaves).
- D2 size-accounting invariant (kernel
  `EBprec_le_linear`): if U cf ≤ Bf, U cg ≤ Bg,
  prev prec ≤ Bp pointwise, then EBprec at level m
  ≤ (m+1)*(Bf+Bg+Bp). State precisely: cf copies
  ≤ m+1, cg rounds ≤ m, prev terms ≤ m, unit
  coefficients, no (m+2) factor per level. Contrast
  Ψv2prec (loop_19): (m+2)*U cf at EACH level, sum
  (m+1)(m+2)/2 cf copies unfolded, i.e. quadratic
  in snd. EBprec removes that quadratic factor.
  The size budget is global in the sense that the
  bound is (snd+1) times a per-level unit budget
  drawn once from each subcode, not (snd+2) times
  size(cf) accumulated per level.
- D3 literal cf-once-TOTAL refuted (disclosed
  native_decide): `EBonce_not_sound`: ¬∀F c x,
  (tmCost empty F c x).2 ≤ EBonce F c x, where
  EBonce prec charges cf once for the whole node
  (EBprecOnce: m+1 → cg round m + EBprecOnce m).
  Instance: prec query zero at pair 1 2, fuel 10:
  actual tmCost = (10,3) (cf query evaluated at
  snd=2 level base, snd=1 level base, and recursive
  snd=0 level; cg zero rounds cost 0) while EBonce
  value = 1. Probe-verified by #eval (SlotIIAtom
  only, probe deleted): pair 1 2 = 5, unpair (1,2),
  tmCost (10,3), prec query query tmCost (10,5).
  Semantic reason (SlotIIAtom OEvalnQ prec): the
  recursion re-evaluates cf at every snd level
  (m.casesOn with predecessor snd), so once-total
  undercounts whenever cf has positive cost and
  snd ≥ 1 on a successful trajectory. Per-level
  charging (D1) is the correct reading of cf-once.
- D4 soundness (kernel): `EBT3prec_le_EBprec` (snd
  induction: EBT3Step prec form (m+1)*cf + sum cg
  rounds + prev at (m-1) ≤ EBprec m, uniform step
  using EBSumOfC split at top round, prev per level
  dominating EBT3's single prev term); `EBT3_le_EBsharp`
  ∀F c x (fuel+code induction; pair/comp/rfind by
  code IH with comp at actual out0Val and rfind'
  equality; prec by D4 aux lemma with same-fuel cf/cg
  code IH and fuel-(F-1) prev IH); `tmCost_le_EBsharp`:
  (tmCost empty F c x).2 ≤ EBsharp F c x ∀c F x
  (tmCost_empty_le_EBT3 loop_15 soundness chained).
  Failure case 0 as before (tmCost.2 = 0 on none).
- D5 straight persistence (kernel, new):
  `EBsharp_straight_le`: straightB c → EBsharp F c x
  ≤ codeSize c (prec/rfind vacuous); `prod_straight_EBsharp`:
  EBsharp (codeSize c*(x+1)) c x ≤ altQ d at
  codeSize c*(x+1)=3d+4 ∀d≥1 (via
  three_d_add_four_le_altQ loop_20, replayed own-room).
  Straight codes are GAP-side for EBsharp at every d.
- D6 bound-form crossing persists for EBsharp
  (kernel): `EBprec_query_ge`: m+1 ≤ EBprec U prev F'
  query query a m given U query ≡ 1 (cf copies alone,
  linear in snd); `EBsharp_precChain1_ge`: m+1 ≤
  EBsharp (F+1) (precChain 1) (pair a m);
  `EBsharp_satCode_ge`: altQ (2s+1) ≤ EBsharp (6s+7)
  (satCode s) 0 ∀s≥2 (comp at tower out0Val tpVal(3s),
  snd = tpVal(3s-1) ≥ 2^(2^(3s-2)) ≫ altQ via
  pow3_le_pow2_tower; only the LINEAR snd term is
  used, no quadratic Ψv2prec factor needed);
  `EBsharp_saturation` at K=3(2s+1)+4, odd d≥5;
  `EBsharp_not_lt_altQ_all` (refutation at s=2, d=5).
  So removing the Ψv2prec quadratic does NOT restore
  GAP-PERSISTS: the comp-tower term (cf charged at
  unclamped tower snd) still crosses. Driver isolated:
  at satCode the crossing needs only m+1 ≤ EBsharp,
  i.e. one cf copy per snd level at tower snd.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-20. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- SlotIIAtom.lean OEvalnQ (lines 506-549) and tmCost
  (606-609): prec semantics re-evaluates cf per snd
  level (predecessor chain), guard n ≤ k at every node.
- Own file: EBT3Step/EBT3 soundness (loop_15),
  Ψv2prec/Ψv2aux/EBT3_le_Ψv2 (loop_19, proof shape
  mirrored for EBsharpaux_irrel/eq lemmas),
  Ψv2_satCode_ge proof (14923-14975, calc shape
  mirrored for EBsharp_satCode_ge; names reused:
  out0Val_eq_match, tpCode_eval, snd_tpVal_succ,
  tpVal_ge_pow, altQ_lt_pow3_succ, pow3_le_pow2_tower,
  clockProd_satCode), satCode_tmCost_zero (loop_19),
  three_d_add_four_le_altQ + prod_straight_Ψv2
  (loop_20, shape mirrored).
- Probe21 (deleted after use): #eval on SlotIIAtom
  only confirming tmCost prec query zero at pair 1 2
  fuel 10 = (10,3) before native_decide instance.
- Infrastructure: serialized builds enforced
  (waited for sister lake/lean processes to clear
  before each build; SlotIIAtom.olean present,
  no rebuild needed this loop).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EBsharp def/soundness: cf once PER LEVEL with
  linear size-accounting invariant PROVED kernel
  (D1/D2/D4); literal cf-once-total REFUTED by
  disclosed native instance (D3). tmCost ≤ EBsharp
  ∀c x F kernel, failure 0.
- Comparison: Φ^sharp2 = EBsharp bound-form CROSSES
  altQ at every odd d≥5 (kernel D6). GAP-PERSISTS
  (EBsharp < altQ ∀d≥d0) is FALSE for EBsharp as a
  bound, even after removing the Ψv2prec quadratic
  cf factor. The crossing driver is now exactly the
  comp term: cf charged at unclamped tower out0Val
  snd along satCode, one copy per snd level.
- Saturation: still REFUTED on tested families by
  kernel actuals: satCode actual tmCost = (K,0)
  (loop_19, cited in D6: guard failure at tower
  input), straight EBsharp ≤ altQ ∀d≥1 (kernel D5),
  precChain-nested actual < altQ ∀d≥2 (loop_16),
  depth-3 actual < altQ ∀T≥512 (loop_15),
  rfindNest/precChain actuals ≤1 side (loops 14/20).
  No kernel attainment family ≥altQ in actual empty
  tmCost at product clock is known.
- OVERALL: product persistence remains open ONLY
  at the guard-clamped comp term: EBsharp charges
  cf at out0Val even when that input fails cf's
  guard in the actual trajectory (actual cost 0
  there). Named next lemma: guard-clamped EBsharp
  variant (comp cf term zeroed/clamped when
  out0Val > fuel remaining) proved sound DIRECTLY
  against tmCost (not via EBT3 ≤ ·, which the
  loop_18 comp-clamp counterexample refutes), plus
  its satCode/straight comparison. Minimum stays 7.
  Claiming minimum 6 would need that clamped bound
  below altQ ∀d≥d0; claiming saturation would need
  an attainment family — none exists in tested
  families (kernel). No filler claim, no P=NP/P≠NP
  claim, no circuit lower bound.
- Build: `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx, serialized. Axioms: all new
  theorems kernel standard trio except
  `EBonce_not_sound` (disclosed native_decide axioms
  EBonce_not_sound._native.native_decide.ax_1_1/ax_1_2,
  instances tmCost=(10,3) and EBonce=1 at prec query
  zero, pair 1 2, fuel 10). Earlier native chunks
  unchanged (file header); no other new native_decide.
  SlotIIAtom, docs, sister files untouched; probe
  file deleted.

REMAINING: guard-clamped comp EBsharp variant +
direct tmCost soundness (clamp counterexample
loop_18 says EBT3 route is closed; direct
trajectory induction with guard-fail zeroing is
the open proof); EBprec prev-per-level sum vs
single prev (prev sum is the remaining slack after
cf quadratic removal, bounded by (m+1) unit budget
but not by EBT3's single prev term in general);
altCode empty-oracle exact actuals; small-T
depth-3 exact actuals; M1 comp-cf prec heads in
step form; [n+1,n+8] excess classification;
general gated family kernel theorem; even-K
interval union; linear-clock persistence;
saturation candidates must pass guards at every
level on successful trajectories (satCode fails
at the comp guard — successful-trajectory
saturation candidates remain unfound).

Closures searched: EBprec linear invariant (kernel
EBprec_le_linear); literal cf-once-total (refuted,
disclosed native instance); EBsharp soundness
(kernel EBT3prec_le_EBprec + EBT3_le_EBsharp +
tmCost_le_EBsharp); straight persistence for
EBsharp (kernel ≤altQ ∀d≥1); EBsharp bound-form
crossing at odd d≥5 (kernel EBsharp_satCode_ge via
linear snd term, quadratic Ψv2prec factor shown
unnecessary for crossing — driver is comp tower
snd); actuals GAP-side on crossing families
(kernel: satCode 0 loop_19, straight ≤altQ, plus
loops 14-16/20 families).
Not searched: guard-clamped comp variant direct
soundness (named above); successful-trajectory
saturation families with cg towers at visited
snd≥1 passing all guards (none found; satCode
guard-fails at comp).
