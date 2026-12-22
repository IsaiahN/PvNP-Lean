# WATSON loop collapse_18 - Path A continued (same-fuel ΨU3m2 completed): `ΨU3m2_le_phi3form_aux` proved all constructors (kernel; prec snd-chain hK, comp clamped, rfind' stopIdx sum); ΨU3m2m max-prefix monotone + Φ3form bound + Φ^exact3m2 crossing altQ bound-form (kernel); EBT3≤ΨU3m2 and EBT3≤ΨU3m2m REFUTED at comp clamp (kernel counterexamples, loop_16 prec-cf instance now matches ΨU3m2=EBT3=13); precChain-nested ΨU3m2 actuals < altQ ∀d≥2 (kernel); general persistence open only at comp-envelope term named below, minimum stays 7

CONTEXT: loop_17 (salvaged green prefix d35937e2:
ΨU3m2 same-fuel defs through ΨU3m2_zero_le_phi3form)
left ΨU3m2_le_phi3form_aux truncated (missing/broken
rfind' case + prec hsum syntax). This loop completes
it from the preserved scratch attempt
(section_l17aux, ex salvage_deadrooms.patch /
section_l17a2.txt), fixes the hsum term layout
(one-line Nat.min_le_right arguments), completes the
rfind' case, proves the top form and wrapper, and
decides EBT3≤ΨU3m2 status by kernel computation.

DOMAIN CENSUS (per object, never averaged):
- D1 ΨU3m2_le_phi3form_aux (KERNEL, completed):
  ∀F i≤F c x≤F+2, ΨU3m2 c i x ≤ Φ3form (F+1) c.
  Induction on F; succ case by code induction
  generalizing i. Leaves/pair/comp direct (comp cf
  at clamped min (out0Val cg x i) i ≤ F+3 via code
  IH + Φ3form_comp_add_le). Prec case: snd-chain
  bound hK by induction on mm≤F+2:
  ΨU3m2 (.prec cf cg) i (pair a mm)
  ≤ (mm+1)*((mm+1)*Φ3form (F+2) cf + mm*Φ3form (F+2) cg)
  (cf term via code IH at a≤F+2 (fst≤√(F+3)≤F+2,
  hsqrtF2 by_contra with Nat.sqrt_le); cg sum via
  clamped guards min(·,i)≤i≤F+3 code IH, count
  mm+1; prev term via ΨU3m2_prec_snd0-free hK IH
  at mm-1 same fuel i — the same-fuel prev form
  (loop_17 ΨU3prec recursion) is exactly what
  makes this induction close at fixed i, unlike
  loop_16 ΨU3m's wrapper-at-F−1 form). Final coeff
  (m+1)(2m+1) ≤ (F+4)(F+3)(√(F+2)+2) via
  coeff_le_phi3 + monotonicity. Rfind' case:
  stopIdx sum over visited inputs (success:
  rfind_step_inputs_lt gives pair a (m+j) < i;
  failure: stopIdx=0, single term at x≤F+3 code
  IH), count stopIdx+1 ≤ √i+1 ≤ F+4 absorbed by
  Φ3form (F+2) (.rfind' cf) size-factor step
  (pow_succ ring, as loop_16). Top form
  `PsiU3m2_le_phi3form` (kernel): ΨU3m2 c F x ≤
  Φ3form (F+1) c at x≤F (aux at i=F).
- D2 ΨU3m2m wrapper (KERNEL): max-prefix
  ΨU3m2m (F+1) = max (ΨU3m2 (F+1)) (ΨU3m2m F);
  `PsiU3m2m_mono_succ`, `PsiU3m2m_mono_le`
  (kernel, ∀c F x). `PsiU3m2m_le_of_all` (kernel:
  all steps ≤B ⇒ wrapper ≤B). `PsiU3m2m_le_phi3form`
  (kernel): ΨU3m2m F c x ≤ Φ3form (F+1) c at
  x≤F+2 (tail via of_all + aux (F+1)). Hence
  fuel-monotonicity for the repaired cap is
  PROVED at wrapper level; raw ΨU3m2 mono is not
  claimed (comp clamp jump loop_16 D1 applies to
  ΨU3m2 comp term verbatim: min (out0Val cg x F) F
  jumps across snd gates — same counterexample
  shape; not re-proved here, mono only via wrapper).
- D3 EBT3 ≤ ΨU3m2: FALSE at comp clamp (kernel).
  `EBT3_not_le_PsiU3m2`: witness
  c = comp (precChain 1) (pair succ succ), F=4, x=3
  (x≤F ✓): EBT3 = 24 (`EBT3_comp_chain1_pairss_four_three`,
  kernel: out0Val (pair succ succ) 3 4 = 24 success,
  step precChain 1 at 24 snd=4: (4+1)*1 + 4 + prev
  chain 15) but ΨU3m2 = 9
  (`PsiU3m2_comp_chain1_pairss_four_three`, kernel:
  clamped cf input min 24 4 = 4, snd 4 = 2, value
  3+2+4=9 via PsiU3m2_chain1_four_four).
  `EBT3_not_le_PsiU3m2m`: same instance, wrapper
  value also 9 (`PsiU3m2m_four_comp_chain1_pairss`,
  kernel: max-prefix steps i=0..4 give comp values
  1,4,1,4,9, max 9 < 24). Exact failing term:
  comp cf term at unclamped actual output 24 vs
  clamped min (out, F) = 4 — snd 24 = 4 prec effort
  (snd-charged (snd+1) cf copies + snd cg rounds +
  prev chain) is lost by the clamp, exactly the
  loop_16 D5 envelope term, now kernel-refuted for
  both same-fuel variants. Prec cf term IS repaired:
  loop_16 instance comp (precChain 2) succ F=3 gives
  ΨU3m2 = 13 = EBT3 (`PsiU3m2_comp_chain2_succ_three_eq`,
  kernel: same-fuel prec cf term (1+1)*4 + 1 + prev 4),
  vs ΨU3m = 12 there. So: prec same-fuel fix works;
  comp clamp is the sole remaining EBT3≤cap failure.
- D4 Φ^exact3m2 comparison (KERNEL bound-form):
  `PsiU3m2m_Kbound`: ΨU3m2m c F x ≤ (F+1)-shifted
  Φ3form RHS at codeSize c≤F, x≤F.
  `altQ_lt_Phi3m2_bound`: altQ d < Φ^exact3m2(3d+4)
  for all d≥1 (bound-form crossing, via loop_15
  altQ_lt_Phi3bound + pow monotonicity; no d0 from
  the closed form). Saturation decision by actuals
  on the crossing families: precChain-nested
  `PsiU3m2_precChain_nest_le` (KERNEL): ΨU3m2 F
  (precChain d) (nestInput d) ≤ 2*3^d−1 ∀F,d
  (bounded induction on F+d; prec prev reduces via
  PsiU3m2_prec_snd0 to (i) at smaller sum — same-fuel
  prev form again); hence
  `PsiU3m2_precChain_nest_lt_altQ` (kernel):
  ΨU3m2 at nestInput d is < altQ ((K_d−4)/3) for
  d≥2 (same chain as loop_16: 2·3^d−1 < 3^(d+1) ≤
  altQ via nestInput_ge + le_div). Actual tmCost
  there ≤ EBT3 ≤ 2·3^d−1 < altQ d0 (loop_16 kernel).
  Depth-3 likewise GAP-side (loop_15 kernel).
  No saturation family found in any tested family.
- D5 verdict on general GAP: Φ^exact3m2 < altQ for
  ALL codes is NOT proved. The single remaining
  exact term: comp cf effort at unclamped actual
  outputs yg ≫ F (D3: EBT3 cf effort at yg=24,
  F=4 is 24 vs any F-clamped cap ≤9 on that
  instance; tower outputs yg≈(F+x+2)^(size cg)
  with cf prec-depth effP defeat (F+2)^poly(size)
  closed forms when effP·snd(yg) is large —
  quantified in loop_16 D5, kernel instance D3).
  A vBoundU-snd envelope closed form (charge cf
  by snd of envelope output via a same-fuel
  ΨU3m2 term at min (out0Val cg x F) (vBoundU cg F x)
  with snd-aware Φ3form2 exponents) is the named
  next lemma; not proved here. Claiming minimum 6
  without it would repeat the loop_09 bound-form
  error in reverse.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-17. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Salvage patch `salvage_deadrooms.patch` (UTF-16
  diff, aux attempt located; scratch sections
  section_l17a2.txt/section_l17b2.txt used as the
  working source, patch mojibake not relied on).
- Own file green prefix (loop_17 d35937e2: ΨU3prec,
  ΨU3m2aux, ΨU3m2 eq lemmas, ΨU3m2_zero_le_phi3form),
  loop_16 ΨU3m/Φ3form/nestInput sections, loop_15
  ΨU3/stopIdx (rfind_visited_le, stopIdx_of_eval),
  EBexact2 rfind' form (loop_11).
- Infrastructure: SlotIIAtom.olean loss from
  concurrent sister builds recurred (twice);
  rebuilt via `lake build SlotIIAtom` (artifacts
  only). File-lock write retries needed twice
  (concurrent editors).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- ΨU3m2_le_phi3form_aux: COMPLETE all constructors
  (kernel D1). Top form ΨU3m2_le_phi3form kernel.
- ΨU3m2m mono: PROVED ∀c F x (kernel D2, max-prefix
  wrapper; raw ΨU3m2 mono not claimed, comp jump
  loop_16 D1 shape).
- EBT3 ≤ ΨU3m2 / ≤ ΨU3m2m: REFUTED (kernel D3,
  comp clamp term; prec cf term repaired and
  verified =13=EBT3 on loop_16 instance).
- Φ^exact3m2(K) vs altQ: bound-form crossing kernel
  ∀d≥1 (D4, no d0). Crossing families decided by
  actuals: precChain-nested GAP-side kernel ∀d≥2
  (D4), depth-3 GAP-side loop_15 kernel. General
  GAP-PERSISTS not proved; exact remaining term
  D5 (comp envelope at unclamped outputs).
- OVERALL: minimum stays 7. Product persistence
  open only at the comp-envelope term (D5), now
  pinpointed by kernel counterexamples on both
  sides (clamp loses EBT3 effort; unclamped loses
  closed form). No filler claim, no P=NP/P≠NP
  claim, no circuit lower bound.
- Build: `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx. Commits this loop:
  784e9a3f (aux completion increment) + this
  record commit. New theorems kernel standard trio
  (`PsiU3m2_le_phi3form_aux`, `PsiU3m2_le_phi3form`,
  `PsiU3m2m_mono_succ`, `PsiU3m2m_mono_le`,
  `PsiU3m2m_le_of_all`, `PsiU3m2m_le_phi3form`,
  `PsiU3m2m_Kbound`, `altQ_lt_Phi3m2_bound`,
  `out0Val_pairss_fail`, `out0Val_pairss_three_four`,
  `PsiU3m2_chain1_four_four`,
  `PsiU3m2_comp_chain1_pairss_four_three`,
  `EBT3_comp_chain1_pairss_four_three`,
  `PsiU3m2_le_PsiU3m2m`, `PsiU3m2m_four_comp_chain1_pairss`,
  `EBT3_not_le_PsiU3m2`, `EBT3_not_le_PsiU3m2m`,
  `PsiU3m2_comp_chain2_succ_three_eq`,
  `PsiU3m2_precChain_nest_zero_le`,
  `PsiU3m2_precChain_nest_le_aux`,
  `PsiU3m2_precChain_nest_le`,
  `PsiU3m2_precChain_nest_lt_altQ`); earlier native
  chunks unchanged (file header); no new
  native_decide. SlotIIAtom, docs, sister files
  untouched (sister dirty files in tree left alone).

REMAINING: vBoundU-snd envelope ΨU3m2 variant
(charge cf by snd of envelope output; comp term
D5) + its closed form; EBT3≤that variant (rfind'
EBexact terms); saturation search with cg towers
(size≥3 cg subtrees per prec level at visited
snd≥1, quantified loop_16 D5: effP(cf)·snd(yg)
vs Φ3form exponents); small-T depth-3 exact
actuals; M1 comp-cf prec heads in step form;
[n+1,n+8] excess classification; general gated
family kernel theorem; even-K interval union;
linear-clock persistence.

Closures searched: aux completion all constructors
(kernel); wrapper mono + Φ3form bound (kernel);
EBT3≤ΨU3m2/ΨU3m2m (refuted kernel, comp clamp);
prec-cf same-fuel repair verification on loop_16
instance (kernel, 13=13); Φ^exact3m2 bound-form
crossing (kernel); precChain-nested ΨU3m2 actuals
vs altQ (kernel GAP-side ∀d≥2). Not searched:
vBoundU-snd envelope variant (named above);
saturation with tower cg outputs (quantified
D5, kernel instance D3 only).
