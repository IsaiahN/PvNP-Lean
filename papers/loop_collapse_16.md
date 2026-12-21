# WATSON loop collapse_16 - Path A finish attempt (mandate: theorem or kernel counterexample): PsiU3 fuel-monotonicity REFUTED at comp term (kernel `PsiU3_not_mono`); repaired PsiU3m max-prefix is fuel-monotone + closed form Phi3form bound proved (kernel) but still crosses altQ bound-form; EBT3<=PsiU3m REFUTED (kernel `EBT3_not_le_PsiU3m`, prec cf fuel term); precChain-nested crossing family actuals < altQ at own K for d>=2 (kernel, GAP-side for the family); general product persistence open only at the named comp-clamp term, minimum stays 7

QUESTION (mandate, no third UNKNOWN): (1) pinpoint
and repair PsiU3 fuel-monotonicity failure at
prec-prev/comp out0Val jump, prove PsiU3_mono_le or
kernel counterexample; (2) EBT3 <= PsiU3 via (1);
(3) decide Phi^exact3(K) vs altQ at K=3d+4: GAP
(bound < altQ forall d>=d0) or saturation (crossing
family with matching actual attainments >= altQ
infinitely often). Bound-crossing alone is not
saturation (loop_09 lesson).

DOMAIN CENSUS (per object, never averaged):
- D1 PsiU3 monotonicity: FALSE as stated.
  `PsiU3_not_mono` (KERNEL): not forall c F x,
  PsiU3 c F x <= PsiU3 c (F+1) x. Witness
  c = comp (precChain 1) succ, F=1, x=1:
  PsiU3 c 1 1 = 3 (`PsiU3_comp_chain1_succ_one`,
  kernel: comp clause, out0Val succ 1 1 = 1 by
  fuel-1 guard failure (`out0Val_succ_fail`),
  clamped cf input min 1 1 = 1, snd 1 = 1 prec
  gate open, value (1+1)*1 + 1 = 3) but
  PsiU3 c 2 1 = 1 (`PsiU3_comp_chain1_succ_two`,
  kernel: out0Val succ 1 2 = 2 by success
  (`out0Val_succ_one_two`), clamped input
  min 2 2 = 2, snd 2 = 0 gate closed, value 1).
  Exact failing term: PsiU3 comp clause cf input
  `min (out0Val cg x F) F`: as F crosses cg's
  success threshold the clamped input jumps
  1 -> 2 across the prec snd gate (snd 1=1 to
  snd 2=0). The prec-prev chain itself is not the
  first failure; the comp visited-input jump is.
  (Probe: #eval search over small codes found
  this family first; values above are kernel
  proofs by eq lemmas, not #eval.)
- D2 PsiU3m repair (KERNEL): `PsiU3step U F` is the
  PsiU3 clause with subterms U (comp cf at
  min (out0Val cg x F) F, prec cg at clamped
  guards, prec prev term U prec at fuel F);
  `PsiU3m (F+1) c x = max (PsiU3step (fun d _ y =>
  PsiU3m F d y) (F+1) c x) (PsiU3m F c x)`,
  `PsiU3m 0 = PsiU3 · 0 ·` (max-prefix closure;
  termination by fuel recursion through the
  wrapper, cf. loop_15 EmaxF pattern).
  `PsiU3m_mono_succ` + `PsiU3m_mono_le` (KERNEL,
  forall c F x, by tail max). `PsiU3step_mono_U`
  (kernel, clause monotone in U).
  `PsiU3m_le_of_steps` (kernel: step bound +
  base bound give PsiU3m bound by fuel induction).
  `Phi3form G c = codeSize c*(G+2)^(2*codeSize c+1)
  *(G+1)^(codeSize c+1)*(sqrt G+2)^(codeSize c+1)`;
  `Phi3form_mono`, `Phi3form_mono_size`,
  `Phi3form_pair_add_le`, `Phi3form_comp_add_le`
  (kernel). `PsiU3_zero_le_phi3form` (KERNEL):
  PsiU3 c 0 x <= Phi3form (F+1) c for x<=F+2
  (prec coeff via coeff_le_phi3).
  `PsiU3m_le_phi3form_aux` (KERNEL): PsiU3m i c x
  <= Phi3form (F+1) c for i<=F, x<=F+2, by fuel
  induction + steps lemma + prec snd-chain bound
  (hK inside: PsiU3m t prec (pair a mm) <=
  (mm+1)*((mm+1)*Phi3form cf + mm*Phi3form cg),
  strong induction on t+mm; rfind' failure subterm
  at input x handled by steps induction on fuel).
  `PsiU3m_le_phi3form` (kernel corollary at x<=F).
  `PsiU3m_Kbound` (kernel): PsiU3m c F x <=
  (F+1)*((F+1)+2)^(2(F+1)+1)*((F+1)+1)^(F+1+1)
  *(sqrt(F+1)+2)^(F+1+1) at codeSize c<=F, x<=F.
  Define Phi^exact3(K) by that RHS at F=K.
  `altQ_lt_Phi3m_bound` (KERNEL): altQ d <
  Phi^exact3(3d+4) for all d>=1 (bound-form
  crossing, via loop_15 altQ_lt_Phi3bound + pow
  monotonicity to the (K+1)-shifted Phi3form RHS).
- D3 EBT3 <= PsiU3m: FALSE as stated.
  `EBT3_not_le_PsiU3m` (KERNEL): witness
  c = comp (precChain 2) succ, F=3, x=3:
  EBT3 3 c 3 = 13 (`EBT3_comp_chain2_succ_three`,
  kernel computation through EBT3Step eq lemmas:
  step chain2 at out0Val succ 3 3 = 3 (fuel-3
  guard failure), snd 3 = 1, cf term
  2*EBT3 3 (precChain 1) 1 = 8, sum 1, prev
  EBT3 2 (precChain 2) 2 = 4) but
  PsiU3m 3 c 3 = 12 (`PsiU3m_three_comp_chain2_succ`,
  kernel: step_3 comp term PsiU3m 2 (precChain 2) 3
  = 12 via PsiU3m_two_chain2_three, tail <= 12).
  Exact failing term: prec cf step at fuel F in
  EBT3Step (EBT3 (F+1) cf (fst x), same-fuel code
  IH) vs PsiU3step subterm PsiU3m (F-1) cf (fst x)
  in PsiU3m prec clause (wrapper feeds fuel F-1
  subterms into the fuel-F clause): the EBT3 cf
  value at fuel F exceeds the PsiU3m (F-1) subterm
  whenever cf's own visited inputs jump at F.
  A same-fuel WF PsiU3m2 repair would fix this
  term but loses the closed form at comp
  (unclamped out0Val cg x F can exceed F; loop_15
  clamp was load-bearing for PsiU3_le_closed3)
  and at rfind' (EBT2 terms vs visited inputs).
  Recorded as the exact remaining term; EBT3
  soundness itself (loop_15) is unaffected:
  actual tmCost bounds route through EBT2/PsiUeff
  (loop_14) and direct EBT3 recursions (D4).
- D4 crossing-family actuals (KERNEL):
  nestInput d = pair (nestInput (d-1)) 1
  (nestInput 0 = 0); `nestInput_ge`: d+1 <=
  nestInput d for d>=2 (kernel induction, pair
  a 1 > a). `PsiU3_precChain_nest_zero_le`:
  PsiU3 (precChain d) 0 (nestInput d) <= 2*3^d-1
  (kernel induction on d). `EBT3_precChain_nest_le`
  + `PsiU3m_precChain_nest_le` (KERNEL): both
  EBT3 F (precChain d) (nestInput d) and
  PsiU3m F (precChain d) (nestInput d) are
  <= 2*3^d-1 for all F,d (bounded induction on
  F+d with companion pair-0 conjuncts; prec step
  at snd=1: cf term doubles, sum term 1, prev
  term via companion, total 6*3^(d-1)-2 <=
  2*3^d-1). This is the effP~size prec-snd>=1
  driver family of D2 (effP3 chain_d at nested
  snd>=1 inputs is d): its direct values grow
  like 3^d, not like the closed form's
  (F+2)^(2F+1) at F=K.
  `tmCost_precChain_nest_lt_altQ` (KERNEL):
  for d>=2, actual (tmCost empty K_d (precChain d)
  (nestInput d)).2 < altQ ((K_d-4)/3) at product
  fuel K_d = (2d+1)(nestInput d + 1)
  (actual <= EBT3 <= 2*3^d-1 < 3^(d+1) <=
  3^((K_d-4)/3) <= altQ, via nestInput_ge +
  Nat.le_div_iff_mul_le d+1 <= (K_d-4)/3 +
  altQ_ge_pow3). `PsiU3m_precChain_nest_lt_altQ`
  (kernel): same bound for PsiU3m at (K_d,
  nestInput d). No saturation from the
  precChain-nested family: actuals are
  exponentially below altQ at their own K.
- D5 Phi^exact3 verdict: bound-form crossing is
  kernel (D2 altQ_lt_Phi3m_bound, all d>=1, no
  d0). Saturation would need actual attainments
  >= altQ infinitely often on a crossing family;
  the prec-snd>=1 crossing family decided here
  (D4) has actuals < altQ at its K for all d>=2
  (kernel). Depth-3 family likewise GAP-side
  (loop_15 kernel, T>=512). General
  Phi^exact3(K) < altQ for all codes is NOT
  proved: the remaining exact term is the comp
  clause of a same-fuel repaired cap (D3):
  unclamped out0Val cg x F in PsiU3m2 comp term
  defeats Phi3form closed form at comp nodes
  (visited cf input can exceed F arbitrarily,
  pair-headed cg), while the clamped PsiU3m
  loses EBT3<=PsiU3m at prec cf/comp terms
  (D3 counterexamples). A vBoundU-snd envelope
  closed form (charge cf effort by snd of the
  envelope output, not the output magnitude) is
  the named next lemma; it is not proved here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-15. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: PsiU3/eff3 (loop_15), EBT3 soundness
  (loop_15), EBexact2 aux (loop_11, PsiU3step
  clause shapes), PsiUeff/EBT2 (loop_14),
  precChain (loop_13), stopIdx (loop_10).
- `papers/loop_collapse_15.md` (named missing
  lemma this loop decides negatively + repair).
- Probe computations (#eval over small codes,
  scratch Probe16.lean, deleted before commit):
  PsiU3 mono violations first at comp
  (precChain 1) succ F=1; EBT3<=PsiU3m violations
  at comp (precChain 2) succ F=3 x=3. #eval was
  used only to LOCATE witnesses; all values in
  the file are kernel proofs by eq lemmas.
- Infrastructure note: SlotIIAtom.olean checked
  before builds; BothCollapseShadow.olean built
  for probes (artifacts only, not committed).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item, mandate form):
- (1) PsiU3_mono: REFUTED (kernel counterexample
  PsiU3_not_mono, D1 comp term pinpointed).
  Repair PsiU3m: PsiU3m_mono_le PROVED (kernel,
  all c F x, D2). PsiU3m closed form
  Phi3form bound PROVED (kernel D2).
- (2) EBT3 <= PsiU3m: REFUTED (kernel
  counterexample EBT3_not_le_PsiU3m, D3 prec cf
  fuel term pinpointed). EBT3 <= PsiU3m2
  (same-fuel WF variant) not proved: exact
  remaining terms are comp unclamped out0Val
  in closed form and rfind' EBT2 terms (D3/D5).
- (3) Phi^exact3(K) vs altQ: bound-form crossing
  PROVED kernel for all d>=1 (no d0). Saturation
  via precChain-nested crossing family REFUTED
  by actuals: tmCost and PsiU3m both < altQ d0
  at K_d for all d>=2 (kernel D4). Depth-3
  family likewise GAP-side (loop_15). General
  GAP-PERSISTS (bound < altQ for all codes) NOT
  proved: exact missing term is the comp-clause
  envelope in a same-fuel cap closed form (D5).
- OVERALL: every decidable sub-claim decided:
  mono false+repair true, EBT3<=PsiU3m false,
  crossing-family actuals GAP-side. The product
  minimum consequence is NOT upgraded: minimum
  stays 7. General persistence remains open
  only at the single named comp-envelope term
  (D5); claiming minimum 6 without that lemma
  would repeat the loop_09 bound-form error.
  No filler claim, no P=NP/P!=NP claim, no
  circuit lower bound.
- Build: `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx. New theorems kernel standard
  trio (`PsiU3m_mono_succ`, `PsiU3m_mono_le`,
  `PsiU3m_le_of_steps`, `Phi3form_mono`,
  `Phi3form_mono_size`, `Phi3form_pair_add_le`,
  `Phi3form_comp_add_le`, `coeff_le_phi3`,
  `PsiU3_zero_le_phi3form`,
  `PsiU3m_le_phi3form_aux`, `PsiU3m_le_phi3form`,
  `PsiU3m_Kbound`, `altQ_lt_Phi3m_bound`,
  `PsiU3step_mono_U`, `out0Val_succ_fail`,
  `out0Val_succ_one_two`, `PsiU3_not_mono`,
  `EBT3_not_le_PsiU3m`, `nestInput_ge`,
  `altQ_ge_pow3`, `PsiU3_precChain_nest_zero_le`,
  `EBT3_precChain_nest_le_aux`,
  `EBT3_precChain_nest_le`,
  `PsiU3m_precChain_nest_le_aux`,
  `PsiU3m_precChain_nest_le`,
  `tmCost_precChain_nest_lt_altQ`,
  `PsiU3m_precChain_nest_lt_altQ`); earlier
  native chunks unchanged (disclosed in file
  header); no new native_decide this loop
  (#eval probes only, scratch deleted).
  SlotIIAtom, docs, sister files untouched.

REMAINING: vBoundU-snd envelope closed form for
same-fuel PsiU3m2 (charge cf by snd of envelope
output; comp term D5); EBT3<=PsiU3m2 (rfind'
EBexact terms + comp envelope); saturation search
beyond precChain-nested/depth-3 families (comp-
prec towers at (K,0) with visited snd>=1 at every
level and cg subtrees of size>=3 per level);
small-T depth-3 exact actuals; M1 comp-cf prec
heads in step form; [n+1,n+8] excess
classification; general gated family kernel
theorem; even-K interval union; linear-clock
persistence.

Closures searched: PsiU3 fuel-mono (refuted kernel,
comp term); PsiU3m max-prefix repair (mono +
Phi3form closed bound kernel); EBT3<=PsiU3m
(refuted kernel, prec cf term); Phi^exact3
bound-form crossing (kernel, all d>=1);
precChain-nested actuals vs altQ at own K
(kernel, GAP-side d>=2); depth-3 actuals vs altQ
(loop_15 kernel, GAP-side T>=512). Not searched:
same-fuel PsiU3m2 definition (WF lex measure)
and its vBoundU-snd closed form (named above);
saturation families with size>=3 cg subtrees per
prec level at visited snd>=1.
