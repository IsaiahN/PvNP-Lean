# WATSON loop collapse_20 - Path A continued (sharp trajectory bound): Φ^sharp:=Ψv2 proved sound for tmCost ∀c x F (kernel, via EBT3≤Ψv2 loop_19); straight persistence product (kernel, Ψv2≤codeSize, ≤altQ ∀d≥1); rfindNest/precChain Ψv2≤1 (kernel); Φ^sharp bound-form crosses altQ at odd d≥5 via satCode (kernel loop_19) while actuals on every crossing family are < altQ or 0 (kernel: nest, precChain-nested ∀d≥2, depth-3 T≥512, satCode actual 0); general GAP-PERSISTS open only at Ψv2prec (m+2)-copies term, minimum stays 7

QUESTION: bound actual empty-successful trajectories
directly by Φ^sharp (visited-input sums only:
stopIdx sums, actual i_j sequences, snd-gated prev,
ΨU3 visited ranges), prove tmCost_empty ≤ Φ^sharp
∀c x F kernel, and decide Φ^sharp(K) vs altQ d at
K=3d+4 ∀d≥d0 (GAP-PERSISTS, minimum 6) or a family
attaining ≥altQ in actual tmCost infinitely often
(saturation, minimum 7). Cross-check ClockFreePhi
slices 1–6 (Phi soundness, prod_cross_d7, straight
persistence product) read-only.

DOMAIN CENSUS (per object, never averaged):
- D1 Φ^sharp := Ψv2 (loop_19 def: Ψv2 (F+1) c x =
  Ψv2aux (Ψv2 F) (F+1) (codeSize c) c x; comp at
  unclamped out0Val cg x (F+1); prec via Ψv2prec
  (cf (m+2) copies at same fuel, cg sum at actual
  rounds out0Val prec · (F−1), prev max of fuel-F
  and same-fuel prec); rfind' EBT2 stopIdx sum).
  `tmCost_le_Ψv2` (KERNEL): (tmCost empty F c x).2
  ≤ Ψv2 F c x ∀c F x, by tmCost_empty_le_EBT3
  (loop_15 soundness) + EBT3_le_Ψv2 (loop_19
  domination, kernel). Failure case 0 as before
  (tmCost.2 = 0 def). This is the sharp bound:
  every term is a visited-input term from an
  actual successful-trajectory shape (EBT3Step
  form dominated termwise, loop_19 D3).
- D2 straight persistence (KERNEL, new):
  \Ψv2_straight_le\: Ψv2 F c x ≤ codeSize c for straightB c
  (kernel: fuel+code induction; prec/rfind vacuous by
  straightB=false; comp cf at out0Val via code IH ∀inputs;
  pair sum; leaves via Ψv2 leaf lemmas loop_19).
  \	hree_d_add_four_le_altQ\ (kernel: ∀d≥1, 3d+4 ≤ altQ d, by
  le_induction from altQ (m+1) = 3·altQ m + 1; same proof shape
  as ClockFreePhiShadow three_d_add_four_le_altQ, replayed
  own-room). \prod_straight_Ψv2\ (kernel): Ψv2 (codeSize c*(x+1))
  c x ≤ altQ d whenever codeSize c*(x+1)=3d+4, d≥1, straight c
  (≤codeSize ≤3d+4≤altQ). Cross-check: ClockFreePhiShadow
  prod_straight_persistence (Phi (codeSize c*(x+1)) c x ≤ altQ d,
  same shape, independent Phi/PhiRec lineage, read-only);
  not imported — own-room Ψv2 proof above.
- D3 sharpness on nest/precChain (KERNEL, new):
  \Ψv2_rfindNest_le\: Ψv2 F (rfindNest k) x ≤ 1 ∀F k x
  (kernel: rfind clause = EBT2 stopIdx sum, stopIdx nest = 0,
  EBT2 nest ≤1 loop_14). Mirrors ClockFreePhi Phi_rfindNest_le
  (their Phi ≤1 while PhiPsi/Bnd cross, slice 6
  psi_rfindNest_prod_cross: altQ d < PhiPsi (3d+4)
  (rfindNest (3d+3)) 0 ∀d≥1 — bound-form crossing of the uniform
  Psi component, actual Phi ≤1; same phenomenon as ΨUeff
  loop_14 vs ΨU3 direct).
  \Ψv2_precChain_zero_le\: Ψv2 F (precChain d) 0 ≤ 1 ∀F d
  (kernel: prec snd0 clause Ψv2prec 0 = Ψv2 cf at fst 0,
  induction on d). Mirrors clockfree Phi_precChain_zero_le.
- D4 bound-form crossing of Φ^sharp (KERNEL):
  `altQ_PhiSharp_cross_odd`—file name
  `altQ_Φsharp_cross_odd`: ∀s≥2, altQ (2s+1) ≤
  Ψv2 (3(2s+1)+4) (satCode s) 0 (loop_19
  Ψv2_saturation .1, kernel: Ψv2 ≥ altQ on
  pair-tower satCode at its product clock
  K=6s+7=3(2s+1)+4). So Φ^sharp bound-form
  crosses altQ at every odd d≥5 — no d0 for
  GAP-PERSISTS from the Φ^sharp closed form
  (Ψv2 ≤ U envelope loop_19, Ψv2_le_U kernel;
  no (F+2)^poly(size) closed form exists at comp
  tower outputs, loop_18 D5 quantified).
  Clockfree parallel: prod_cross_d7 (altQ 7 <
  Phi 25 crossCode 0 ∧ tmCost = (25,0), kernel
  slice 4) — same bound-form-vs-actual split at
  d=7 on their crossCode; read-only corroboration,
  not imported.
- D5 actuals on crossing families (KERNEL):
  precChain-nested: tmCost ≤ 2·3^d−1 < altQ d0 at
  K_d ∀d≥2 (loop_16 tmCost_precChain_nest_lt_altQ);
  depth-3: actual < altQ d0 ∀T≥512 (loop_15);
  satCode: actual tmCost = (K,0) ∀s≥2 (loop_19
  satCode_tmCost_zero: guard failure at (K,0),
  Ψv2≥altQ there is pure bound-form inflation);
  straight: Φ^sharp ≤ codeSize ≤ altQ (D2);
  rfindNest: Φ^sharp ≤1 (D3); altCode: oracle
  attains altQ (loop_03 altCode_tmcost, oracle
  decide (=0)), empty-oracle actuals are
  EBT3-bounded small (rfindAlt search stops at
  stopIdx 0 per level under empty oracle —
  PL-level observation, no kernel exact value
  claimed here). No family attains ≥altQ in
  actual empty tmCost at its product clock.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-19. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Ψv2 def/eq lemmas/EBT3_le_Ψv2/Ψv2_le_U/
  Ψv2_saturation/satCode_tmCost_zero (loop_19),
  EBT3 soundness (loop_15), EBT2 (loop_14),
  precChain-nested + depth-3 actuals (loops_15/16),
  altCode oracle attainment (loop_03, oracle ≠ empty).
- ClockFreePhiShadow.lean slices 4–6 (read-only):
  prod_cross_d7 + prod_cross_d7_tmCost (3863–3870),
  three_d_add_four_le_altQ (3874), prod_straight_persistence
  (3912), Phi_precChain_zero_le (3955),
  Phi_rfindNest_le (3958), psi_rfindNest_prod_cross
  (3963). Not imported; proof shapes replayed
  own-room where cited (three_d_add_four_le_altQ).
- Infrastructure: serialized builds enforced
  (waited for sister lake/lean processes to clear
  before each build; SlotIIAtom.olean rebuilt
  when deleted by concurrent builds, artifacts only).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Φ^sharp := Ψv2: soundness tmCost ≤ Φ^sharp
  PROVED kernel ∀c x F (D1). Its closed form is
  the U envelope (loop_19 Ψv2_le_U); no
  (F+2)^poly(size) closed form exists at comp
  tower outputs (loop_18 D5 quantification +
  loop_19 satCode kernel instance).
- Comparison: Φ^sharp bound-form CROSSES altQ at
  every odd d≥5 (kernel D4, satCode). GAP-PERSISTS
  (Φ^sharp < altQ ∀d≥d0) is therefore FALSE for
  Φ^sharp as a bound — the earlier ΨUeff/Φ3form
  crossings were not artifacts of one loose cap.
- Saturation: REFUTED on every crossing family
  tested by kernel actuals (D5: nest 1, precChain
  0-input ≤1, precChain-nested <altQ ∀d≥2,
  depth-3 <altQ ∀T≥512, satCode actual 0,
  straight ≤codeSize≤altQ). Bound-form crossing
  is systematically guard-failure/prev-chain
  inflation, never attainment, in all families.
- OVERALL: product persistence remains open ONLY
  at the general bound: exact remaining term is
  Ψv2prec's (m+2) cf copies + Σ_{j≤m} cg sum at
  visited snd≥1 prec levels ((√F+2) per level in
  any closed form; cf-once EBsharp variant with
  size-accounting for cg subtrees per level is
  the named next lemma). Minimum stays 7.
  Claiming minimum 6 would need that lemma;
  claiming saturation would need an attainment
  family — none exists in tested families (kernel).
  No filler claim, no P=NP/P≠NP claim, no circuit
  lower bound.
- Build: `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx, serialized (builds waited
  for sister lake processes to clear). New
  theorems kernel standard trio (`tmCost_le_Ψv2`,
  `Ψv2_left_right_zero`, `Ψv2_straight_le`,
  `three_d_add_four_le_altQ`, `prod_straight_Ψv2`,
  `Ψv2_rfindNest_le`, `Ψv2_precChain_zero_le`,
  `altQ_Φsharp_cross_odd`); earlier native chunks
  unchanged (file header); no new native_decide.
  SlotIIAtom, docs, sister files untouched.

REMAINING: cf-once EBsharp variant (prec clause
cf coefficient 1 + actual cg rounds + gated prev)
and its Ψv3 domination (EBT3 cf term (snd+1) copies
must be re-proved ≤ Ψv3 cf-once via snd-chain bound
hK at visited inputs); size-accounting lemma
(prec levels with cg-size≥2 and visited snd≥1
consume ≥3 size each beyond cf subtree, bounding
Σ log(snd_i+2) by O(size)); altCode empty-oracle
exact actuals (kernel eval induction on rfindAlt);
small-T depth-3 exact actuals; M1 comp-cf prec
heads in step form; [n+1,n+8] excess
classification; general gated family kernel
theorem; even-K interval union; linear-clock
persistence.

Closures searched: Φ^sharp:=Ψv2 soundness (kernel,
via loop_15+19 chain); straight persistence for
Φ^sharp (kernel, ≤altQ all d≥1); nest/precChain
Φ^sharp sharpness (kernel ≤1); Φ^sharp bound-form
crossing at odd d≥5 (kernel via satCode); actuals
on all crossing families (kernel GAP-side:
satCode 0, nest 1, precChain-nested <altQ ∀d≥2,
depth-3 <altQ ∀T≥512, straight ≤altQ ∀d≥1).
Not searched: cf-once EBsharp variant + size
accounting (named above); altCode empty exact
actuals; saturation families with cg towers at
visited snd≥1 on successful trajectories
(satCode guard-fails at (K,0) — successful-trajectory
saturation candidates must pass guards at every
level, none found in tested families).
