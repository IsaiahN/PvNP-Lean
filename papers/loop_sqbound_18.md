# WATSON loop sqbound_18 - squared clocks: abstract rfind'/comp triangular assembly + general straight-cg prec rounds proved (kernel); pair explicit only head/path cases, least-hit existential H disclosed; Phi vs gadget: straight/depth1/cf4 GAP-PERSISTS, tower bound-form crossing, general UNKNOWN; native chunk survives

QUESTION: (main) General H(pair/comp/prec/rfind') assembly
for arbitrary straight cf by coordDepth induction via
pathVal representation: (1) pair simultaneous solvability
via block descent/fiber lemmas (coordinate equations, not
gaps; disjoint case to fuel term), (2) comp via cg hitting
+ vBoundU at searched indices, (3) prec general cg rounds
from prec_cf_query_empty, (4) rfind' abstract triangular
composition of H(cf), (5) integrate Phi(s,x) vs gadget
M(M+1)/2+1 at k=M+2 in clock units (fuel k^2):
GAP-PERSISTS or crossing-by-depth with kernel attainment.
(secondary) sq1K64_table via qB64 fuel-aware caps +
path enumeration; goal grep native_decide=0. Base HEAD
afdc883d (+ main-session collapse salvage 4abcfa4f during
this loop; SquaredBoundShadow untouched by it). Sister
ClockFreePhiShadow integrated pair/comp/prec/rfind cases
read via sqbound_17 record (reuse: persistence only;
their PhiStep currencies not ported, as sqbound_17).

DOMAIN CENSUS (per object, never averaged):
- D1 abstract rfind' (kernel, this loop):
  `rfind'_abstract_eval` — given per-step empty evals
  `v j, q j` of any cf at `pair a j` at the exact
  decreasing fuels `f-(j-m)`, guard `pair a j ≤ f-(j-m)-1`,
  first zero V of v: eval = some(V, phiSum q m d).
  This is sqbound_07's empty_rfind_comp_rfind_prec_eval
  with the per-step function abstracted out (induction
  on d, same-step unfold as there).
- D2 comp in rfind' (kernel): `comp_step_eval` (one step);
  `rfind'_comp_abstract_eval` (cg step values w j feed cf
  steps; in applications w j ≤ vBoundU F cg (pair a j) by
  banked eval_empty_output_le_vBoundU — the vBoundU range
  hypothesis is the step-eval hypothesis, not discharged
  from vBoundU alone); `straight_comp_step_eval_uniform`
  + `straight_comp_steps_choice` (straight cf cg: step
  values forced to eVal comp by eVal_eq_of_eval, counts
  qc+qf and thresholds thr chosen per input via choose,
  fuel-uniform above thr by OEvalnQ_persist_le);
  `rfind'_comp_straight_eval` (stops at first zero of
  eVal(comp)(pair a ·) provided fuel covers thr x and
  guards). Disjoint/no-zero case: hypotheses hvV/hbefore
  unavailable and the search consumes ≥1 fuel per step
  (induction in D1); the fuel term remains psi_bound
  (banked) — no min(Phi_pair, psi) form is proved.
- D3 prec general cg (kernel): `precRoundVal cg a b`
  (0↦b, s+1↦eVal cg (pair a (pair s prev))),
  `precRoundQ q rq` (seed q per round + previous + rq s),
  `precRoundQ_le` (≤(t+1)(q+C) if rq≤C),
  `prec_rounds_eval` (abstract: uniform cf seed (b,q)
  above F0 + per-round cg step evals above thr s ⇒ rounds
  values/queries exactly; guard forms mirror
  prec_cf_query_empty_from), `prec_rounds_eval_straight`
  (cf cg straight: seed + rounds discharged by
  straight_eval_exists/persistence, values forced by
  eVal_eq_of_eval, rq s ≤ codeSize cg by
  oevalnq_query_le_codeSize_of_straight), and
  `rfind'_prec_abstract_eval` (D1 with per-step prec
  evals: H(rfind'(prec cf cg)) triangular form,
  total phiSum (precRoundQ q rq)).
- D4 pair explicit cases (kernel): `liftPath p w m`
  (prescribes pathVal p = w, siblings m; nestPath =
  liftPath p 0 m), `pathVal_liftPath`, `liftPath_ge`,
  `liftPath_mono`, `pair_add_one_le`
  (pair u v +1 ≤ (max u v+1)^2),
  `liftPath_add_one_le` (liftPath p w m +1 ≤
  (max w m+2)^(2^|p|)), `hitBound1_comp_pathCode`
  (HitBound1 for comp cf (pathCode p) from HitBound1 cf,
  bound liftPath p (max (max (Φ m)(Φ 0)) m) m — explicit
  coordinate pullback, no gap argument),
  `hitBound2_pair_pathCode_true_head` (+ `_left`:
  path through fst(pair a t) is a-condition-only, same Φ),
  `hitBound2_pair_pathIdCode` (existence forces
  a=t0=m=0, bound m). Banked: pair of pathCodes
  (nestPairBound2, sqbound_17), cd0 pair (sqbound_16).
  OPEN explicit: false-head/simultaneous for general
  straight cf. Precise failure of the naive surgery:
  cf = comp left succ (zero set {b^2-1}: 0,3,8,...),
  p=[false,false]; simultaneous hit z=8 (pair 2 2:
  snd(snd 8)=snd 2=0, fst(9)=0) exists ≥1, but the
  nest-rebuild of the least cf-hit ≥1 (z=3) discarding
  off-path coordinates gives nestPath p 1 = pair 1
  (pair 1 0) = 10 with eVal cf 10 = fst(11) = 2 ≠ 0.
  cf sees off-path coordinates (eval_value_determined
  ranges over ALL paths ≤ coordDepth), so cf-preservation
  under discard is false; smarter surgery preserving
  z0's coordinates is exactly the unproved step.
- D5 least-hit existential H (kernel, DISCLOSED
  bound-form): `exists_hitBound2_of_decidable` (any
  decidable P: Φ := least hit ≥m else m, by choice),
  `exists_hitBound2_eVal/_pair_eVal/_comp_eVal`. This is
  H(cf) for every cf in ∃Φ form only; the Φ is the least
  hit itself (non-explicit, no clock comparison). For
  prec/rfind' eVal clauses are dummy 0 — the fuelled
  assembly for those is D1-D3, not D5.
- D6 Phi vs gadget (kernel where stated): straight codes
  GAP-PERSISTS both clocks ∀k≥4 (sq1) / k≥6 (sq0)
  (banked sq1/sq0_straight_tmCost_lt_gadget, sqbound_17
  D2: q ≤ codeSize < gadget). Depth-1/cf4 families
  GAP-PERSISTS (banked sqbound_16). New:
  `gadget_sq1_le_tower` (gadget (k-2)(k-1)/2+1 ≤
  (√k+2)^(2^D) ∀k≥4, D≥2, via banked gadget_sq_le_k_sq +
  candidate_pair_bound_ge_k_sq): bound-form crossing for
  tower-shaped Φ' (D4 liftPath bound) at depth≥2.
  Oracle attainment = gadget exactly at gadget2b
  (banked gadget2b_family_sq1/sq0, size 5) — oracle
  side, not empty Φ. No empty attainment ≥ gadget is
  proved anywhere in this file (empty_hitting_long:
  123 queries at k=63 vs gadget 1892).
- D7 native (kernel cap + banked measurements):
  `prec_iter_le_fuel64` (successful prec at fuel 64 =
  63+1 at pair a (m+1) ⇒ m≤2, from prec_iter_le +
  Nat.sqrt antisymmetry as in conjBound_false_sq1).
  This fuel-aware cap alone does not fix qB64: banked VM
  max 1332 at K=64 params (sqbound_17 D4) is over
  prec/rfind' parameter resets (shi:=8, rfFac≤9), and
  re-proving a ≤21 bound with caps was not done.
  Kernel decide routes remain measured-stuck
  (sqbound_12: 352s evalB rfind' zero; sqbound_17:
  qB64 structural matcher stuck ~55s). Path-enumeration
  reflection over codesUpTo 7 (134285 codes) not built.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-17. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (edited this loop):
  phiSum/empty_rfind_comp_rfind_prec_eval (abstracted in
  D1), prec_cf_query_empty_from (rounds skeleton D3),
  vBoundU/eval_empty_output_le_vBoundU (D2 ranges),
  pathVal/coordDepth/eval_value_determined (D4),
  nestPath/nestPairBound2 (D4 liftPath generalises),
  eVal_eq_of_eval/OEvalnQ_persist_le/straight_eval_exists
  (D2/D3 discharges), prec_iter_le (D7),
  gadget_sq_le_k_sq/candidate_pair_bound_ge_k_sq (D6).
- `papers/loop_sqbound_09.md` (candidate Phi_pair units,
  fiber/succ geometry), `loop_sqbound_14.md` (eVal bases,
  qB64 stuck measurement), `loop_sqbound_17.md` (nest
  pair bound, straight persistence, qB64 max 1332,
  ClockFree reuse inventory).
- `lean/SlotIIAtom.lean` OEvalnQ clauses (prec/rfind'
  fuel decrease shapes used in D1/D3 unfolds).
- Sources not opened this loop: ClockFreePhiShadow.lean
  text beyond the sqbound_17 inventory; never ABSENT.

VERDICT (per constructor, then per clock/depth; native):
- H(pair cf cg): PROVED explicit for pathCode pairs
  (banked), cd0 (banked), true-head path component either
  side (D4, same Φ), identity path (D4). OPEN explicit
  for false-head general straight pairs (D4 surgery
  obstruction, exact example). Existential least-hit
  form PROVED for all cf (D5, bound-form disclosed).
  Disjoint case: no min(Φ_pair, psi) fuel form proved;
  fuel decrease per rfind step (D1) + psi_bound (banked).
- H(comp cf cg): PROVED in rfind' (D2 abstract +
  straight, values eVal-forced, thresholds named);
  hitting pullback along pathCode explicit (D4);
  cd0 outer (banked). General hitting transfer at
  cg-values beyond pathCode pullback: existential only.
- H(prec cf cg): PROVED rounds for straight cg (D3,
  values precRoundVal, queries ≤(t+1)(q+codeSize cg)),
  abstract for any cg with step evals; cf=.query-only
  banked case subsumed in shape. Non-straight cg rounds
  values: open (step-eval hypothesis form only).
- H(rfind' cf): PROVED abstract triangular composition
  (D1) for any cf given per-step evals; instantiated
  comp-straight (D2) and prec (D3). sqbound_07 shapes
  are instances.
- Phi vs gadget at k=M+2, fuel k^2: straight codes
  GAP-PERSISTS ∀k≥4 (sq1) / k≥6 (sq0); depth-1 and cf4
  families GAP-PERSISTS (banked). Tower Φ' (liftPath
  pullback) bound-form CROSSES gadget ∀D≥2 (D6 kernel)
  — bound-form only. Oracle attainment = gadget at
  gadget2b (banked, oracle side). Empty attainment
  ≥ gadget: none proved. General empty Φ vs gadget:
  UNKNOWN, exact terms: Φ_least (D5 choice, no form),
  liftPath tower (max w m+2)^(2^|p|) (D4), precRoundQ
  (t+1)(q+codeSize cg) × rfind steps (D3, t≤√√F by
  prec_iter_le). No crossing-by-depth empty family with
  depth D0 is claimed (none found; gadget2b is oracle).
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: sq1K64_table SURVIVES as sole native chunk
  (grep native_decide = 1, this chunk; axioms print
  shows Lean.ofReduceBool only there and dependents).
  D7 cap formalized; qB64≤21 route still blocked by
  banked max-1332 measurement + stuck structural decide.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized; sibling BothCollapse builds awaited, none
concurrent). #Axiom audit: standard trio for all
sqbound_18 additions (rfind'_abstract_eval,
comp_step_eval, straight_comp_step_eval_uniform,
straight_comp_steps_choice, rfind'_comp_abstract_eval,
rfind'_comp_straight_eval, precRoundQ_le,
prec_rounds_eval, prec_rounds_eval_straight,
rfind'_prec_abstract_eval, liftPath_add_one_le,
hitBound1_comp_pathCode, hitBound2_pair_pathCode_true_head,
hitBound2_pair_pathCode_true_head_left,
hitBound2_pair_pathIdCode, exists_hitBound2_of_decidable,
exists_hitBound2_eVal, gadget_sq1_le_tower,
prec_iter_le_fuel64); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated this loop; sister files
untouched by this room (BothCollapse salvage 4abcfa4f
is the main session's).

Closures searched: abstract rfind' induction on steps
with per-step eval hypotheses (kernel D1); comp step
factorisation + straight fuel-uniform steps via
persistence/eVal (kernel D2); prec rounds induction
generalising prec_cf_query_empty_from to straight cg
with precRoundVal/Q (kernel D3); liftPath prescription
+ pair_add_one_le tower bound by list induction
(kernel D4); least-hit choice Φ (kernel D5, disclosed);
gadget≤tower arithmetic (kernel D6); fuel64 prec cap
(kernel D7).
Not searched: explicit false-head simultaneous bound
for general straight cf (surgery obstruction D4 stands;
a coordinate-preserving construction using z0's off-path
coordinates was not found), uniform thr bound from
straight_comp_steps_choice in terms of input (needed to
discharge hthr at clock reps), non-straight cg prec
round values, min(Phi_pair, psi) disjoint fuel form,
explicit Φ_least clock comparison, pset/path-enumeration
reflection for the K=64 table, sharper-than-qB64
fuel-aware bound ≤21.
