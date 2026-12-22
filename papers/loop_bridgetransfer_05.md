# Loop bridgetransfer_05: B1 refined by leak characterization, B0 table updated, verdicts refired

DECIDES: the refined B1-lazy field after bridgecoding_04 (progL
leak characterization), the updated B0 status table, and refired
per-beta verdicts under the refined B1.
HOURS: one refinement pass; sister BridgeCodingShadow read only.
PRIOR CASE: loop_bridgetransfer_01 to _04 (BridgeData T1 to T3,
loop_03 B3 discharge, loop_04 B1 trichotomy with GAP_LAZY_ITEC),
loop_bridgecoding_02 (sufficient-fuel + frozen obstruction),
loop_bridgecoding_03 (progL salvage), loop_bridgecoding_04 (leak).
ANALOGUE: n/a (refinement of a named hypothesis into an iff
characterization; no external analogue needed).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
Conditional labels preserved exactly; no general-coding
impossibility claimed anywhere below.

QUESTION (effect terms): bridgecoding_04 replaced the lazy-iteC
open hypothesis with an exact leak formula for progL (queries =
lazy evalC + leakQ, exactness iff leakZeroAt pointwise) and
settled the prog coding B0 directions. How do B1-lazy, B0, and
the three beta verdicts read now at BridgeData grade?

DOMAIN CENSUS (actors: progL/lazyQ/leakQ/leakZeroAt, encodeProg,
Nat coding encode/decode, betas size/steps/consumed; currencies
bits/actions unsummed):

- BridgeCodingShadow sections 9 to 12 (landed): pair_le_three_of_le_one
  (:2051), progL (:2062), lazyQ (:2078), progL_correct (:2096),
  iteElseFree (:2310), lazyQ_eq_of_iteElseFree (:2324),
  progL_tmCost_exact (:2363), leakCirc + progL_leak_at_leakCirc
  (:2375-2392), B0 prog section (:2412-2465: prog_ne_rfind,
  encodeProg_not_surjective, encodeProg_no_retraction,
  encode_decode_on_image), leakQ (:2504), lazyQ_eq_evalC_add_leak
  (:2520), leakZeroAt (:2549), leakQ_eq_zero_iff (:2564),
  leakQ_eq_zero_of_iteElseFree (:2591), progL_exact_iff_leakZeroAt
  (:2599), leakQ_zero_not_imp_iteElseFree (:2631), prog_head
  (:2676), encodeProg_decode_on_image (:2692).
- This file loop_04: SufficientFuelGrounded, sufficientFuel_prog,
  GAP_LAZY_ITEC, b1_frozen_impossible (replayed
  no_evalPreserving_at_betaCons), SufficientFuelBridgeData.
- Spectra/candidate verdicts unchanged from loop_02/03.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies progL as the improved
instrument over prog (same costs returned, lazy leak now named).
Fig 8 :40-42 separates the remainings: leakCirc non-exactness is
unreachable-at-budget for this coding (term not found, traced
invariant open), while global B0 surjectivity for prog is
underivable-in-principle for this coding (proved refuted, heads).
Fig 5 :65-66 licenses leakZeroAt as the bound ordinary term
replacing the open GAP_LAZY_ITEC hypothesis for the progL route.
Triangulated across three low-overlap lines, one Tether pool.
WORLD: none opened.

## 1. REFINED B1 (leak characterization at BridgeData grade)

Replayed verbatim in CircApp (attribution above): progL, lazyQ,
progL_correct, iteElseFree, lazyQ_eq_of_iteElseFree,
progL_tmCost_exact, leakCirc facts, leakQ, lazyQ_eq_evalC_add_leak,
leakZeroAt, leakQ_eq_zero_iff, leakQ_eq_zero_of_iteElseFree,
progL_exact_iff_leakZeroAt, leakQ_zero_not_imp_iteElseFree.

New transfer-grade theorems in BridgeTransferShadow:
- b1_lazy_characterization: lazyQ O a c = queriesOf O a c +
  leakQ O a c, pointwise (replayed lazyQ_eq_evalC_add_leak).
- b1_lazy_tmCost_at_leakZeroAt: leakZeroAt O (assign acode) c
  implies some fuel F with tmCost O F (progL acode c) 0 =
  (F, queriesOf O (assign acode) c). This is the precise
  B1-lazy field for progL at sufficient fuel.
- lazy_forced_shape_exact_iff: progL lazy-exact at (O, acode)
  iff leakZeroAt pointwise (replayed progL_exact_iff_leakZeroAt).
- leakQ_at_leakCirc: leakQ (true oracle) (assign 0) leakCirc = 2
  (lazyQ 4 = evalC queries 2 + leak 2).
- progL_not_exact_at_leakCirc: progL is not lazy-exact at
  leakCirc, so progL does not discharge loop_04 GAP_LAZY_ITEC as
  stated (some prog family exact on all circuits). That general
  statement remains OPEN; no impossibility for arbitrary codings
  is claimed (traced prefix invariant open, sister section 9).

B1 trichotomy, updated (loop_04 fields):
- B1-iteFree-grounded: DISCHARGED (sufficientFuel_prog, loop_04).
- B1-lazy: REFINED to leak characterization above. Discharged
  exactly on leakZeroAt points for progL (iteElseFree structural
  sufficient fragment included, not necessary pointwise:
  leakQ_zero_not_imp_iteElseFree, constF-cond witness replayed).
  Conditional boundary: full lazy fragment for arbitrary codings
  remains GAP_LAZY_ITEC as stated (open, no impossibility).
- B1-frozen-impossible: UNCHANGED (b1_frozen_impossible, loop_04):
  frozen tmCost-at-bridgeBeta with eval preservation refuted on
  the oracle fragment for any coding. The progL refinement is at
  sufficient fuel and does not rescue frozen beta.

## 2. B0 STATUS TABLE (updated)

- Nat coding forward: decode_encode DISCHARGED (loop_03 replay,
  b0_decode_encode_circApp).
- Nat coding on-image reverse: DISCHARGED
  (b0_nat_encode_decode_on_image: encode (decode n) = n on range).
- prog coding heads: PROVED prog_head in {.zero, .comp}
  (b0_prog_head, propext only).
- prog coding global surjectivity: REFUTED
  (b0_encodeProg_not_surjective, propext: .rfind' head outside image).
- prog coding forward retraction: REFUTED
  (b0_encodeProg_no_retraction: assignment-bit collisions).
- prog coding on-image reverse: DISCHARGED by choice
  (b0_encodeProg_decode_on_image; noncomputable, no claim beyond).
- BridgeData.encode_decode globally: OPEN (no OCode-valued coding
  with both directions on a named fragment is claimed; carried as
  named open hypothesis in the final table).

## 3. REFIRRED VERDICTS

- size: EMPTY-BY-TRANSFER unchanged (size_no_barrier). The B1
  refinement does not affect it: the verdict is spectra-side
  (queries_le_size + gadget spectrum) under its named universality
  hypothesis, at circuit grade all fragments.
- steps: EMPTY-BY-TRANSFER unchanged (steps_no_barrier,
  run-measured form). Sufficient-fuel/lazy groundings concern the
  queries coordinate at existential fuel; the steps pair itself
  (steps, queries both measured) is still not frozen-beta
  representable (b1_steps_not_frozen FALSE stands), and no
  strengthening of the steps verdict is claimed.
- consumed: FORCED-SHAPE unchanged (consumed_forced_shape,
  qBridge_forced_shape). Concrete candidate still stands under
  its P-concrete* frozen clause (section 38 precedent,
  bridgecandidate_01), NOT under frozen tmCost B1, which
  b1_frozen_impossible refutes on the oracle fragment. Under the
  sufficient-fuel B1 variant the candidate-grade cost is grounded
  exactly on leakZeroAt points for progL (new), and on the
  ite-free fragment unconditionally (loop_04).
- lazy fragment (new): FORCED-SHAPE-EXACTNESS iff leakZeroAt
  pointwise (lazy_forced_shape_exact_iff): exactness is a
  pointwise oracle-dependent property, not a structural fragment
  property; iteElseFree is sufficient, not necessary.

Unconditional statement now (circuit grade): size/steps emptiness
under named universality hypotheses; consumed forced shape;
progL queries = evalC queries + leakQ everywhere with exactness
iff leakZeroAt. Conditional boundary preserved: full BridgeData
needs B0 global reverse (OPEN) and, for frozen tmCost form on the
oracle fragment, B1 is FALSE (obstructed) rather than conditional;
sufficient-fuel form is discharged ite-free and on leakZeroAt
points for progL, OPEN for arbitrary lazy codings.

Kernel: lake env lean BridgeTransferShadow.lean (from lean/)
EXIT=0 (SlotIIAtom olean rebuilt first this loop after another
session invalidated it; SlotIIAtom.lean itself untouched by this
loop and not committed here). Audited: CircApp.progL_correct,
lazyQ_eq_evalC_add_leak (propext), leakQ_eq_zero_iff,
progL_exact_iff_leakZeroAt, b1_lazy_tmCost_at_leakZeroAt,
lazy_forced_shape_exact_iff, progL_not_exact_at_leakCirc,
b0_prog_head (propext), b0_encodeProg_not_surjective (propext),
b0_encodeProg_decode_on_image, b0_nat_encode_decode_on_image
(standard trio otherwise); 0 sorryAx; no native_decide added.

## VERDICT

Refinement complete: B1-lazy is now an iff leak characterization
for progL (GAP_LAZY_ITEC superseded for this route, open in
general with no impossibility claimed); B0 table updated (Nat
forward + on-image proved, prog global both directions refuted,
on-image by choice, global encode_decode OPEN); verdicts refired
(size/steps EMPTY-BY-TRANSFER unchanged, consumed FORCED-SHAPE
unchanged, lazy exactness iff leakZeroAt). No P=NP/P!=NP claim,
no circuit lower bound. Sister files read only.

Closures searched: full progL/leak replay kernel-green; B0 prog
image/refutation replay; tmCost-at-leakZeroAt derivation; leak
witness arithmetic. Not searched: traced prefix invariant for a
general lazy impossibility; symmetric then-free prec coding;
global B0 surjectivity coding; arbitrary-coding lazy exactness.
