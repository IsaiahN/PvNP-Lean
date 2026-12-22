# Loop bridgecoding_18: fuelOf packaging (tmCost at explicit recursive fuel) + progAll B1 slot instantiation

DECIDES: (1) unpackaging loop_17's exists-F fuels into an
explicit recursive `fuelOf : Circ -> Nat` and proving the
tmCost form at beta = fuelOf for progAll-coded circuits;
(2) a BridgeData-style B1 slot instantiation for the
progAll coding class with the fuel clock, scope labelled
exactly (sufficient-fuel form; frozen-beta obstruction
unaffected).
HOURS: one fuel-extraction pass + one slot pass.
PRIOR CASE: loop_bridgecoding_17 (1d1603ae: progAll
list-exact on all Circ, exists-F form), loop_16, loop_15,
loop_14, loop_11 (choiceCode), loop_09 (choiceCode evals),
loop_03 (progL_tmCost_exact form), loop_02 (frozen-beta
obstruction).
ANALOGUE: syntax-directed fuel annotation (max-plus-guard
recursion mirroring the progAll assembly proof).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): D5(i) is the dial item (fuelOf
packaging, feeding steps/beta); D5(ii) is the zoom item
(tmCost/beta instantiation for the progAll class).
STOC: not attempted (provenance unchanged from loop_06).

QUESTION (effect terms): loop_17 proved progAll exact at
some fuel per circuit, with maxima-plus-guards inline in
the proof. What is the explicit recursive fuel, does the
canonical triple hold at exactly that fuel, and can the
B1 tm_grounded field be instantiated at beta = fuelOf for
progAll-coded inputs?

DOMAIN CENSUS (actors: `fuelOf` recursion; explicit-fuel
choiceCode lemmas (`choiceCode_eval1_at`,
`choiceCode_eval0_at`, bit-valued); `tmCost` (SlotIIAtom:
bits = fuel on success, actions = query count);
`ProgAllBridgeSlot` (Circ-side beta, tm_grounded field);
currency: fuels, lazy counts):

- fuelOf: leaves 2 (oracleLeaf k+2); notC/oracleOf
  max(sub,3); andC/orC max(max a b,25); iteC
  max(max cond x y)+50 (dominates loop_14 assembly:
  choice internal fuels sub+20, padding +10).
- beta: fuelOf on Circ (not a frozen code clock).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `fuelOf` bound as an ordinary
recursive term, then the canonical triple at exactly that
fuel is a refusable kernel test (passed in all nine cases).
Fig 6 :32: loop_09 choiceCode instruments improved to
explicit-fuel forms rather than replaced. Fig 8 :40-42:
the +50 guard is budget, not principle: the term was in
the closure (fuel maxima in loop_17's proof), unpackaging
is search within budget.

## TASK 1 RESULT: fuelOf + tmCost form (kernel)

Section 42 (new):

- `fuelOf` (definition): as in census. `fuelOf_pos`: every
  circuit has fuel >= 2.
- `yChoiceCode_eval1_at` (F >= 10), `choiceCode_eval1_at`
  (F >= 10, subcode eval at F), `yChoiceCode_eval0_at`
  (F >= 10, bit value), `choiceCode_eval0_at` (F >= 10,
  bit value): explicit-fuel versions of the loop_09/11
  existential choice lemmas (yChoice stop-1 fuel is the
  constant 10 in the banked proof; stop-0 rebuilt at
  F = F'+10 mirroring the banked proof shape).
- `progAll_evalT_at_fuelOf` (EXPLICIT-FUEL THEOREM): for
  all acode, O, c:
  `evalT O (fuelOf c) (progAll acode c) 0
   = some ((if (evalC O (assign acode) c).1 then 1 else 0),
       (evalC O (assign acode) c).2.1,
       traceC O (assign acode) c)`.
  Induction mirroring loop_17 with fuelOf in place of the
  existentials (subcode triples mono'd up to the node
  fuel, node fuel >= sub fuels and >= prog guards by the
  fuelOf equations; iteC via the explicit-fuel choice
  lemmas at the stop input plus loop_14 trace lists for
  the subcodes, converted by loop_17's glue lemma).
- `progAll_tmCost_at_fuelOf` (TM FORM): for all acode, O, c:
  `tmCost O (fuelOf c) (progAll acode c) 0
   = (fuelOf c, (evalC O (assign acode) c).2.1)`.
  Directly from the evalT triple via evalT_spec (tmCost
  bits coordinate is the fuel on success; actions is the
  query count). This upgrades loop_03's
  progL_tmCost_exact shape (exists F, iteElseFree only)
  to a named fuel and all Circ for progAll.

## TASK 2 RESULT: B1 slot instantiation (kernel)

Section 43 (new):

- `ProgAllBridgeSlot acode` (structure): Circ-side clock
  `beta : Circ -> Nat` plus the single B1-shaped field
  `tm_grounded`: for all O, c,
  `tmCost O (beta c) (progAll acode c) 0
   = (beta c, (evalC O (assign acode) c).2.1)`.
- `progAllBridgeSlot acode` (instance): beta := fuelOf,
  field by `progAll_tmCost_at_fuelOf`.
  `progAllBridgeSlot_beta`: beta c = fuelOf c (rfl).
  `progAllBridgeSlot_tm_grounded`: the grounding identity
  at beta = fuelOf, for arbitrary Circ (no
  iteElseFree/leakZeroAt restriction).
- Scope, exactly: this discharges the B1 (`tm_grounded`)
  field shape for the progAll coding class only, at
  inputs 0 of progAll-coded circuits, in sufficient-fuel
  form with clock beta = fuelOf(c) varying over Circ. It
  is NOT a BridgeData instance (sister file not imported;
  no encode_decode retraction, B2/B3/B4, or RichPad status
  claimed; progAll surjectivity not proved here, cf.
  loop_03 encodeProg_no_retraction for progL). The
  loop_02 frozen-beta obstruction is unaffected: beta
  here is not the frozen bridgeBeta clock on codes, and
  no eval-preservation at a frozen beta is claimed.

## VERDICT

- Task 1: DONE. `fuelOf` packaged (dial item D5(i));
  canonical triple at exactly fuelOf for all Circ;
  tmCost form `(fuelOf c, lazy count)` kernel-proved.
  DECIDES note: steps at beta=fuelOf are therefore the
  fuelOf values for progAll-coded programs; whether any
  downstream steps accounting consumes beta in this form
  is outside this room.
- Task 2: DONE at slot scope. B1 field discharged for the
  progAll class at beta=fuelOf (zoom item D5(ii)),
  arbitrary Circ, sufficient-fuel form. Full BridgeData
  instantiation remains open elsewhere (retraction and
  producer-side fields not addressed here).
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized builds, no concurrent lean at build time):
EXIT=0; #print axioms appended for all new theorems
(sections 42-43): standard trio [propext, Classical.choice,
Quot.sound] or subsets; 0 sorryAx. Sister files read only.

Closures searched: fuelOf equations per constructor
(simp only [fuelOf] + omega for subfuel <= node fuel and
guard bounds); explicit-fuel yChoice/choice assemblies at
F and at F'+10 (banked proof shapes, pair/comp/prec
assembly lemmas); progAll induction at fuelOf mirroring
loop_17 (mono of IH triples, prog triples at node fuel,
bit case splits for and/or/not values, query-at-bit for
oracleOf, stop-input conversion at iteC via cond-bit
case and loop_14 choice trace lists); tmCost unfolding
via evalT_spec. Not closed: minimal fuel (the +50/+25
guards are safe overestimates extracted from assembly
proofs, not tight bounds; a tight fuelOf would need the
exact choiceCode internal constants per branch); fuelOf
for non-progAll codings (progL/kWayCoding fuels not
packaged); BridgeData-level instantiation (encode_decode
retraction for progAll, B2/B3/B4 fields, RichPad beta
status at beta=fuelOf on Circ side); tmCost at inputs
other than 0 for progAll subcodes in isolation (only the
whole-circuit input-0 form used downstream here).
