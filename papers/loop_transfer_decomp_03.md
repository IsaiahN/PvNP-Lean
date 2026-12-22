# Loop transfer_decomp_03: BridgeData field audit for the progAll witness (B0-B4 dispositions), B2/B4 conditional instantiation glue, T7-agree exact statement

DECIDES: per-field disposition of `BridgeData` (BridgeTransferShadow
lines 199-234) at the progAll witness (`coding = progAll acode`,
`beta` from `fuelOf`, `ProgAllBridgeSlot` scope), in both the
global B0 form and the ruled on-image form (S2); the B2/B4 field
statements instantiated at witness parameters conditional on the
named frontier hypotheses htierA/htransfer (composition glue
only); and the exact T7-agree field statement ready to inhabit
post-bump with T2 data.
HOURS: one field census (BridgeTransferShadow BridgeData/RichPad/
SeparatedClock, BridgeEquivShadow MinBridgeDataOnImage + prog
instance + ProgAllBridgeSlot, BridgeCodingShadow progAll section),
one append pass (3 sections), one serialized wrapper build.
PRIOR CASE: loop_transfer_decomp_01 (b9002120: htierA+htransfer
the only hyps of bridge_equiv_prog_instance_v3; V3 optional-scope),
loop_transfer_decomp_02 (T6 discharged; T7-enc/glue discharged,
sim/agree open), scope rulings per brief (Tier A suffices,
B0 on-image suffices, TC0 carried, V3 optional).
ANALOGUE: `MinBridgeDataOnImage` (BridgeEquivShadow:3478) is the
consumed minimum form; `BridgeData` full form is audited here as
pre-bump prep, not as a blocker of the v3 chain.
LIMIT: no P=NP/P!=NP claim, no lower-bound claim, no unconditional
separation claim. No BridgeData instance claimed. Conditional
labels preserved. Scope label: P VS NP VERDICT chain, BridgeData
instantiation prep (B4/B3 interface + B0-B4 fields).

QUESTION (effect terms): loop_01 Sec. 4 caveat left the progAll
witness owing "B0-scope/B2/B4(+B3/T7)" for a full BridgeData
instance. Which fields are already discharged for this witness,
which are replayable, which are open with exact statements --
and what of that is on the critical path of the banked v3 chain?

DOMAIN CENSUS (actors: BridgeData fields B0-B4 + side fields,
two witness codings -- Nat algEncode vs progAll -- on-image vs
global B0, frontier hypotheses; currencies: verbatim field
statements file:line, banked theorem names, this loop's glue):
- `BridgeData` fields: BridgeTransferShadow.lean:199-234.
- `RichPad` :157-159, `SeparatedClock` :165-169, `padPair` :114-116.
- Consumed minimum: `MinBridgeDataOnImage`
  BridgeEquivShadow.lean:3478-3497; concrete instance
  `progMinBridgeOnImage` :3569-3579 with `algDecode_encode` :3520,
  `algEncode_decode_on_image` :3527, `checkerOf_qBridge` (Sec. 7).
- ProgAll class: `progAll_tmCost_at_fuelOf` BridgeEquivShadow:4331-4334,
  `ProgAllBridgeSlot`/`progAllBridgeSlot` :4344-4353,
  `progAllBridgeSlot_tm_grounded` :4361-4366;
  `progAll_listExactAt` BridgeCodingShadow section 41 (:11661).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: the audit improves the loop_01 caveat (a description
  list) from the instruments already returning fields
  (MinBridgeDataOnImage instance, ProgAllBridgeSlot) -- each B0-B4
  field is classified against a returning theorem, not a hope.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: B0-on-image for progAll is in-closure-but-unassembled
  (injective retraction construction, this loop; injectivity of
  progAll is the unsearched term). B2 (algebraic evaluator) and
  B4-status at fuelOf need new construction (go outside the
  current closure, inside this repo's methods). T7-agree needs
  T2 clone data (outside until the bump lands).
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: `B2Field`, `B4Field`, `CodingInjectiveHyp`,
  `DecodedSatAgreeHyp` bind each open field as an ordinary named
  term with its exact statement, refusable by name.

Triangulation of the header: triangulated (Fig 6/8/5, low overlap).

## 1. FIELD AUDIT (progAll witness: encode c = (progAll acode c, 0), beta p = fuelOf (decode p))

Two witnesses must not be conflated. The banked v3 chain consumes
`MinBridgeDataOnImage` at the **Nat-coding** witness
(`algEncode`/`progMinBridgeOnImage`, BridgeEquivShadow:3569): B0
both directions, B1 ite-free, B3 checker are discharged there.
This audit is for the **progAll** witness, needed only if a
full-`BridgeData` instance at beta=fuelOf is demanded. Per field
(BridgeTransferShadow line refs):

- **B0 global** `encode_decode : ∀ p, encode (decode p) = p` (:203):
  OPEN-LEAN for progAll. For the prog (Nat) coding the global
  form is REFUTED sister-side (BridgeTransferShadow:3016,
  :3236-3241; heads only `.zero`/`.comp`, BridgeEquivShadow:3469).
  No banked refutation or proof for progAll-headed encode was
  found in this census (grep: no progAll injectivity/decode
  theorem in BridgeCodingShadow). Exact remaining statement:
  `∀ p : OCode × Nat, (progAll acode (decode p), 0) = p` for the
  chosen decode -- expected false (range is progAll-headed), but
  unproved either way here. Under ruling S2 this form is not
  required (see next row).
- **B0 on-image** (S2 form; BridgeEquivShadow:3483+3486):
  Nat witness DISCHARGED (`algDecode_encode` :3520,
  `algEncode_decode_on_image` :3527). ProgAll witness:
  construction DISCHARGED this loop conditional on injectivity
  (`exists_onImage_retraction` + `progAll_onImage_of_injective`,
  TransferDecompShadow Sec. 10): any injective encode admits the
  on-image decode. Remaining named term: `CodingInjectiveHyp`
  (`Function.Injective (progAll acode)`) -- OPEN-LEAN,
  formalization estimate 1 loop (structural induction on Circ;
  `progAll_listExactAt` (BridgeCodingShadow:11661) gives
  exactness, not injectivity). Note the consumed chain needs
  only the Nat witness, already discharged.
- **B1 `tm_grounded`** (:212-214, transported-oracle form):
  Nat-oracle sufficient-fuel form DISCHARGED-IN-FILE sister-side
  for progAll (`progAll_tmCost_at_fuelOf`, BridgeEquivShadow:4331;
  slot `ProgAllBridgeSlot` :4344-4353, projection :4361-4366).
  Transported form for a BridgeData at progAll witness:
  REPLAY-ABLE modulo one alignment equation (OPEN-LEAN):
  with `costO O c := (fuelOf c, queriesOf …)` the field reduces to
  `beta (encode c) = fuelOf c` (i.e. `fuelOf (decode (progAll
  acode c, 0)) = fuelOf c`, from B0 decode_encode) AND oracle
  transport `(fun n => O (decode (OCode.query, n))) = fun n => O_nat n`
  for the Alg-oracle O derived from the Nat oracle (`assign acode`
  read-off, as in `progInstanceCostO` BridgeEquivShadow:3536-3540).
  The alignment is provable once a decode with
  `decode (query, n) = oracleLeaf n`-read-off is fixed; not
  discharged here. For the consumed MinBridgeDataOnImage form,
  B1-itefree is discharged (`progInstance_grounded` :3549,
  `sufficientFuel_prog`).
- **B2 `costA_bool`** (:216-217): OPEN (sister status:
  "OPEN for circuits", BridgeTransferShadow:72; a concrete
  algebraic evaluator exists only for the slot instance,
  `algCostBridge_bool` :431, not for progAll/Circ). Exact
  statement bound this loop as `B2Field` (Sec. 11 of shadow):
  `∀ O A, costA (fun a => if O a then 1 else 0) A = costO O A`
  at witness parameters. Difficulty: formalization (construct
  integer evaluator agreeing with boolean cost; no banked shape
  for Circ). Not consumed by the v3 chain (MinBridgeDataOnImage
  has no B2 field).
- **B3 `checker`** (:226-230): for `qBridgeReplay` DISCHARGED
  sister-side (`checkerOf_qBridge`, consumed at
  BridgeEquivShadow:3579). For a progAll-witness Qb: OPEN =
  T7 (decomposed loop_02: enc discharged, sim/agree open).
- **B4 `status`** (:233-234): OPEN. Exact remaining statements:
  rich form `RichPad beta` (:157-159) at
  `beta p = fuelOf (decode p)`, or separated form
  `∃ κ, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ` (:165-169).
  Note structural tension (named, not resolved here): `fuelOf`
  depends on the decoded Circ, i.e. on both components of p in
  general, so the code-only disjunct needs `fuelOf (decode p)`
  to factor through `p.1` -- an alignment subterm. Bound this
  loop as `B4Field` + `b4Field_of_richPad` glue. Not consumed
  by the v3 chain.
- Side fields: `universal` (:218) -- for concrete slots
  discharged sister-side (Sec. 10 universality,
  BridgeEquivShadow:3586+); at progAll witness REPLAY-ABLE
  (same queries-bound shape), not discharged here.
  `hf_notQ` (:219): at f=(0,1), Qb-dependent; for qBridge
  discharged (false cost (0,1), :3587). `hf_cheap` (:220) and
  `hf_nonzero` (:221) at f=(0,1): DISCHARGED this loop
  (`hf_cheap_zero_one`, `hf_nonzero_zero_one`, unconditional).
  `two_algs` (:222): DISCHARGED from Nontrivial
  (`two_algs_of_nontrivial`); Circ×Nat is nontrivial.
  `cost_nonconstant` (:223): OPEN-LEAN, exact statement
  `∃ A B, costO (fun _ => false) A ≠ costO (fun _ => false) B`
  at witness costO (plausible via query-count variation;
  unproved here).

Critical-path verdict: NONE of the open full-BridgeData fields
(B2, B4, progAll-B0/B1-transport, cost_nonconstant) is consumed
by `bridge_equiv_prog_instance_v3` (hyps htierA+htransfer only,
BridgeEquivShadow:4501-4512; consumed minimum is the discharged
`progMinBridgeOnImage`). Full BridgeData instantiation at
progAll is prep for a stronger synthesis form, off the v3
critical path -- consistent with loop_01 Sec. 4.

## 2. NEW GLUE PROVED (TransferDecompShadow Secs. 10-12)

- `exists_onImage_retraction`, `progAll_onImage_of_injective`
  (B0 on-image construction from injectivity; `CodingInjectiveHyp`
  named, not inhabited).
- `hf_cheap_zero_one`, `hf_nonzero_zero_one`,
  `two_algs_of_nontrivial` (side fields discharged).
- `B2Field`, `B4Field` (verbatim field statements instantiated
  at witness/clock parameters), `b4Field_of_richPad`.
- `bridgeDataOnImageReplay_of_fields`: assembly of the on-image
  BridgeData from named component fields (B0 pair, transported
  tm_grounded, B2, universal, hf_notQ at (0,1), cost_nonconstant,
  checker, B4) with side fields discharged.
- `bridgeDataOnImage_and_sep_of_tierA`: assembly + htierA/
  htransfer ⇒ separation conjunct (exact v3 consumption shape;
  Tier A hyps feed only the separation, no B2/B4 content faked).
- `DecodedSatAgreeHyp` + `out_zero_iff_satOfCost`: T7-agree
  exact statement (Sec. 3), transitivity glue discharged.

## 3. T7-AGREE EXACT STATEMENT

`DecodedSatAgreeHyp Qb satOfCost`: `∀ c, Qb c = true ↔ satOfCost c`,
where post-bump instantiation is
`satOfCost c := ∃ x, evalSat (decodeCost c) x = true` with
`decodeCost` the T2 clone binding (cost pair → circuit) and
`evalSat` the clone eval folded in guard transport (loop_02 T1).
Composed form discharged: `out_zero_iff_satOfCost`:
checker output 0 ↔ satOfCost c, from `CheckerCodingDecomp.agree`
(loop_02) + this field. Both fields remain hypotheses; nothing
inhabited. Post-bump inhabitation route: T2 supplies decodeCost
and evalSat; agreement then needs Qb's definition to match
decideSAT on decoded circuits (the T7-agree core, formalization).

## 4. DOPPLER FIELDS

- BridgeData-progAll audit: N_before 1 lump (loop_01 caveat list)
  -> N_after 8 named field terms (B0-global, B0-on-image/injectivity,
  B1-transport, B2, B3/T7, B4, cost_nonconstant, universal-side)
  with 3 discharged this loop at statement level (on-image
  construction, hf_cheap/hf_nonzero/two_algs) + assembly glue.
  Net shift: closed 3 side/statement terms, spawned 0 new
  (all named terms pre-existed as fields); depth: caveat-list ->
  field-by-field stratum. error_named: yes (B2 integrator and
  B4 code-only factoring named exactly).
- Critical-path weighted N unchanged (v3 chain does not consume
  these fields): htierA bundle + htransfer core as loop_01.
  Prep-weighted open: B0-injectivity (formalization 3),
  B1-transport alignment (engineering 1), B2 (formalization 3),
  B4 (formalization 3, code-only factoring risk research 9 if
  rich form fails), cost_nonconstant (engineering 1),
  T7-sim/agree (loop_02: 3+3). Total prep open weighted 17-23,
  explicitly off the v3 critical path.

## 5. KERNEL

Wrapper build (`lean-build-slot.ps1`, owner transfer-decomp):
BUILD-END EXIT=0, all axiom prints standard trio or none,
0 sorryAx. Disclosed defects fixed in-file during this loop:
(a) mine: `exists_onImage_retraction` choose_spec elaboration
(fixed via `h.choose_spec` with named existence proof) and
`bridgeDataOnImageReplay_of_fields` theorem-vs-def for data
return; (b) concurrent sister Sec. 10 (loop_transfer_t7sim_01,
appended to this file in the same tree): `IterateToSingleField.
agree_iter` concluded raw code `y` where `T7SimRuns` expects
`outOfCode y` -- minimal fix parameterizes the field by
`outOfCode` and concludes `some (outOfCode y, q)`; and a
`ring` after a goal already closed by `simp only` in
`t7fuel_poly_of_bounds` -- removed. Sister records
(loop_transfer_t7sim_01.md, loop_transfer_t4bind_01.md) remain
their rooms' to commit; this commit lands the shared lean file
green including their Sec. 10 glue. No sister statement's
mathematical content was otherwise altered.

## 6. REFINED FRONTIER

1. `CodingInjectiveHyp (progAll acode)` -- 1-loop formalization,
   unlocks progAll on-image B0.
2. B1 transport alignment equation (decode query read-off).
3. B2 integer evaluator for Circ (construction, formalization).
4. B4 status at fuelOf-clock (rich vs code-only factoring).
5. T7-sim/T7-agree post-bump with T2 data (statements ready).
None gates `bridge_equiv_prog_instance_v3`. No P=NP/P!=NP claim,
no lower-bound claim. Sister files read only.
