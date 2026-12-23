# Loop transfer_decomp_05 (Phase 2 fortify): B2 discharged at field-statement level (constructed costA) + independent-evaluator residual named; B4 factoring counterexample + conditional factored-separated assembly; progAll-witness assembly table

DECIDES: dispositions of B2 (`costA_bool`, BridgeTransferShadow:216-217)
and B4 (`status`, :233-234) at the progAll witness: B2 proved
outright at field-statement level with scope note and named
stronger residual; B4 factoring refuted for arbitrary decode
(kernel counterexample) and proved conditional on injectivity
via snd-irrelevant decode, assembled factored-separated
conditional on SeparatedClock witness; updated progAll-witness
field table with every hypothesis verbatim.
HOURS: one census (B2 context :72/:431, B4 :233-234/:157-169),
Secs. 16-18 append, streamed wrapper builds.
PRIOR CASE: loop_transfer_decomp_03 (B2Field/B4Field bound,
audit table), loop_transfer_decomp_04 (B1 transported
conditional; counterexamples method), loop_transfer_t7sim_01
(Sec. 13 coexisting), bump 25de0394 / t4bind_03 / bridgeequiv_05
banked per brief, not revisited. Injectivity (loop_21, sister
session) NOT assumed anywhere below.
ANALOGUE: BridgeInstShadow clamped evaluator
(`algCostBridge_bool`, BridgeTransferShadow:431) as the intended
independent B2 shape; replay name only.
LIMIT: no verdict relitigation, no P=NP/P!=NP claim beyond banked
v4 conjuncts, no lower-bound claim, no BridgeData instance claimed
unconditionally. Scope label: Phase 2, gap item 1 remainder
(BridgeData B2/B4 prep).

QUESTION (effect terms): can B2 be discharged at the progAll
witness, or is it genuinely open? Does fuelOf∘decode factor
through the code alone (B4 code-only disjunct), and under exactly
which named hypotheses does the full on-image BridgeData assemble?

DOMAIN CENSUS (actors: costO/costA pair, clock beta=fuelOf∘decode,
decode variants; currencies: kernel theorems Secs. 16-18,
verbatim field statements):
- B2: BridgeTransferShadow:216-217, status :72, concrete sister
  form :431, :448-452.
- B4: :233-234, RichPad :157-159, SeparatedClock :165-169.
- Sec. 10 decode construction + CodingInjectiveHyp (loop_03);
  Sec. 15 transported B1 (loop_04); Sec. 13 t7sim residuals.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: B2 assembly reuses the returning costO instrument
  (decode Int→Bool) rather than describing an evaluator.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: B4 factoring failure is a construction fact
  (counterexample kernel-proved), not budget; the corrected
  decode choice is in-closure conditional on injectivity.
  Independent algebraic evaluator is go-outside (new construction).
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: AlgEvalAgreementHyp binds the stronger B2 reading
  as an ordinary named term, separable from the discharged
  field equation.

Triangulation of the header: triangulated (Fig 6/8/5).

## 1. B2 DISPOSITION: DISCHARGED at field-statement level; stronger reading named OPEN

Verbatim (BridgeTransferShadow:216-217):
`costA_bool : ∀ (O : Alg → Bool) A, costA (fun a => if O a then (1 : Int) else 0) A = costO O A`.

Checked carefully against progAll_tmCost: B2's equation mentions
only costO/costA, no tmCost -- progAll results neither prove nor
refute it, and are not used. Discharge (Sec. 16):
`costAOfCostO costO := fun OA A => costO (fun a => OA a != 0) A`
and `b2Field_of_costO : B2Field Alg costO (costAOfCostO costO)`
-- proof by cases on O a: `(if O a then 1 else 0) != 0 = O a`.
Unconditional, every costO, hence progAll witness. No
counterexample exists at field level: costA is widowed data
chosen by the instantiator, and this choice satisfies the sole
field equation.

Scope honesty (load-bearing): the constructed costA is costO
postcomposed with decoding, not an independent algebraic
evaluator. The intended content behind sister status "OPEN for
circuits" (:72) is the clamped independent evaluator
(BridgeInstShadow `algCostBridge_bool`, :431). That stronger
reading is bound as `AlgEvalAgreementHyp Alg costO costA`
(field: same agreement equation for an independently given
costA) and remains OPEN-LEAN formalization (replay AevalC shape
for Circ/progAll costO). The banked v4 chain consumes neither
form (B2 absent from MinBridgeDataOnImage).

## 2. B4 DISPOSITION: factoring FALSE arbitrary-decode; conditional factored form proved

Verbatim (BridgeTransferShadow:233-234):
`status : RichPad beta ∨ ∃ κ : OCode → Nat, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ`
at progAll witness `beta p = fuelOfC (decodeC p)`.

- Counterexample (kernel): `beta_not_codeOnly_counterexample`
  -- ∃ fuelOfC decodeC, (∀c, decodeC (c,0)=c) ∧
  ¬∃κ, ∀p, fuelOfC (decodeC p) = κ p.1, at CircT=OCode,
  progC=id, decode second-component-sensitive
  (beta (zero,0)=0 ≠ 1=beta (zero,1); simp/decide).
  So decode_encode alone does NOT save factoring: second-
  component dependence of decode is a real obstruction.
- Corrected decode (kernel): `beta_codeOnly_of_injective` --
  conditional on `CodingInjectiveHyp CircT progC` (named,
  loop_21 outcome NOT assumed), the snd-irrelevant modification
  `decode' p := decode (p.1, 0)` of Sec. 10's on-image decode
  satisfies decode_encode at 0 and factors:
  `fuelOfC (decode' p) = κ p.1` with
  `κ code := fuelOfC (decode (code, 0))`, by rfl.
- Status glue: `b4Field_of_factored_separated`
  (factoring + SeparatedClock κ ⇒ B4Field; SeparatedClock
  witness named OPEN) and loop_03 `b4Field_of_richPad`
  (rich route conditional on RichPad beta, OPEN at fuelOf clock).

## 3. ASSEMBLY TABLE (progAll witness, updated)

`progAllBridgeDataOnImage_of_namedFields` (Sec. 18): given
decode'/κ with hdec' (decode_encode at 0) + hfac (factoring),
hexact (progAll_tmCost shape), horacle (funext read-off at
decode'), hcost (cost definition), huniv, hfnotQ, hcostnc,
hchk (CheckerOf = T7), hsep (SeparatedClock κ named OPEN):
Nonempty BridgeDataOnImageReplay, with B2 discharged outright
inside (costAOfCostO), hf_cheap/hf_nonzero/two_algs discharged
(loop_03), B4 via factored-separated.

| field | disposition | named hyps consumed |
|---|---|---|
| B0 global | OPEN (refuted for prog coding; progAll unproved either way) | -- |
| B0 on-image | conditional DISCHARGED (Sec. 10/17 decode) | CodingInjectiveHyp |
| B1 tm_grounded | conditional DISCHARGED (Sec. 15 on decode') | hdec', horacle, hexact (banked shape), hcost |
| B2 costA_bool | DISCHARGED outright (field level, Sec. 16) | none (costA constructed) |
| B2 strong (AlgEvalAgreementHyp) | OPEN-LEAN | independent evaluator construction |
| B3 checker | = T7 (loop_02/04: clone instance discharged; progAll conditional) | CheckerOf Qb (hchk), ProgAllCloneAlignHyp |
| B4 status | conditional DISCHARGED factored-separated | hfac (via injectivity), hsep SeparatedClock κ |
| universal / hf_notQ / cost_nonconstant | OPEN-LEAN named hyps | huniv, hfnotQ, hcostnc |
| hf_cheap / hf_nonzero / two_algs | DISCHARGED (loop_03) | none |

Residual named fields verbatim: CodingInjectiveHyp; horacle
funext form at decode'; AlgEvalAgreementHyp; ProgAllCloneAlignHyp
(loop_04); SeparatedClock κ witness; huniv/hfnotQ/hcostnc;
StepsCodeField/OutCodeField (Sec. 13 sister, unchanged).

## 4. DOPPLER FIELDS

- B2: N_before 1 open lump -> N_after 0 open at field level +
  1 named stronger residual (AlgEvalAgreementHyp). Net +1 closed.
  Depth: field-table -> construction stratum. error_named: yes
  (independent-evaluator gap named, not hidden by construction).
- B4: N_before 1 open (factoring tension prose) -> N_after
  factoring DISPROVED arbitrary-decode (kernel counterexample)
  + conditional factored form proved; SeparatedClock witness
  remains 1 named open. Net: factoring question CLOSED (both
  directions kernel), status conditional. Depth: prose ->
  computed-pair stratum. error_named: yes (snd-dependence).
- Assembly: closed 1 theorem (conditional Nonempty), spawned 0.
  Critical-path weighted N unchanged (v3/v4 chain consumes none
  of B2/B4/B0-global; prep-weighted open: injectivity 3 +
  independent evaluator 3 + separated witness 3 + alignment
  residuals as loop_03/04).

CORRECTION NOTE (user, 2026-12-22, recorded per instruction):
literal P=NP settlement is the critical path; the banked v4
asserted theorem is a milestone, not the endpoint. This loop
finishes transfer_05 to its done-when and then STOPS; no
transfer_06 until main signals settlement-route relevance.
Nothing in Secs. 1-3 above relitigates the verdict.

## 5. KERNEL

Wrapper BUILD-END EXIT=0 at v4.37 pins. New theorems
(`costAOfCostO`, `b2Field_of_costO`,
`beta_not_codeOnly_counterexample`, `beta_codeOnly_of_injective`,
`b4Field_of_factored_separated`,
`progAllBridgeDataOnImage_of_namedFields`): standard trio /
none / [propext, Classical.choice]; 0 sorryAx. Iteration
disclosed: first builds failed on (i) match-based fuelOf in the
counterexample (`OCode.succ` is nullary in SlotIIAtom -- fixed
to an if-form with `OCode.left`), (ii) anonymous-argument
elaboration at the assembly's final B4Field argument (fixed by
typed `have hb4` extraction). SLOT OVERLAP
DISCLOSURE (main-session audit): this loop's wrapper acquired
the slot at 18:44 and launched lean while collapse's lean
(BothCollapseShadow, started 18:38 under its own wrapper) was
still alive -- exclusivity breached by an earlier ownerless
Release deleting collapse's lock; the patched owner-checked
Release applies to later acquisitions. Disclosed here per
audit instruction; no further launches were made by this room
while unrelated lean/lake processes were alive.

## 6. REFINED FRONTIER

1. CodingInjectiveHyp (progAll) -- loop_21 sister term; here
   consumed only as named hyp.
2. AlgEvalAgreementHyp independent evaluator (formalization).
3. SeparatedClock κ at fuelOf-factored clock (open witness).
4. horacle trace weakening; huniv/hfnotQ/hcostnc at witness.
No verdict relitigation; no P=NP claim beyond banked v4.
Sister files read only.
