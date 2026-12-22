# Loop bridgeequiv_05 (FINAL INSTANCE): B4 v4, zero remaining hypotheses

DECIDES: the final-instance alignment dispositions (G1/G2/G4,
hierarchy-step transfer direction), the exact statement of
bridge_equiv_prog_instance_v4, and the v4 discharge table mapping
each v3 hypothesis to the banked theorem that discharges it.
HOURS: one final-instance pass (sections 18-20 appended to
lean/BridgeEquivShadow.lean; clone module imported in-repo;
sister files read only).
PRIOR CASE: loop_bridgeequiv_04 (56b76be4, v3 skeleton),
loop_transfer_t4bind_03 (0514f07c: tierAPinHypV3_postBump,
t4SepACC0Thr_postBump), loop_frontierlockstep_06 (25de0394 bump,
8874dd45 evidence), loop_synthesis_verdict_01 (rulings S1-S4,
triggers T-PIN-BUMP / T-T4BIND / T-SYNTH).
ANALOGUE: n/a (application of banked theorems; no new mathematics).
LIMIT: no P=NP claim and no P!=NP claim beyond the exact conjunct
statements proved below. The synthesis flip (P2) is the synthesis
room's next loop; this record does not perform it.
SCOPE LABEL: P VS NP VERDICT chain item B4, final instance form.
Tier A label preserved on the SepACC0Thr conjunct (its content is
the imported clone endpoint at Tier A, transported).

QUESTION (effect terms): after the bump (25de0394) and t4bind_03
execution (0514f07c), can the v3 skeleton be closed with zero
remaining hypotheses by instantiating its parameters at the clone
forms and applying the banked post-bump theorems?

DOMAIN CENSUS (actors: alignment fields G1/G2/G4, hierarchy step,
pin bundle, decider field, two clone endpoints; currencies:
hypothesis counts before/after, axiom sets):
- Before: bridge_equiv_prog_instance_v3 hypotheses htierA
  (TierAPinHypV3: bump fields slot437/thrImportable437/
  formalPapers437 + decider field) and htransfer
  (AccThrSepTransferHyp.transfer), over abstract parameters.
- After: both constructed in-file (tierAPinHypV3_postBump replay,
  accThrSepTransferHyp_clone_postBump via hierarchy step);
  final theorem statement existentially binds the witnesses,
  so the hypothesis count is zero.
- Alignment fields: G1 cast, G2 predicate pair, G4 evalSat
  alignment, plus the transfer/hierarchy-step equivalence.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: the v3 conditional instrument is now
run at the clone instantiation instead of redescribed. Fig 8
:40-42: pre-bump Tier A remaining was budget/pin (remedy: bump,
landed); no underivability residual remains in this chain. Fig 5
:65-66: the residual evalSatT form was bound as an ordinary term
(guarded conjunction at witness epsilon0) and discharged by
instantiation, refusable by the same test (it passed).

## ALIGNMENT DISPOSITIONS (section 18)

- G1 (language cast): LangT := Language Bool, cast f := id;
  surjectivity discharged constructively (surjective_id').
  No coding retraction occurs (S2: B0 on-image suffices; the
  prior on-image B0 instance progMinBridgeOnImage is unchanged).
- G2 (predicate pair): PredPairIdHyp at f := id, clone coercion
  (fun L => (L : Set (List Bool))), clone predicates
  (fun s => s in NQuasiP encBits) and (fun L => L in ACC0Thr),
  discharged by predPairIdHyp_rfl fields (rfl/rfl), recorded as
  predPairIdHyp_clone. Transport theorem sep_of_cast_of_predPairId
  (replayed) + sepACC0Thr_cast_id_iff (Iff.rfl at id/beta) map
  the clone conclusion onto v3's SepACC0Thr conjunct form.
- G4 (evalSat alignment): CHECK against v3. v3's evalSatT is an
  abstract parameter of bridge_equiv_prog_instance_v3, so there
  is no mismatch to reconcile definitionally: the final instance
  instantiates evalSatT := fun c => cloneGuard9 epsilon 0 c and
  evalRaw9 1 c (conjunction), and alignment holds by
  evalSatAlignHyp_rfl at that instantiation
  (evalSatAlignHyp_clone). Recorded explicitly as the final
  instance's parameter choice. Residual verbatim (from
  t4bind_03, unchanged): evalSatT = fun c => cloneGuard9
  epsilon0 0 c and evalRaw9 1 c where epsilon0 is the witness
  from exists_accThrSAT_decider 1 0, quantified in the final
  statement and chosen in its proof.
- Transfer direction: transfer_iff_hierarchyStep replayed
  (TransferDecompShadow exactness); htransfer built as
  transfer_of_hierarchyStep applied to the step
  (fun hall _ => sepACC0Thr_clone_postBump hall), i.e. the
  hierarchy-step direction with the decider premise vacuous
  from the proved separation. (The constant-transfer term is
  definitionally this composite; the step form is kept to match
  the banked decomposition bookkeeping.)

## V4 DISCHARGE TABLE (v3 hypothesis -> banked discharge)

| v3 hypothesis | discharged by |
|---|---|
| htierA.bump.slot437 (slotOk at True) | tierAPinHypV3_postBump (replayed; outcome at True per bump evidence 25de0394/8874dd45) |
| htierA.bump.thrImportable437 (thrOk at True) | tierAPinHypV3_postBump (same; ThrCheck EXIT=0 both endpoints) |
| htierA.bump.formalPapers437 (fpOk at True) | tierAPinHypV3_postBump (same; PaperLib rename rev in manifest) |
| htierA.decider (AccThrDeciderHyp at evalSat eps0-form) | decider9_of_clone 1 0 via accThrDecider_of_guardedDep over guardedShape9_of_clone (clone exists_accThrSAT_decider imported) |
| htransfer (AccThrSepTransferHyp.transfer) | accThrSepTransferHyp_clone_postBump via transfer_of_hierarchyStep from sepACC0Thr_clone_postBump (G1+G2 transport of imported not_forall_NQuasiP_mem_ACC0Thr) |
| parameters CircT/inputLenT/evalSatT | instantiated: CircT9 = Sigma n, AccThrCircuit n 1; inputLenT = Sigma.fst; evalSatT = guarded conjunction at epsilon0 (G3/G4 rfl forms, section 18) |
| parameters LangT/memNQuasiPT/memACC0ThrT | instantiated: Language Bool; clone lambda predicates (G1/G2 above) |
| B1/B3/B0/slots (eq02-04) | unchanged discharges (sufficientFuel_prog, progAll slot at fuelOf, checkerOf_qBridge both grades, on-image B0, concrete slots) |

Final theorem (section 20), statement head verbatim shape:
bridge_equiv_prog_instance_v4 : exists (eps : Real) (htierA :
TierAPinHypV3 CircT9 Sigma.fst (fun c => cloneGuard9 eps 0 c and
evalRaw9 1 c) True True True) (htransfer :
AccThrSepTransferHyp CircT9 Sigma.fst (fun c => cloneGuard9 eps
0 c and evalRaw9 1 c) (Language Bool) (clone NQuasiP lambda)
(clone ACC0Thr lambda)), (size emptiness at
bridgeCandidateSize) and (steps emptiness at
bridgeCandidateSteps) and ConsumedForcedShape
bridgeCandidateConsumed and SepACC0Thr (Language Bool) (clone
lambdas) and (B3 consequence for progMinBridgeOnImage.Qb).
Zero hypotheses; proof applies bridge_equiv_prog_instance_v3 to
the constructed witnesses.

Scope rulings disposition (S1-S4, synthesis doc): S1 Tier A
suffices for this chain (the Sep conjunct is the Tier A clone
endpoint, imported); S2 B0 on-image suffices (progMinBridgeOnImage
unchanged, no global coding anywhere in the final theorem);
S3 TC0 carried as Tc0OpenHyp sister-side, untouched here;
S4 GAP_LAZY_GENERAL_V3 optional-scope, no consumer in this chain
(progAll discharge recorded section 15; V3 remainder stands as
named hypothesis in eq04 form, not consumed by v4).

## DOPPLER FIELDS

- build: powershell -ExecutionPolicy Bypass -File
  lean-build-slot.ps1 -Mode Run -Owner bridgeequiv -Command
  "lake env lean BridgeEquivShadow.lean" (serialized slot,
  v4.37.0 pins post-bump).
- result: EXIT=0; final theorem axioms [propext,
  Classical.choice, Quot.sound]; 0 sorryAx.
- hypotheses_before: htierA (TierAPinHypV3) + htransfer
  (AccThrSepTransferHyp), abstract parameters x9.
- hypotheses_after: none (witnesses existentially bound in
  statement; epsilon0 residual named verbatim above).
- clone_imports: Mathlib.Analysis.SpecialFunctions.Pow.Real;
  CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr.
- alignment_residual: evalSatT epsilon0 guarded-conjunction
  instantiation (parameter choice, Iff.rfl; no field remains).
- claim_boundary: five conjuncts exactly as stated; no P=NP or
  P!=NP claim beyond them; synthesis flip (T-SYNTH/P2) is the
  synthesis room's next loop.

## VERDICT

B4 FINAL INSTANCE (chain item B4): bridge_equiv_prog_instance_v4
kernel-proved with zero remaining hypotheses, standard trio
axioms, via the build-slot wrapper at v4.37.0 pins. Alignment
closed at G1 (id cast), G2 (rfl predicate pair), G4 (instantiated
guarded conjunction, residual epsilon0 form recorded verbatim);
htransfer built through the hierarchy-step direction from the
imported clone separation endpoint. No P=NP or P!=NP claim beyond
the exact conjuncts proved. Sister files read only.

Closures searched: full file kernel-green including sections
18-20 and the imported clone graph (targeted module olean from
t4bind_03 execution reused via lake env). Not searched: synthesis
P2 protocol (synthesis room); whole-repo v4.37 build beyond the
critical set (sister lockstep records); TC0 (S3, untouched).
