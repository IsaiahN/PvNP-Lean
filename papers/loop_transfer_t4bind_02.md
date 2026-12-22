# Loop transfer_t4bind_02: pre-bump discharges G1-G4/G7 + post-bump binding script

DECIDES: per-gap dispositions for G1-G5/G7 as conditional
theorems in `lean/TransferT4BindShadow.lean` (appended sections
6-8), the modulus `>=2` accounting (which route needs it), the
explicit G4 composition with banked T1/T6, and the ready-to-
instantiate post-bump binding theorem `t4Bind_postBump`.
HOURS: census (loop_01 file + TransferDecompShadow sections
1/8 + clone endpoint reads banked in loop_01), one append to
the shadow file, one serialized kernel build.
PRIOR CASE: loop_transfer_t4bind_01 (02eaee3d: skeletons
`t4Bind_uncond`/`t4Bind_cond`, gaps G1-G5/G7 named); rulings
S1 (Tier A suffices), S2 (B0 on-image; no global-coding gap),
TC0 carried (`Tc0OpenHyp`). REMAINING_TASKS B4 context.
ANALOGUE: none needed; Tier A direct route is the deliverable.
LIMIT: no P=NP claim, no P!=NP claim, no lower-bound claim
beyond the conditional `SepACC0Thr` form. P VS NP VERDICT
chain T4.

QUESTION (effect terms): can every pre-bump mapping gap be
discharged now conditional on named fields, so the post-bump
loop is pure field inhabitation (pin bundle + clone endpoint)?

## TETHER (primary, verbatim, before verdicts)

- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
  Use here: each gap is bound as an ordinary named conditional
  theorem/field (`PredPairIdHyp`, `EvalSatAlignHyp`,
  `PostBumpFields`), refutable by name at the bump loop.
- Fig 8 :40-42 "Unreachable-at-budget: the term is already in
  the closure and was not found, so the remedy is more search,
  not another atom." Use here: G1-G4/G7 residues are
  instantiation-only (already in the closure via the banked
  `rfl` forms); only G5 (conditional route) is genuine
  packaging work, and it is also already formalized upstream.
- Fig 6 :32 "improved from a worse instrument already returning
  something." Use here: G4 composition reuses the returning
  T1/T6 instrument (`accThrDecider_of_guarded`, replayed) rather
  than a described guard proof.

Triangulation: triangulated (three distinct lines, low overlap).

## 1. PER-GAP DISPOSITIONS (all in TransferT4BindShadow sections 6-8)

- **G1 language cast — DISCHARGED conditional, `rfl` at
  instantiation.** Named field: cast `f : LangT -> LangC`
  (`LangC` := clone `Language Bool`) + surjectivity.
  `sep_of_cast_of_predPairId` transports the clone conclusion
  along any surjective cast; `surjective_id'` discharges the
  field at `LangT := LangC`, `f := id` (the post-bump form).
  The `(L : Set (List Bool))` coercion is the abstract `coe`
  parameter; at instantiation `coe := fun L => (L : Set (List Bool))`.
- **G2 predicate pair — DISCHARGED conditional on
  `PredPairIdHyp`, `rfl` at lambda instantiation.** Named
  fields: definitional equalities
  `memNQuasiPT = fun L => inNQP (coe (f L))` and
  `memACC0ThrT = fun L => cloneACC (f L)`. `predPairIff_of_id`
  gives the pointwise iff's; `predPairIdHyp_rfl` inhabits the
  field by `⟨rfl, rfl⟩` at the lambda predicates. Repo-side
  props stated: `memNQuasiPT`/`memACC0ThrT`
  (BridgeEquivShadow:724-725); clone-side:
  `inNQP (coe L)` / `cloneACC L` abstracting
  `(L : Set (List Bool)) ∈ NQuasiP encBits` / `L ∈ ACC0Thr`.
- **G3 inputLenT — DISCHARGED definitionally, no field.**
  `decider_sigma_fst_iff` (`Iff.rfl`): clone `Sigma.fst`
  (ThrWitnessVerifier:111) and `fun c => c.1` are the same
  function on `Σ n, Circ n`; `runtime_sigma_fst_eq` (`rfl`):
  cloned runtime bound at `Sigma.fst` is syntactically the
  repo bound. Recommended post-bump instantiation:
  `inputLenT := Sigma.fst`, matching the clone verbatim.
- **G4 eval/guard folding — DISCHARGED conditional on one
  named alignment field.** Explicit composition in
  `sep_of_guarded_align`: replayed
  `accThrDecider_of_guardedT4` (TransferDecompShadow:387-412,
  T1 folding + T6 junk extension, copied proof) →
  `accThrDecider_transport_evalSat` along the alignment iff →
  `HierarchyStepHyp.step`. Residual field `EvalSatAlignHyp`
  (`evalSatT c ↔ guarded c ∧ evalSatRaw c`): DISCHARGED by
  `evalSatAlignHyp_rfl` (`Iff.rfl`) at
  `evalSatT := fun c => guarded c ∧ evalSatRaw c`, with clone
  instantiation `guarded c := c.2.topDepth ≤ d ∧
  encLen ≤ 2^(c.1^ε)`, `evalSatRaw c := ∃ x, c.2.eval m x 0`
  (ThrSAT:766-768 conjunction form). No residual alignment eq
  beyond this iff exists.
- **G5 decider → ∀m≥2 HasFast — REMAINS named (conditional
  route only).** `DeciderToFastHyp` (loop_01) unchanged;
  consumed by `t4Bind_postBump_cond`. Direct route does not
  need it.
- **G7 modulus ≥2 — DISCHARGED; enters ONLY on the conditional
  route.** `fast_ge_two_of_all` (weakening, pure logic) +
  `cloneSepCond_of_allModulus`. Direct route:
  `hierarchyStep_of_cloneUncond_modulusFree` — the unconditional
  endpoint's internal proof discards the `2 ≤ m` component
  (`⟨m, -, hLm⟩`, NQuasiPNotACC0Thr:207) and applies the
  all-moduli decider at the containment's modulus (:185-187);
  no `≥2` hypothesis occurs at any binding site on this route.

S2 audit (unchanged from loop_01): no field above quantifies
over codings or needs surjectivity of a coding `encode`; the
only surjectivity is of the language cast `f`, discharged by
identity. No global-B0 assumption anywhere.

## 2. POST-BUMP BINDING SCRIPT

`PostBumpFields` (section 8) bundles: `htierA`, `cast_surj`,
`predId`, `halign`, `guardedDecider`, `cloneUncond`
(DEFERRED-TO-BUMP: imported `not_forall_NQuasiP_mem_ACC0Thr`).

- **`t4Bind_postBump`** (direct route; the post-bump theorem):
  `PostBumpFields … → SepACC0Thr LangT memNQuasiPT memACC0ThrT`,
  proof term `sep_of_cast_of_predPairId F.cast_surj F.predId
  F.cloneUncond`.
- `t4Bind_postBump_cond`: same conclusion via G5 + conditional
  endpoint (fallback if the unconditional cone is blocked).
- `deciderAtEvalSatT_of_postBump`: the bundle's G4 discharge
  landing exactly on `TierAPinHypV3.decider`'s type.

Remaining named fields at the bump loop, exactly: (i) pin
bundle interior (`slot437`/`thrImportable437`/`formalPapers437`
at v4.37 + `decider` — the latter now reduced by G4 form to
guarded-shape inhabitation), (ii) clone endpoint import.
Everything else in the bundle is `rfl`-inhabitable today
(`surjective_id'`, `predPairIdHyp_rfl`, `evalSatAlignHyp_rfl`).

## 3. DOPPLER FIELDS

- N_before (loop_01 census): 7 gaps with definitional parts
  pre-proved; post-bump work = instantiation + endpoint.
- N_after: G1,G2,G3,G7 DISCHARGED (conditional theorems +
  `rfl` inhabitation forms in-file); G4 DISCHARGED conditional
  on the single alignment iff (itself `rfl`-inhabitable); G5
  remains the only named formalization field, conditional
  route only. Open non-definitional terms post-bump: pin
  interior + clone endpoint (2, both scheduled by the bump
  loop itself, not binding work).
- Net shift: binding-work terms 7 → 1 (G5, optional route);
  closed this loop: 5 gap discharges + 3 post-bump theorems.
- Depth: implication stratum → field-inhabitation stratum.
- error_named: yes. Binding failing term: G5 if the
  unconditional endpoint's import cone is blocked at the bump
  (else none in binding scope). ETA: 0 loops pre-bump
  remaining; bump loop executes the script.

## 4. KERNEL

`lake env lean TransferT4BindShadow.lean` via build-slot
wrapper (`-Owner transfer-t4bind`): EXIT=0. Axiom prints for
all section 6-8 theorems: no axioms for `predPairIff_of_id`,
`sep_of_cast_of_predPairId`, `surjective_id'`, `predPairIdHyp_rfl`,
`fast_ge_two_of_all`, `cloneSepCond_of_allModulus`,
`evalSatAlignHyp_rfl`; standard trio for
`decider_sigma_fst_iff`, `runtime_sigma_fst_eq`,
`hierarchyStep_of_cloneUncond_modulusFree`, `bound_nonnegT4`,
`accThrDecider_of_guardedT4`, `accThrDecider_transport_evalSat`,
`sep_of_guarded_align`, `t4Bind_postBump`, `t4Bind_postBump_cond`,
`deciderAtEvalSatT_of_postBump` —
0 sorryAx. Disclosed incidents: (i) an early draft of
`sep_of_guarded_align` contained placeholder text, replaced by
the clean composition before any build; (ii) first build
EXIT=1 on one elaboration error in `decider_sigma_fst_iff` /
`runtime_sigma_fst_eq` (unannotated `fun c => c.1` on Sigma);
fixed by annotating the lambda domain `(fun c : Σ n, Circ n =>
c.1)`, `Iff.rfl`/`rfl` unchanged; re-run EXIT=0. Deprecated
`if_pos`/`if_neg` warnings in the replayed guarded proof match
the sister file's banked form (warnings only).

## 5. REFINED FRONTIER

1. Bump loop (R1-gated): land pins, import clone endpoints.
2. Instantiate per §2 (all `rfl` fields today), apply
   `t4Bind_postBump`; fallback `t4Bind_postBump_cond` (G5).
3. Synthesis consumes the `SepACC0Thr` conjunct
   (BridgeEquivShadow:4509 form).

No P=NP or P!=NP claim, no lower-bound claim, no unconditional
separation claim. Sister/clone files read only.
