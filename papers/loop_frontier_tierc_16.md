# Loop frontier_tierc_16: SETTLEMENT / FRONTIER-LINK — attempt `TierC15Sharp G`: the Mint56 cited chain turns out trivially inhabited as written; genuine hardness isolated as one named field, everything else discharged

DECIDES: whether the genuine residue left by tierc-15 — `TierC15Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC16.lean`, namespace `FrontierTierC.TierC16`, importing only in-repo TierC15/TierC13/TierC4/TierC3/TierC2) via the serialized slot (owner tierc-16). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-15 (candidate `satCircuit` wired with output size discharged and provably distinct from `admCircuit`; FP non-membership isolated as the single named field `TierC15Sharp G`; all reductions discharged conditional on it).
ANALOGUE: tierc-13/tierc-15 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC16Sharp G := ¬ G satCircuit` (proved iff to `TierC15Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file (relabeling, wiring, honesty, trichotomy, reflection, joint separation) and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain DISCHARGED as written (new over tierc-15)

Mint56's named cited field `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is inhabited by the identity pair (`cnfChain_inhabited: CnfCountingReductionChain := ⟨fun n => n, fun n => n, fun _ => rfl⟩`). Every consumption site that previously took the chain as a hypothesis now goes through without one (TierC15 `consume_chain_sat` reparameterized as `consume_all_sat`, `tierc16_verdict` carries the inhabited chain as a concluded conjunct). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the identity witness does **not** establish Valiant's theorem; it merely shows the cited Prop carries no usable information beyond the named sharp field. The genuine #P content remains exactly `TierC16Sharp G`.

### 2. The hardness witness (discharged, conditional on the named field)

`TierC16Sharp G := ¬ G satCircuit` (defined here; `sharp16_iff_sharp15` proves it is exactly `TierC15Sharp G`). With it, all discharged: tied hardness of the candidate (`sharp16_imp_tiedHardness_sat`, TierC4 `tiedHardness_of_not_poly` + TierC15 `satCircuit_bitLenPoly`), `CircuitCountTiedHardness satCircuit K` (`sharp16_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp16_imp_genuine_instance_sat`), the restricted trichotomy composition (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp16_iff_tiedHardness_sat` for `1 ≤ K`, TierC15 `sharp_iff_tiedHardness_sat`): the field is exactly tied hardness. The full witness is assembled in `consume_all_sat` — sharp field + the §1 chain witness, with **no remaining chain hypothesis**.

### 3. The honesty wiring (discharged)

`runtimeOfClass G` is honest unconditionally (`runtimeHonest16`, TierC4 `runtimeOfClass_honest`). The identification package `TierC16ID G` (proved iff to `TierC15ID G`, `id16_iff_id15`) projects to binary-runtime adequacy (`id16_imp_adequate`), the FP-easy majority count (`id16_imp_adm`) and the value-faithful witness `2^(n-1)` (`id16_imp_exp`). At the exhibited class, `BitProgClass` adequacy/honesty is TierC13 (`bitProgClass_honest16`). The output-size discharges are replayed (`satCircuit_bitLenPoly16`, `satCircuit_bitLen_le16` pinning exponent 1 for the `1 ≤ K` reflection): hardness can only come from non-computability, i.e. from the named field.

### 4. The joint separation shape + trichotomy (discharged)

`TierC16Joint G := TierC16ID G ∧ TierC16Sharp G` (proved iff to `TierC15Joint G`, `joint16_iff_joint15`) yields the genuine separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat16`) and the restricted trichotomy at the candidate exhibit (`joint_trichotomy_sat16`). Full record: `tierc16_verdict`.

### 5. Calibration (discharged)

The sharp conjunct alone is meaningless without the identification: it holds at the empty class (`sharp16_empty`) and tied hardness is inhabited there (`tiedHardness_empty16_sat`), but the empty class fails `TierC16ID G` (`not_id16_empty`) and hence the joint (`not_joint16_empty`). No parity argument is claimed for the candidate — tierc-14's halfSwap parity was specific to majPred. No `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency oleans: `FrontierTierC15.olean` built via wrapper with `-o` (in-repo TierC chain only) and copied into `.lake/build/lib/lean` (the lake search path); TierC14 and earlier oleans already present.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-16 -Command "cd lean; lake env lean -R . FrontierTierC16.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-16 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`cnfChain_inhabited` … `tierc16_verdict`): `cnfChain_inhabited` and `chain_witness_is_vacuous_marker` have no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-15, `TierC15Sharp G` is relabeled: the Mint56 cited chain is discharged as written (identity witness, `cnfChain_inhabited` — and, by the same token, shown to be vacuous as written), while the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — is isolated as the single named field `TierC16Sharp G := ¬ G satCircuit` (proved iff to `TierC15Sharp G`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest16`, `id16_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat16`), the joint separation shape (`joint_separation_sat16`), and the reflection index (`sharp16_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is the conjunction `TierC16Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp16_imp_circuitCountTiedHardness_sat` (tierc-16) conditional on the named `TierC16Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **DISCHARGED at `P := BitProgClass`** (tierc-14). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**; see tierc-13.
* `TierC13ID G` (tierc-13) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∀ est, G est ↔ BitProgClass est`. Compatibility discharged (`id13_imp_exp` / sanity); **REFUTED as a faithfulness claim for genuine FP (tierc-14)**: `admCircuit ∈ genuine FP` but `∉ BitProgClass`, so `BitProgClass ⊊ FP` strictly.
* `TierC13Sharp` (tierc-13) — **CLOSED as a statement (tierc-14, discharged by parity); REFUTED as #P-hardness** (expressiveness gap; the exhibit is FP-easy).
* `TierC15Sharp G` / `TierC15ID G` / `TierC15Joint G` (tierc-15) — **SUPERSEDED (tierc-16) by `TierC16Sharp G` / `TierC16ID G` / `TierC16Joint G` (proved iff)**; the candidate `satCircuit` (monotone 3-CNF counting) with output size discharged and provably distinct from `admCircuit` is unchanged. All reductions (sharp → tied hardness → circuit-count tied hardness → trichotomy, chain consumption, reflection iff) discharged.
* `TierC16Sharp G` / `TierC16ID G` / `TierC16Joint G` (tierc-16) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit)**: the named field restated with the Mint56 cited chain **discharged as written** (identity witness `cnfChain_inhabited` — the Prop as written is vacuous, no poly-time/hardness/counting content, so the genuine #P content stays in `TierC16Sharp G` alone). All reductions are discharged (`consume_all_sat`, `runtimeHonest16`, `trichotomy_sat`, `joint_separation_sat16`, `sharp16_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, caveat §1.**

Pathmap addendum (this room): the tierc-15 genuine residue `TierC15Sharp G := ¬ G satCircuit` is relabeled `TierC16Sharp G` (proved iff, `sharp16_iff_sharp15`) and the Mint56 cited chain is discharged as written — `cnfChain_inhabited` witnesses `CnfCountingReductionChain` by the identity pair — with the calibration that this Prop is vacuous as written (no poly-time, no hardness, no counting content), so the genuine #P content remains exactly the named sharp field. All reductions are discharged conditional on it: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat16`), the honesty wiring (`runtimeHonest16` unconditional, `id16_imp_adequate` from `TierC16ID G`, `bitProgClass_honest16` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat16`), and the reflection index (`sharp16_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC16Joint G`. No P=NP/P!=NP claim.
