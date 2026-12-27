# Loop frontier_tierc_18: SETTLEMENT / FRONTIER-LINK — attempt `TierC17Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; uniform relabel, everything discharged except the one named field

DECIDES: whether the genuine residue left by tierc-17 — `TierC17Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC18.lean`, namespace `FrontierTierC.TierC18`, importing only in-repo TierC17/TierC15/TierC13/TierC4/TierC3/TierC2) via the serialized slot (owner tierc-18). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-17 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC17Sharp G`; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-17/tierc-16 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC18Sharp G := ¬ G satCircuit` (proved iff to `TierC17Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file (relabeling, wiring, honesty, trichotomy, reflection, joint separation) and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge (as in tierc-17)

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC17 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC18Sharp G`. As in tierc-17, no vacuous `True` marker theorem is included; the vacuity calibration is recorded only in comments and downstream files.

### 2. The hardness witness (discharged, conditional on the named field)

`TierC18Sharp G := ¬ G satCircuit` (defined here; `sharp18_iff_sharp17` proves it is exactly `TierC17Sharp G`). With it, all discharged: tied hardness of the candidate (`sharp18_imp_tiedHardness_sat`, TierC4 `tiedHardness_of_not_poly` + TierC15 `satCircuit_bitLenPoly` via TierC17), `CircuitCountTiedHardness satCircuit K` (`sharp18_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp18_imp_genuine_instance_sat`), the restricted trichotomy composition (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp18_iff_tiedHardness_sat` for `1 ≤ K`): the field is exactly tied hardness. The full witness is assembled in `consume_all_sat` — sharp field + the inhabited chain, with **no remaining chain hypothesis**.

### 3. The honesty wiring (discharged)

`runtimeOfClass G` is honest unconditionally (`runtimeHonest18`, TierC4 `runtimeOfClass_honest`). The identification package `TierC18ID G` (proved iff to `TierC17ID G`, `id18_iff_id17`) projects to binary-runtime adequacy (`id18_imp_adequate`), the FP-easy majority count (`id18_imp_adm`) and the value-faithful witness `2^(n-1)` (`id18_imp_exp`). At the exhibited class, `BitProgClass` adequacy/honesty is TierC13 (`bitProgClass_honest18`). The output-size discharges are replayed (`satCircuit_bitLenPoly18`, `satCircuit_bitLen_le18` pinning exponent 1 for the `1 ≤ K` reflection): hardness can only come from non-computability, i.e. from the named field.

### 4. The joint separation shape + trichotomy (discharged)

`TierC18Joint G := TierC18ID G ∧ TierC18Sharp G` (proved iff to `TierC17Joint G`, `joint18_iff_joint17`) yields the genuine separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat18`) and the restricted trichotomy at the candidate exhibit (`joint_trichotomy_sat18`). Full record: `tierc18_verdict`.

### 5. Calibration (discharged)

The sharp conjunct alone is meaningless without the identification: it holds at the empty class (`sharp18_empty`) and tied hardness is inhabited there (`tiedHardness_empty18_sat`), but the empty class fails `TierC18ID G` (`not_id18_empty`) and hence the joint (`not_joint18_empty`). No parity argument is claimed for the candidate — tierc-14's halfSwap parity was specific to majPred. No `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency oleans first via wrapper: `FrontierTierC17.olean` built via wrapper (`lake env lean -R . FrontierTierC17.lean -o FrontierTierC17.olean`, owner tierc-18, EXIT=0) and copied into `.lake/build/lib/lean` (the lake search path); TierC16 and earlier oleans already present.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-18 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierTierC18.lean"` → `BUILD-END owner=tierc-18 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc18_verdict`): `cnfChain_inhabited` has no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-17, `TierC17Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), while the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC18Sharp G := ¬ G satCircuit` (proved iff to `TierC17Sharp G`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest18`, `id18_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat18`), the joint separation shape (`joint_separation_sat18`), and the reflection index (`sharp18_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is the conjunction `TierC18Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp18_imp_circuitCountTiedHardness_sat` (tierc-18) conditional on the named `TierC18Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **DISCHARGED at `P := BitProgClass`** (tierc-14). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**; see tierc-13.
* `TierC13ID G` (tierc-13) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∃ est, G est ∧ BitProgClass est`. Compatibility discharged (`id13_imp_exp` / sanity); **REFUTED as a faithfulness claim for genuine FP (tierc-14)**: `admCircuit ∈ genuine FP` but `∉ BitProgClass`, so `BitProgClass ⊊ FP` strictly.
* `TierC13Sharp` (tierc-13) — **CLOSED as a statement (tierc-14, discharged by parity); REFUTED as #P-hardness** (expressiveness gap; the exhibit is FP-easy).
* `TierC15Sharp G` / `TierC15ID G` / `TierC15Joint G` (tierc-15) — **SUPERSEDED (tierc-16) by `TierC16Sharp G` / `TierC16ID G` / `TierC16Joint G` (proved iff)**; the candidate `satCircuit` (monotone 3-CNF counting) with output size discharged and provably distinct from `admCircuit` is unchanged. All reductions (sharp → tied hardness → circuit-count tied hardness → trichotomy, chain consumption, reflection iff) discharged.
* `TierC16Sharp G` / `TierC16ID G` / `TierC16Joint G` (tierc-16) — **SUPERSEDED (tierc-17) by `TierC17Sharp G` / `TierC17ID G` / `TierC17Joint G` (proved iff)**; the Mint56 cited chain discharged as written (identity witness, vacuous) is replayed. All reductions discharged.
* `TierC17Sharp G` / `TierC17ID G` / `TierC17Joint G` (tierc-17) — **SUPERSEDED (tierc-18) by `TierC18Sharp G` / `TierC18ID G` / `TierC18Joint G` (proved iff)**; the Mint56 cited chain discharged as written (identity witness, vacuous) is replayed. All reductions discharged.
* `TierC18Sharp G` / `TierC18ID G` / `TierC18Joint G` (tierc-18) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit)**: the named field restated with the chain discharge replayed. All reductions are discharged (`consume_all_sat`, `runtimeHonest18`, `trichotomy_sat`, `joint_separation_sat18`, `sharp18_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, replayed at tierc-17 and tierc-18.**

Pathmap addendum (this room): the tierc-17 genuine residue `TierC17Sharp G := ¬ G satCircuit` is relabeled `TierC18Sharp G` (proved iff, `sharp18_iff_sharp17`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. All reductions are discharged conditional on it: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat18`), the honesty wiring (`runtimeHonest18` unconditional, `id18_imp_adequate` from `TierC18ID G`, `bitProgClass_honest18` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat18`), and the reflection index (`sharp18_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC18Joint G`. No P=NP/P!=NP claim.
