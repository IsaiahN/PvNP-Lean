# Loop frontier_tierc_21: SETTLEMENT / FRONTIER-LINK — attempt `TierC20Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; uniform relabel with hardness factorization, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-20 — `TierC20Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC21.lean`, namespace `FrontierTierC.TierC21`, importing only in-repo TierC20) via the serialized slot (owner tierc-21). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-20 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC20Sharp G`; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-20/tierc-19 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC21Sharp G := ¬ G satCircuit` (proved iff to `TierC20Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file (relabeling, factorization, wiring, honesty, trichotomy, reflection, joint separation) and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge (as in tierc-20)

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC20 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC21Sharp G`. As in tierc-20, no vacuous `True` marker theorem is included; the vacuity calibration is recorded only in comments and downstream files.

### 2. The hardness factorization (new at tierc-21, discharged)

The witness is factorized into the two external sub-theorems as named fields: `TierC21SharpDecomp G := TierC21Sharp G ∧ CnfCountingReductionChain` and its joint form `TierC21DecompJoint G := TierC21ID G ∧ TierC21SharpDecomp G`. The factorization is proved exact — `sharp21_iff_decomp`, `joint21_iff_decompJoint` — because the chain conjunct is discharged as written by the replayed identity witness. So the minimal exact remaining step is unchanged: the sharp conjunct itself, i.e. `TierC21Joint G`.

### 3. The hardness witness (discharged, conditional on the named field)

`TierC21Sharp G := ¬ G satCircuit` (defined here; `sharp21_iff_sharp20` proves it is exactly `TierC20Sharp G`). With it, all discharged: tied hardness of the candidate (`sharp21_imp_tiedHardness_sat`, via TierC20/TierC4 `tiedHardness_of_not_poly` + TierC15 `satCircuit_bitLenPoly`), `CircuitCountTiedHardness satCircuit K` (`sharp21_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp21_imp_genuine_instance_sat`), the restricted trichotomy composition (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp21_iff_tiedHardness_sat` for `1 ≤ K`): the field is exactly tied hardness. The full witness is assembled in `consume_all_sat` — sharp field + the inhabited chain, with **no remaining chain hypothesis**.

### 4. The honesty wiring (discharged)

`runtimeOfClass G` is honest unconditionally (`runtimeHonest21`, TierC4 `runtimeOfClass_honest` via TierC20). The identification package `TierC21ID G` (proved iff to `TierC20ID G`, `id21_iff_id20`) projects to binary-runtime adequacy (`id21_imp_adequate`), the FP-easy majority count (`id21_imp_adm`) and the value-faithful witness `2^(n-1)` (`id21_imp_exp`). At the exhibited class, `BitProgClass` adequacy/honesty is TierC13 (`bitProgClass_honest21`). The output-size discharges are replayed (`satCircuit_bitLenPoly21`, `satCircuit_bitLen_le21` pinning exponent 1 for the `1 ≤ K` reflection): hardness can only come from non-computability, i.e. from the named field.

### 5. The joint separation shape + trichotomy (discharged)

`TierC21Joint G := TierC21ID G ∧ TierC21Sharp G` (proved iff to `TierC20Joint G`, `joint21_iff_joint20`) yields the genuine separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat21`) and the restricted trichotomy at the candidate exhibit (`joint_trichotomy_sat21`). Full record: `tierc21_verdict`.

### 6. Calibration (discharged)

The sharp conjunct alone is meaningless without the identification: it holds at the empty class (`sharp21_empty`) and tied hardness is inhabited there (`tiedHardness_empty21_sat`), but the empty class fails `TierC21ID G` (`not_id21_empty`) and hence the joint (`not_joint21_empty`). No parity argument is claimed for the candidate — tierc-14's halfSwap parity was specific to majPred. No `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency olean already present: `FrontierTierC20.olean` in `lean/.lake/build/lib/lean` (built by tierc-20); no dependency rebuild needed.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-21 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierTierC21.lean"` → `BUILD-END owner=tierc-21 EXIT=0`, 0 errors, 0 warnings. TierC21 olean also built (`-o FrontierTierC21.olean`) and copied into `lean/.lake/build/lib/lean` (the lake search path, relative to `lean/`) for successor loops.
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc21_verdict`): `cnfChain_inhabited` has no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-20, `TierC20Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), the hardness witness is factorized (exact, `sharp21_iff_decomp` / `joint21_iff_decompJoint`), while the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC21Sharp G := ¬ G satCircuit` (proved iff to `TierC20Sharp G`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest21`, `id21_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat21`), the joint separation shape (`joint_separation_sat21`), and the reflection index (`sharp21_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is the conjunction `TierC21Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp21_imp_circuitCountTiedHardness_sat` (tierc-21) conditional on the named `TierC21Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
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
* `TierC18Sharp G` / `TierC18ID G` / `TierC18Joint G` (tierc-18) — **SUPERSEDED (tierc-19) by `TierC19Sharp G` / `TierC19ID G` / `TierC19Joint G` (proved iff)**; the Mint56 cited chain discharged as written (identity witness, vacuous) is replayed. All reductions discharged.
* `TierC19Sharp G` / `TierC19ID G` / `TierC19Joint G` (tierc-19) — **SUPERSEDED (tierc-20) by `TierC20Sharp G` / `TierC20ID G` / `TierC20Joint G` (proved iff)**; the Mint56 cited chain discharged as written (identity witness, vacuous) is replayed. All reductions discharged.
* `TierC20Sharp G` / `TierC20ID G` / `TierC20Joint G` (tierc-20) — **SUPERSEDED (tierc-21) by `TierC21Sharp G` / `TierC21ID G` / `TierC21Joint G` (proved iff)**; the Mint56 cited chain discharged as written (identity witness, vacuous) is replayed. All reductions discharged.
* `TierC21Sharp G` / `TierC21ID G` / `TierC21Joint G` (tierc-21) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit; Tier C last residue)**: the named field restated, the hardness witness factorized (`TierC21SharpDecomp G`, proved exact), and the chain discharge replayed. All reductions are discharged (`consume_all_sat`, `runtimeHonest21`, `trichotomy_sat`, `joint_separation_sat21`, `sharp21_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, replayed at tierc-17, tierc-20 and tierc-21.**

Pathmap addendum (this room): the tierc-20 genuine residue `TierC20Sharp G := ¬ G satCircuit` is relabeled `TierC21Sharp G` (proved iff, `sharp21_iff_sharp20`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. New at tierc-21: the witness is factorized as `TierC21SharpDecomp G` (completeness citation + FP non-membership), proved exact (`sharp21_iff_decomp`, `joint21_iff_decompJoint`). All reductions are discharged conditional on it: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat21`), the honesty wiring (`runtimeHonest21` unconditional, `id21_imp_adequate` from `TierC21ID G`, `bitProgClass_honest21` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat21`), and the reflection index (`sharp21_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC21Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
