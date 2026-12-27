# Loop frontier_tierc_20: SETTLEMENT / FRONTIER-LINK — attempt `TierC19Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; uniform relabel, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-19 — `TierC19Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC20.lean`, namespace `FrontierTierC.TierC20`, importing only in-repo TierC19) via the serialized slot (owner tierc-20). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-19 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC19Sharp G`; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-19/tierc-17 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC20Sharp G := ¬ G satCircuit` (proved iff to `TierC19Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file (relabeling, wiring, honesty, trichotomy, reflection, joint separation) and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge (as in tierc-19)

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC19 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC20Sharp G`. As in tierc-19, no vacuous `True` marker theorem is included; the vacuity calibration is recorded only in comments and downstream files.

### 2. The hardness witness (discharged, conditional on the named field)

`TierC20Sharp G := ¬ G satCircuit` (defined here; `sharp20_iff_sharp19` proves it is exactly `TierC19Sharp G`). With it, all discharged: tied hardness of the candidate (`sharp20_imp_tiedHardness_sat`, via TierC19/TierC4 `tiedHardness_of_not_poly` + TierC15 `satCircuit_bitLenPoly`), `CircuitCountTiedHardness satCircuit K` (`sharp20_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp20_imp_genuine_instance_sat`), the restricted trichotomy composition (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp20_iff_tiedHardness_sat` for `1 ≤ K`): the field is exactly tied hardness. The full witness is assembled in `consume_all_sat` — sharp field + the inhabited chain, with **no remaining chain hypothesis**.

### 3. The honesty wiring (discharged)

`runtimeOfClass G` is honest unconditionally (`runtimeHonest20`, TierC4 `runtimeOfClass_honest` via TierC19). The identification package `TierC20ID G` (proved iff to `TierC19ID G`, `id20_iff_id19`) projects to binary-runtime adequacy (`id20_imp_adequate`), the FP-easy majority count (`id20_imp_adm`) and the value-faithful witness `2^(n-1)` (`id20_imp_exp`). At the exhibited class, `BitProgClass` adequacy/honesty is TierC13 (`bitProgClass_honest20`). The output-size discharges are replayed (`satCircuit_bitLenPoly20`, `satCircuit_bitLen_le20` pinning exponent 1 for the `1 ≤ K` reflection): hardness can only come from non-computability, i.e. from the named field.

### 4. The joint separation shape + trichotomy (discharged)

`TierC20Joint G := TierC20ID G ∧ TierC20Sharp G` (proved iff to `TierC19Joint G`, `joint20_iff_joint19`) yields the genuine separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat20`) and the restricted trichotomy at the candidate exhibit (`joint_trichotomy_sat20`). Full record: `tierc20_verdict`.

### 5. Calibration (discharged)

The sharp conjunct alone is meaningless without the identification: it holds at the empty class (`sharp20_empty`) and tied hardness is inhabited there (`tiedHardness_empty20_sat`), but the empty class fails `TierC20ID G` (`not_id20_empty`) and hence the joint (`not_joint20_empty`). No parity argument is claimed for the candidate — tierc-14's halfSwap parity was specific to majPred. No `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency olean first via wrapper: `FrontierTierC19.olean` built via wrapper (`lake env lean -R . FrontierTierC19.lean -o FrontierTierC19.olean`, owner tierc-20, EXIT=0) and copied into `.lake/build/lib/lean` (the lake search path, relative to `lean/`); TierC17 and earlier oleans already present.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-20 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierTierC20.lean"` → `BUILD-END owner=tierc-20 EXIT=0`, 0 errors, 0 warnings. TierC20 olean also built and copied to `.lake/build/lib/lean` for successor loops.
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc20_verdict`): `cnfChain_inhabited` has no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-19, `TierC19Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), while the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC20Sharp G := ¬ G satCircuit` (proved iff to `TierC19Sharp G`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest20`, `id20_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat20`), the joint separation shape (`joint_separation_sat20`), and the reflection index (`sharp20_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is the conjunction `TierC20Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp20_imp_circuitCountTiedHardness_sat` (tierc-20) conditional on the named `TierC20Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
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
* `TierC20Sharp G` / `TierC20ID G` / `TierC20Joint G` (tierc-20) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit; Tier C last residue)**: the named field restated with the chain discharge replayed. All reductions are discharged (`consume_all_sat`, `runtimeHonest20`, `trichotomy_sat`, `joint_separation_sat20`, `sharp20_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, replayed at tierc-17, tierc-19 and tierc-20.**

Pathmap addendum (this room): the tierc-19 genuine residue `TierC19Sharp G := ¬ G satCircuit` is relabeled `TierC20Sharp G` (proved iff, `sharp20_iff_sharp19`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. All reductions are discharged conditional on it: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat20`), the honesty wiring (`runtimeHonest20` unconditional, `id20_imp_adequate` from `TierC20ID G`, `bitProgClass_honest20` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat20`), and the reflection index (`sharp20_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC20Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
