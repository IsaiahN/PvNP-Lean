# Loop frontier_tierc_15: SETTLEMENT / FRONTIER-LINK — the genuine #P residue with a changed exhibit: candidate #SAT family wired, FP non-membership isolated as one named field, everything else discharged

DECIDES: whether the genuine residue left by tierc-14 — a genuinely #P-complete family outside genuine FP — can be formalised cleanly in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC15.lean`, namespace `FrontierTierC.TierC15`, importing only in-repo TierC14/TierC13/TierC12/TierC5/TierC4/TierC3/TierC2) via the serialized slot (owner tierc-15). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-14 (`TierC13Sharp` closed as a statement, refuted as #P-hardness: `admCircuit` is in genuine FP, so `¬ BitProgClass admCircuit` refutes `BitProgClass` as FP-faithful rather than settling #P-hardness; genuine residue = genuinely #P-complete family vs genuine FP, with the exhibit changed).
ANALOGUE: tierc-13's `satCircuit`-shaped isolation (a candidate whose output size is discharged, so hardness can only come from non-computability) — TierC15 replays the TierC4/TierC5 wiring one level up, at a new exhibit, with the sharp conjunct now genuinely external.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the Mint56 cited fields, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC15Sharp G := ¬ G satCircuit`

### 1. The changed candidate (discharged definition + output size)

`satPred n x` (for `x : Cube n`): every triple of distinct coordinates `i < j < k` with `i+j+k = n` contains a true coordinate — a monotone 3-CNF family (each triple a positive 3-literal clause), the monotone-#3SAT / vertex-cover counting shape. `satCircuit n = bruteAccept (satPred n)` (cast to ℝ) is its counting function. Generic #P-completeness of this shape is **cited** (via Mint56 `CnfCountingReductionChain`); no in-file argument is offered that this concrete `satPred` sequence is #P-complete — that transfer is exactly what the named sharp conjunct records. Its output magnitude is at most `2^n` (`satCircuit_floor_le`, via TierC4 `bruteAccept_le_two_pow`), hence poly bit-length (`satCircuit_bitLenPoly`) and the pinned exponent-1 bound (`satCircuit_bitLen_le`): hardness of `satCircuit` cannot come from output size, only from non-computability — the same load-bearing discharge as TierC4, now at the new exhibit.

### 2. New exhibit (discharged)

At `n = 1` there are no triples, so the CNF is vacuous and `satCircuit 1 = 2` (`satPred_one`, `satCircuit_one`), while `⌊admCircuit 1⌋₊ = 1` (TierC11 odd formula via TierC4 `admCircuit_floor`); hence `sat_ne_admCircuit : satCircuit ≠ admCircuit`. This is a different estimator from tierc-14's FP-easy majority count, and tierc-14's parity statement does not literally transfer to it. No `BitProgClass` non-membership is claimed as hardness in this loop — that error is not repeated.

### 3. FP non-membership wiring + trichotomy (discharged, conditional on the named field)

`TierC15Sharp G := ¬ G satCircuit` (named, never inhabited). Consumption, all discharged: `sharp_imp_tiedHardness_sat` (TierC4 `tiedHardness_of_not_poly` with the discharged `BitLenPoly`), hence `sharp_imp_circuitCountTiedHardness_sat` (`CircuitCountTiedHardness satCircuit K`), the TierC3 genuine instance (`sharp_imp_genuine_instance_sat`), and the restricted trichotomy composition (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses). The cited chain is consumed alongside (`consume_chain_sat`). Reflection is discharged for `1 ≤ K`: tied hardness of `satCircuit` under `runtimeOfClass G` reflects the field (`tiedHardness_imp_sharp_sat`, TierC5 shape at the changed exhibit), so `sharp_iff_tiedHardness_sat` — the named field is exactly tied hardness, and nothing else remains in the wiring.

### 4. Identification package + calibration (discharged)

`TierC15ID G := BinaryRuntimeAdequate G ∧ G admCircuit ∧ G expEst` (named, never inhabited for external `G`): what genuine FP must contain. Projections discharged (`id_imp_adequate` / `id_imp_adm` / `id_imp_exp`), and the joint `TierC15Joint G := TierC15ID G ∧ TierC15Sharp G` gives the genuine separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat`) and the trichotomy (`joint_trichotomy_sat`). Calibration: the sharp conjunct holds at the empty class (`sharp_sat_empty`) and tied hardness is inhabited there (`tiedHardness_empty_sat`), but the empty class fails `TierC15ID` (`not_id_empty`) and hence the joint (`not_joint_empty`) — so the sharp conjunct alone is meaningless without the identification, exactly as in tierc-5. Full record: `tierc15_verdict`.

## Build receipt

* Dependency oleans: `FrontierTierC14.olean` built via wrapper with `-o` (in-repo TierC chain only) and copied into `.lake/build/lib/lean` (the lake search path); TierC13 and earlier oleans already present.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-15 -Command "cd lean; lake env lean -R . FrontierTierC15.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-15 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`satPred_one` … `tierc15_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** The genuine residue is formalised with the exhibit changed: candidate `satCircuit` (monotone 3-CNF counting family, poly bit-length discharged, provably distinct from `admCircuit`), the FP non-membership wiring discharged conditional on `TierC15Sharp G := ¬ G satCircuit` (tied hardness → `CircuitCountTiedHardness satCircuit K` → genuine instance → restricted trichotomy, with the cited `CnfCountingReductionChain` consumed alongside), and the sharp index discharged as an iff (`sharp_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is the conjunction `TierC15Joint G` — identification of the external class `G` with genuine FP (packaged as `TierC15ID G`) **and** genuine #P-hardness of the candidate relative to it (`TierC15Sharp G`). Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp_imp_circuitCountTiedHardness_sat` (tierc-15) conditional on the named `TierC15Sharp G`.**
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **DISCHARGED at `P := BitProgClass`** (tierc-14). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**; see tierc-13.
* `TierC13ID G` (tierc-13) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∀ est, G est ↔ BitProgClass est`. Compatibility discharged (`id13_imp_exp` / sanity); **REFUTED as a faithfulness claim for genuine FP (tierc-14)**: `admCircuit ∈ genuine FP` but `∉ BitProgClass`, so `BitProgClass ⊊ FP` strictly.
* `TierC13Sharp` (tierc-13) — **CLOSED as a statement (tierc-14, discharged by parity); REFUTED as #P-hardness** (expressiveness gap; the exhibit is FP-easy).
* `TierC15Sharp G` / `TierC15ID G` / `TierC15Joint G` (tierc-15) — **NEW, OPEN (the genuine residue, restated with the exhibit changed)**: candidate `satCircuit` (monotone 3-CNF counting) wired with output size discharged and provably distinct from `admCircuit`; `TierC15Sharp G := ¬ G satCircuit` and the addition `TierC15ID G := BinaryRuntimeAdequate G ∧ G admCircuit ∧ G expEst` are named, never inhabited here. All reductions (sharp → tied hardness → circuit-count tied hardness → trichotomy, chain consumption, reflection iff) are discharged. No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): the genuine #P residue left by tierc-14 is restated with the exhibit changed to `satCircuit` (monotone 3-CNF counting on the cube, `satPred`), whose poly bit-length is discharged and which is provably distinct from the FP-easy majority count (`satCircuit 1 = 2` vs `⌊admCircuit 1⌋₊ = 1`, `sat_ne_admCircuit`); its FP non-membership relative to the external genuine class `G` is isolated as the single named field `TierC15Sharp G := ¬ G satCircuit`, with all reductions discharged — sharp gives tied hardness, `CircuitCountTiedHardness satCircuit K`, the genuine instance and the restricted trichotomy (`tierc15_verdict`), the cited `CnfCountingReductionChain` is consumed alongside, and reflection makes the field exactly tied hardness for `1 ≤ K` (`sharp_iff_tiedHardness_sat`). The joint with the identification package `TierC15ID G` (adequacy + `G admCircuit` + `G expEst`) gives the genuine separation shape `G admCircuit ∧ ¬ G satCircuit`, while calibration (`sharp_sat_empty`, `tiedHardness_empty_sat`, `not_id_empty`, `not_joint_empty`) shows the sharp conjunct alone is meaningless without the identification. The residue remains open exactly as `TierC15Joint G`. No P=NP/P!=NP claim.
