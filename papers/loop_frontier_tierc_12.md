# Loop frontier_tierc_12: SETTLEMENT / FRONTIER-LINK — Tier C last residue `TierC11ID G`, attempted: REFUTED modulo the one minimal genuine G-field (`TierC12Exp G`)

DECIDES: whether the TierC11 named residue — the class identification alone `TierC11ID G := ∀ est, G est ↔ ProgClass est` (TierC11 discharged the joint's hardness conjunct and reduced `TierC10Joint G ↔ TierC11ID G` via `joint_iff_id`) — can be inhabited, or else what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC12.lean`, namespace `FrontierTierC.TierC12`, importing only in-repo `FrontierTierC11`) via the serialized slot (owner tierc-12). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-11 (`SharpPHardCircuitCountP ProgClass` discharged by growth; calibration `not_progClass_exp`: the same lemma excludes the trivially-computable `n ↦ 2^(n-1)`, so the discharged hardness carries no #P content; residue = `TierC11ID G`, recorded as false for the genuine `G` but not proved there).
ANALOGUE: tierc-7 refuting the TierC6 joint — a saturated class model makes the joint model-false; here the polynomial-*valued* model is opposite-saturated (swallows too little), and the identification is refuted for the symmetric reason.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G` and the Mint56 cited fields are named cited fields, never inhabited here.

## Result: REFUTED modulo `TierC12Exp G` — all wiring discharged, identification isolated to its one genuine property (kernel-checked)

### 1. The witness and the one named sub-field

`expEst n = ((2^(n-1) : Nat) : ℝ)` — the trivially-computable estimator with output bit-length `n` (`expEst_bitLenPoly`: `bitLenOf expEst n = n` for `n ≥ 1`, proved via `Nat.pow_log_le_self`). `not_progClass_expEst` replays TierC11's calibration: the witness is not in `ProgClass` (poly-boundedness of every program eval, `PolyProg.eval_cost_poly`). The single named sub-field of this loop is `TierC12Exp G := G expEst` — the genuine-containment property that the external TM class `G` contains the witness (obvious for the genuine class: write `1` followed by `n-1` zeros). It is named, never inhabited here — `G` is external, so refutation for the genuine `G` is conditional on this one minimal field, and nothing else remains open.

### 2. The conditional refutation (discharged)

`id_imp_not_exp`: `TierC11ID G → ¬ G expEst` — the identification, applied at the witness, forces `G` to exclude it. Hence `exp_refutes_id`: `TierC12Exp G → ¬ TierC11ID G` (the identification is impossible for any class containing `2^(n-1)`, and the genuine class does), and `exp_refutes_joint`: `TierC12Exp G → ¬ TierC10Joint G` via TierC11 `joint_iff_id` carrying the discharged `SharpPHardCircuitCountP ProgClass`. This promotes tierc-11's parenthetical remark ("for the genuine `G`, `TierC11ID G` is false") to a theorem in the conditional form that needs no model of `G`: false-modulo-the-one-genuine-property, which is exactly the minimal exact remaining step.

### 3. Necessary conditions and the consumption chain (discharged)

`id_imp_polyValued` — any `G` satisfying the identification has poly-bounded floors on all members (TierC11 `progClass_polyValued` through the iff), i.e. `G` must be polynomial-valued: the refutation is the model's *value* signature, not an emptiness trick. `id_imp_zero` / `id_imp_id_prog` / `id_imp_square` — `G` must contain the sanity members (`konst 0`, `id`, square), so the identification cannot be rescued by shrinking `G` around the witness. `expEst_bitLenPoly` closes the honesty gap: the excluded witness has polynomial bit-length, so `ProgClass` is not bit-length-faithful either — no refinement inside the exhibited program model (which is polynomial-valued by construction, `PolyProg.eval_cost_poly`) can repair the identification. The consumption chain `TierC11ID G → TierC10Joint G → DetAddTiedField K ProgClass ∧ TrichotomyRestricted` is discharged (`id_consumption_joint`, `id_consumption_detAdd`, `trichotomy_of_id`, `tierc12_verdict`) — the identification, were it inhabited, would exploit the joint exactly as tierc-11 predicted; it is instead refuted, conditionally, and the conditional is the whole residue.

## Build receipt

* Dependency oleans already present; only the new file compiled.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-12 -Command "cd lean; lake env lean -R . FrontierTierC12.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-12 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`not_progClass_expEst` … `tierc12_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**REFUTED modulo one named G-field.** The TierC11 last residue `TierC11ID G` is discharged relationally: unconditionally, the identification forces `G` to exclude `2^(n-1)` and to be polynomial-valued on every member while containing the sanity members — and `expEst` has polynomial bit-length, so the exclusion is constitutive of the value-bounded model, not a size artifact. The one minimal exact remaining step is the genuine-containment field `TierC12Exp G := G expEst` (true of the genuine poly-time TM class; named, never inhabited here since `G` is external). Conditional on it, `TierC11ID G` and with it `TierC10Joint G` are false: this route from the exhibited program class to settled #P-hardness of circuit counting is closed. The faithful next step carried forward is a class model permitting exponential values at polynomial bit-length; nothing else in the Tier C identification arm remains undischarged in this loop. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`), but by growth-triviality** (`not_progClass_exp` calibration), so the discharge settles no #P fact. As an abstract field it remains the named face of the residue (class identification ∧ #P-hardness).
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11 `sharpP_progClass` (and non-membership, tierc-10); refuted at the StepClass index (tierc-7, for cube-count families).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11 `tierc11_verdict`, via the discharged sharp index). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited class** (tierc-10 `progClass_roundPatchClosure`, by construction). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited class** (tierc-10 `progClass_adequate`).
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11, `joint_iff_id`) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12, `exp_refutes_joint`)**: for the genuine `G`, both are false. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12, `exp_refutes_id`)**: the identification forces `¬ G (n ↦ 2^(n-1))`, refuted by genuine containment. CLOSED as a statement; its consumption chain (`TierC12.id_consumption_joint` etc.) is discharged.
* `TierC12Exp G` (tierc-12, NEW) — **THE minimal exact remaining step, OPEN as a G-field** (named, never inhabited here since `G` is external): the genuine-containment property `G (n ↦ 2^(n-1))`. The faithful-next loop goal: a class model permitting exponential values at polynomial bit-length, identified with genuine poly-time computation.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): the TierC11 last residue is now closed conditionally: the class identification `TierC11ID G` is refuted for every class containing `2^(n-1)` (`id_imp_not_exp`), with the bit-length witness (`expEst_bitLenPoly`) showing the exclusion is constitutive of the polynomial-valued program model — so `TierC10Joint G` is likewise false for the genuine `G`, modulo the single named field `TierC12Exp G` (genuine containment of the witness), and the full identification→joint→trichotomy consumption chain is discharged around it. The Tier C identification arm is therefore SETTLED (refuted modulo the one genuine G-field); the carried-forward step is a bit-length-faithful poly-time class model. No P=NP/P!=NP claim.
