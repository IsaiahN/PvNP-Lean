# Loop frontier_tierc_10: SETTLEMENT / FRONTIER-LINK — Tier C joint (#P-hardness + class identification): PARTIAL, joint isolated as `TierC10Joint G`

DECIDES: whether tierc-9's named residue — the joint "`P` is the genuine poly-time TM class (adequate AND rounding-closed) ∧ `SharpPHardCircuitCountP P`" (settled #P-hardness of circuit counting plus the class identification) — can be exhibited with the class model, the honesty wiring, and the sharp index closure `DetAddTiedField ↔ SharpPHardCircuitCountP` inhabited under the joint, or else what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC10.lean`, namespace `FrontierTierC.TierC10`, importing only in-repo `FrontierTierC9` → TierC8 → TierC7 → TierC6 → TierC5 → TierC4 → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-10). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-9 (`DetAddTiedField K P` pinned to the sharp index: under the named hypothesis `RoundPatchClosure K P` and `1 ≤ K`, `DetAddTiedField K P ↔ SharpPHardCircuitCountP P`; rounding `⌊est+½⌋₊` exact for `n ≥ 2` via `epsPoly < ½`, patched at `n ≤ 1`; the roundEst exhibit, honest tied-cost witness, consumption into `CircuitCountTiedHardness`/SharpP/restricted trichotomy, toy instance, and empty/universal/singleton calibration all discharged; residue = the joint: genuine-poly-time-TM-class identification ∧ settled #P-hardness of circuit counting, cited never inhabited). The question this loop answers: can the joint be made concrete — a class model with honesty wired and rounding closed by construction?
ANALOGUE: a genuine poly-time class is not a step bound asserted over functions (tierc-6's `StepClassK`, refuted as the joint's shape by tierc-7's swallow: every cube-count family is a member because the steps witness is free); it is a class of *programs* — membership carries a computable program with a structurally computed cost. Tierc-10 exhibits that: a 7-combinator program language (`konst/id/succ/add/mul/jz/jo`) whose eval/cost are computed from the program itself, so adequacy and rounding-closure are constructions, not hypotheses.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the settled #P-hardness of circuit counting (Valiant 1979 / #SAT), and the Mint56 cited fields (`CnfCountingReductionChain`) are named cited fields, never inhabited here.

## Result: PARTIAL with one named sub-field (kernel-checked)

### 1. The class model (discharged)

`PolyProg` (7 combinators: `konst k / id / succ / add / mul / jz / jo`), `PolyProg.eval p n` (an integer polynomial in `n`), `PolyProg.cost p n` (structurally computed step cost — never a free witness). `ProgClass est := ∃ p, ∀ n, est n = (p.eval n : ℝ)` — estimators computed by a program. `PolyProg.eval_payment` — every program pays its binary output length in its own cost (`Nat.log 2 (p.eval n) ≤ p.cost n`, via `log_add_le` / `log_mul_le`). `PolyProg.eval_cost_poly` — every program's eval and cost are poly-bounded (`∃ K c, ∀ n, ≤ c·(n+1)^K`). The tierc-7 swallow does not carry over: membership of an arbitrary count family would require exhibiting a program computing it — that is exactly the open field, not a dischargeable step.

### 2. The honesty wiring (discharged)

`progClass_bitLenPoly` — every `ProgClass` estimator has poly bit-length, from payment + poly cost (no magnitude assumption of its own). `progClass_adequate` — `ProgClass` discharges TierC4's `BinaryRuntimeAdequate` hypothesis. `progClass_honest` — `runtimeOfClass ProgClass` is `TiedCostHonest` (TierC4 replayed). Sanity members `progClass_zero / _id / _square` — the class contains real computed programs (constant 0, identity, square), so it is not the empty class.

### 3. Rounding+patch closure by construction (discharged)

`progClass_roundPatchClosure` — `RoundPatchClosure K ProgClass` for every `K`, with no error hypothesis needed: `ProgClass` estimators are integer-valued, so for `n ≥ 2` the TierC9 rounding is the identity (`floor_nat_add_half`: `⌊m + ½⌋₊ = m`), and at `n ≤ 1` the patch constants `⌊admCircuit 0⌋₊`, `⌊admCircuit 1⌋₊` ride as `konst` programs (`patchProg p := jz (konst ⌊admCircuit 0⌋₊) (jo (konst ⌊admCircuit 1⌋₊) p)`). The rounded estimator is the eval of an explicit program — the closure is a construction.

### 4. The sharp index at the exhibited class (discharged)

`detAddTiedField_iff_sharpP_progClass` — for `1 ≤ K`, `DetAddTiedField K ProgClass ↔ SharpPHardCircuitCountP ProgClass` outright, with no remaining hypothesis (TierC9's iff at `P := ProgClass` with the discharged closure).

### 5. The #P-hardness wiring (discharged form)

`not_progClass_imp_tiedHardness` — non-membership of any `adm` in `ProgClass` gives tied exact hardness at `runtimeOfClass ProgClass` (the `2^n`-defeat). `circuitCountTiedHardness_of_notProgClass` — hence `CircuitCountTiedHardness adm K`. `admSharp_consumption` — for the candidate genuinely #P-complete shape `TierC7.admSharp C`, non-membership wires tied hardness plus the cited Mint56 `CnfCountingReductionChain`.

### 6. The joint (named sub-field, never inhabited)

`TierC10Joint G := (∀ est, G est ↔ ProgClass est) ∧ SharpPHardCircuitCountP ProgClass` — the class identification of the external Turing-machine class `G` with the exhibited program class, and settled #P-hardness of circuit counting relative to it. Its consumption is discharged: `joint_consumption_detAdd` (joint ⇒ `DetAddTiedField K ProgClass`), `joint_consumption_circuit` (joint ⇒ `CircuitCountTiedHardness admCircuit K`), `joint_consumption_tied` (joint ⇒ tied hardness at the exhibited runtime), `joint_admSharp_consumption` (joint + candidate hardness + cited chain ⇒ `CircuitCountTiedHardness (admSharp C) K`).

## Build receipt

* Dependency oleans already present (`FrontierTierC9.olean`); only the new file compiled.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-10 -Command "cd lean; lake env lean -R . FrontierTierC10.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-10 EXIT=0`, 0 errors, 0 `sorryAx` (deprecation warnings for `if_pos`/`if_neg`/`push_neg`, as in tierc-9; one unused-variable linter on `joint_admSharp_consumption`'s `hJoint` — the proof delegates to `admSharp_consumption`; the hypothesis is kept so the joint-consumption shape is explicit).
* `... -o .lake/build/lib/lean/FrontierTierC10.olean FrontierTierC10.lean` → `BUILD-END owner=tierc-10 EXIT=0`.
* `#print axioms` for all items (`log_add_le` … `tierc10_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** The joint is exhibited as a sharp construction: a computable-by-construction poly-time program class `ProgClass` (adequate and honest by proof, cheap on the binary scale unlike `toyCost`), closed under TierC9 rounding+patch by construction (the rounded estimator is the eval of an explicit patched program), with the sharp index `DetAddTiedField K ProgClass ↔ SharpPHardCircuitCountP ProgClass` discharged outright for `1 ≤ K` and the #P-hardness wiring into `CircuitCountTiedHardness` discharged for every non-member, the candidate genuinely #P-complete shape included. The tierc-7 swallow does not refute this shape: `ProgClass` membership is computability, not poly bit-length, so no generic membership proof exists for arbitrary count families. The irreducible named residue is the single field `TierC10Joint G` (class identification `G ↔ ProgClass` ∧ `SharpPHardCircuitCountP ProgClass`) — settled #P-hardness of circuit counting (Valiant 1979 / #SAT) plus the identification with the genuine TM class, cited never inhabited. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL: under rounding-closure, iff `DetAddTiedField K P` (tierc-9 sharp index); at the exhibited `ProgClass`, the iff is discharged outright (tierc-10, `detAddTiedField_iff_sharpP_progClass`). As an abstract `P`-relative field it remains the named face of the joint residue (#P-hardness of circuit counting + class identification).
* `CircuitCountTiedHardness` (TierC3) — implied by `DetAddTiedField` (tierc-8/9 consumption) and by non-membership in `ProgClass` (tierc-10 `circuitCountTiedHardness_of_notProgClass`); refuted at the StepClass index (tierc-7, for cube-count families).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **PARTIAL → discharged iff at the exhibited class**: at `P := ProgClass` the field is iff SharpP with no remaining hypothesis (tierc-10 sharp index). As an abstract `P`-relative field it remains part of the joint residue.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited class** (tierc-10 `progClass_roundPatchClosure`, by construction). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited class** (tierc-10 `progClass_adequate`). Remains part of the abstract `P`-relative residue.
* `TierC10Joint G` (tierc-10, NEW) — **THE minimal remaining step, OPEN (named sub-field)**: class identification `G ↔ ProgClass` ∧ `SharpPHardCircuitCountP ProgClass`. Consumption into `DetAddTiedField`, `CircuitCountTiedHardness`, and tied hardness at the exhibited runtime is discharged.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): Tier C's joint is PARTIAL with the mechanism fully discharged and the residue isolated to one named field: an exhibited poly-time program class (computable-by-construction membership, binary-honest costs, poly-bounded eval/cost, adequate) that is closed under rounding+patch by construction (rounded estimator = eval of an explicit patched program), over which the sharp index `DetAddTiedField ↔ SharpPHardCircuitCountP` holds outright and the #P-hardness wiring into `CircuitCountTiedHardness` is discharged for every non-member — including the candidate genuinely #P-complete family shape plus the cited Maj-padding chain. TierC7's swallow refutation does not apply to this shape (membership is computability, not output bit-length). The single open leaf is `TierC10Joint` (external TM class = program class ∧ settled #P-hardness of circuit counting); nothing else in the joint arm remains undischarged in this loop; no P=NP/P!=NP claim.
