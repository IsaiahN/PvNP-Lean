# Loop frontier_tierc_11: SETTLEMENT / FRONTIER-LINK — Tier C joint, attempted: PARTIAL, hardness conjunct discharged by growth, residue isolated to the class identification `TierC11ID G`

DECIDES: whether tierc-10's named residue — the joint `TierC10Joint G := (∀ est, G est ↔ ProgClass est) ∧ SharpPHardCircuitCountP ProgClass` (settled #P-hardness of circuit counting relative to the exhibited poly-time program class, plus the identification of the external Turing-machine class G with it) — can itself be inhabited, or else what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC11.lean`, namespace `FrontierTierC.TierC11`, importing only in-repo `FrontierTierC10` and transitively TierC9 → … → TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-11). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-10 (`ProgClass` poly-time program class adequate/honest/rounding-closed by construction, sharp index `DetAddTiedField K ProgClass ↔ SharpPHardCircuitCountP ProgClass` discharged outright for `1 ≤ K`, #P-hardness wiring into `CircuitCountTiedHardness` discharged for every non-member; residue = the single named field `TierC10Joint G`). The question this loop answers: can the joint be inhabited?
ANALOGUE: tierc-5's calibration, one level down — `SharpPHardCircuitCountP` was shown to hold trivially for the empty class (its content is entirely the class identification). Tierc-11 shows the same for the exhibited class: `ProgClass` is polynomial-*valued*, so the hardness conjunct closes by growth, with no #P content at all.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G` and the Mint56 cited fields are named cited fields, never inhabited here.

## Result: PARTIAL — one conjunct discharged, residue reduced to the class identification (kernel-checked)

### 1. The odd-input exact count (discharged)

`flip n x := fun i => !(x i)` (complement pairing, involutive, `flip_involutive`); `sum_comp_flip` — reindexing a sum by the flip changes nothing (`Equiv.sum_comp`). `ind_flip_add` — for `n = 2m+1`, exactly one of `x`, `flip x` clears the majority threshold of `TierC4.majPred` (their weights sum to `n`, so exactly one has `2·weight > n`). Hence `two_mul_bruteAccept_majPred_odd`: `2 · bruteAccept (majPred (2m+1)) = 2^(2m+1)`, i.e. `bruteAccept_majPred_odd`: the majority count on odd inputs is exactly `2^(2m)`, and `admCircuit_floor_odd`: `⌊admCircuit (2m+1)⌋₊ = 2^(2m)` — the exhibit is exactly half the cube, exponential, on a cofinal input set.

### 2. The hardness conjunct, discharged (by growth — NOT by #P)

`not_progClass_of_odd_exp` (generalized): any estimator with `⌊est (2m+1)⌋₊ = 2^(2m)` for all `m` is not in `ProgClass` — obtain `K, c` from `PolyProg.eval_cost_poly`, get `t` with `2^(K+1)·c·(t+1)^K < 2^t` from `TierC3.exists_pow_gt_mul`, evaluate at `n = 2t+1`, and `2^(2t) ≤ c·(2t+2)^K = c·2^K·(t+1)^K ≤ 2^(K+1)·c·(t+1)^K < 2^t ≤ 2^(2t)` contradicts itself. Since `admCircuit_floor_odd` gives the hypothesis for the exhibit, `not_progClass_admCircuit` and `sharpP_progClass` discharge `SharpPHardCircuitCountP ProgClass` outright. The sharp index at `ProgClass` then fires with no hypothesis left: `DetAddTiedField K ProgClass` for `1 ≤ K` (`tierc11_verdict`), and the TierC5 trichotomy composition (`trichotomy_progClass`) and chain consumption (`consume_chain_progClass`) close modulo the named RAND/DET arms and cited `CnfCountingReductionChain`.

### 3. The calibration that keeps this honest (discharged)

`progClass_polyValued` — every `ProgClass` estimator has poly-bounded floors, so non-membership is always a *growth* statement over this model. Sharply: `not_progClass_exp` discharges `¬ ProgClass (n ↦ 2^(n-1))` by the same lemma — the trivially-computable, poly-bit-length `2^(n-1)` (in genuine FP, output length `n`) is likewise excluded. So the discharged `SharpPHardCircuitCountP ProgClass` carries **no #P-hardness content whatsoever**: it says the polynomial-valued program model cannot express any exponential-valued function, easy or hard. Settled #P-hardness of circuit counting (Valiant 1979 / #SAT) relative to the *genuine* poly-time TM class is not touched. The tierc-5 moral (`SharpP` relative to `P`, never absolute) applies here with the roles made concrete: over `ProgClass` the field is growth-trivial; over genuine `G` it is the real #P fact — and the joint is a conjunction, so the joint remains as open as its second conjunct was.

### 4. The residue (named sub-field, never inhabited)

`TierC11ID G := ∀ est, G est ↔ ProgClass est` — the class identification alone. `joint_iff_id`: `TierC10Joint G ↔ TierC11ID G`, since the hardness conjunct is now a theorem; the joint's exploitation is discharged modulo the identification alone (`id_consumption_detAdd`). Note for the record (not a theorem here): for the genuine `G`, `TierC11ID G` is false — `G` contains `n ↦ 2^(n-1)` while `ProgClass` does not, by `not_progClass_exp` — so the real #P-hardness fact can never enter through the joint with `ProgClass` playing the role of `G`. The minimal remaining step for settled #P-hardness is a class identification faithful to genuine poly-time computation (poly output bit-length, not poly values).

## Build receipt

* Dependency oleans already present; only the new file compiled.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-11 -Command "cd lean; lake env lean -R . FrontierTierC11.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-11 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`flip_involutive` … `tierc11_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** Attempting `TierC10Joint G` discharges its hardness conjunct completely and exactly: `SharpPHardCircuitCountP ProgClass` holds by proof, via the exact odd-input majority count (`2^(2m)` on `n = 2m+1`) outgrowing every program's poly-bounded eval. But the discharge is calibrated as growth-trivial, not #P-hardness — the same lemma excludes the trivially-computable `n ↦ 2^(n-1)`, and the genuine TM class contains it while `ProgClass` does not. The joint's residue is thereby reduced to the single named field `TierC11ID G` (class identification), which remains open and — for the genuine `G` — is false, so this route cannot settle #P-hardness of circuit counting; the minimal exact remaining step is a genuine-TM-faithful class identification. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`), but by growth-triviality** (`not_progClass_exp` calibration: the model excludes even `2^(n-1)`), so the discharge settles no #P fact. As an abstract field it remains the named face of the residue (class identification ∧ #P-hardness).
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11 `sharpP_progClass` (and non-membership, tierc-10); refuted at the StepClass index (tierc-7, for cube-count families).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11 `tierc11_verdict`, via the discharged sharp index). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited class** (tierc-10 `progClass_roundPatchClosure`, by construction). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited class** (tierc-10 `progClass_adequate`).
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11, `joint_iff_id`) to `TierC11ID G`**: the hardness conjunct is discharged; the identification conjunct remains.
* `TierC11ID G` (tierc-11, NEW) — **THE minimal remaining step, OPEN (named sub-field)**: class identification `G ↔ ProgClass` alone. Recorded (not proved here, since it needs a formal genuine `G`): false for the genuine FP class, because `2^(n-1) ∈ G` but `¬ ProgClass (n ↦ 2^(n-1))` (`not_progClass_exp`). A faithful class model must allow poly-bit-length exponential values.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): attempting the TierC10 joint settles exactly its hardness half and in doing so calibrates it empty: `SharpPHardCircuitCountP ProgClass` is a theorem (the majority count is exactly `2^(2m)` on odd inputs, outgrowing every poly-bounded program eval), but the same growth lemma excludes the trivially-computable `n ↦ 2^(n-1)`, so the exhibited `ProgClass` is polynomial-valued, not poly-time-faithful — the genuine #P-hardness fact is untouched, and the joint collapses to the single named residue `TierC11ID G` (class identification only). The next faithful step would replace the program model with one permitting exponential values at poly bit-length; nothing else in the joint arm remains undischarged in this loop; no P=NP/P!=NP claim.
