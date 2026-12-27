# Loop frontier_tierc_13: SETTLEMENT / FRONTIER-LINK — `TierC12Exp G` attempted: value-faithful class model built, all wiring discharged; ONE named G-field remains (`TierC13Sharp`)

DECIDES: whether the TierC12 named residue — the genuine-containment field `TierC12Exp G := G (n ↦ 2^(n-1))` (the minimal step after the TierC11ID refutation: any class containing `2^(n-1)` is not `ProgClass`, since `ProgClass` is polynomial-*valued*) — can be answered by a bit-length-faithful, not polynomial-valued, class identification, and what exactly remains open after that construction.
HOURS: one separate Lean file (`lean/FrontierTierC13.lean`, namespace `FrontierTierC.TierC13`, importing only in-repo `FrontierTierC12`) via the serialized slot (owner tierc-13). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-12 (`TierC11ID G` REFUTED modulo `TierC12Exp G`; `expEst` has poly bit-length `n`, so the exclusion is constitutive of the value-bounded program model, not a size artifact; faithful next step carried forward: "a class model permitting exponential values at polynomial bit-length").
ANALOGUE: tierc-10's `ProgClass` construction (combinator language with structural cost, payment by induction) — TierC13 replays that shape with one new combinator (`pow2`) so the class becomes value-faithful instead of polynomial-valued.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the Mint56 cited fields, and the one named sub-field below are named, never inhabited here.

## Result: PARTIAL with one named sub-field (`TierC13Sharp`) — the value-faithful identification is built and all wiring is discharged (kernel-checked)

### 1. The model: `BitProg` / `BitProgClass` (discharged)

`BitProg` extends TierC10's `PolyProg` (konst/id/succ/add/mul/jz/jo) with two combinators: `pred p` (eval `p.eval n - 1`) and `pow2 p` (eval `2 ^ p.eval n`). The `pow2` cost charges `p.cost n + p.eval n + 1` — i.e. the output bit-length of `2 ^ p.eval n` — so payment holds by induction for every program, `pow2` included (`BitProg.eval_payment`: `Nat.log 2 (p.eval n) ≤ p.cost n`). The class is the *poly-cost* part of the language: `BitProgClass est := ∃ p, (∀ n, est n = (p.eval n : ℝ)) ∧ ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K`. The poly-cost conjunct is load-bearing, exactly as in genuine FP: `pow2 (pow2 id)` computes `2^(2^n)`, whose output bit-length `2^n` is exponential, so its cost is not poly-bounded and it is *not* a member. In contrast `pow2 (pred id)` computes `2^(n-1)` at cost `2n+2`, so the TierC12 witness *is* a member.

### 2. Value-faithfulness and the escape from the TierC12 refutation (discharged)

`bitProgClass_expEst`: the witness `expEst = n ↦ 2^(n-1)` is in `BitProgClass` (program `expProg = pow2 (pred id)`, cost bound `3*(n+1)^1`). Sanity members discharged (`bitProgClass_zero`, `_id`, `_square`). `bitProgClass_exp_not_polyValued`: the class is provably *not* poly-valued — `expEst` itself has exponential values (via `TierC3.exists_pow_gt_mul` scaled by `2^K`). So the TierC12 necessary condition `id_imp_polyValued` (any `G` identified with `ProgClass` is poly-valued) has no analogue one level up: the growth refutation cannot be replayed against this class, by construction. The identification's necessary condition is now the *positive* one: `id13_imp_exp` — `TierC13ID G` forces `G expEst`, the opposite of TierC12's forcing. `bitProgClass_id_self` calibrates that the identification shape is inhabited at the exhibited class.

### 3. Honesty wiring (discharged)

`bitProgClass_bitLenPoly`: every `BitProgClass` estimator has poly bit-length (payment + poly cost), hence `bitProgClass_adequate` (`BinaryRuntimeAdequate BitProgClass`) and `bitProgClass_honest` (`runtimeOfClass BitProgClass` is honest). `admCircuit_bitLenPoly` replayed from TierC4: the exhibit's output bit-length is poly, so as in TierC4 hardness cannot come from output size — it must come from non-computability. The honesty wiring is therefore identical in shape to TierC10's, with `pow2`'s bit-length charge replacing the polynomial bound.

### 4. Rounding+patch closure and the sharp index (discharged)

`bitProgClass_roundPatchClosure`: `BitProgClass` is closed under TierC9 rounding+patch by construction — `BitProgClass` estimators are Nat-cast, so rounding is the identity for `n ≥ 2`, and the patched estimator is the eval of the explicit `patchBitProg` (`jz`-`jo`-`konst` around `p`), with poly-bounded cost (`patchBitProg_cost_le`: patch cost `= p.cost + (⌊admCircuit 0⌋₊ + ⌊admCircuit 1⌋₊ + 4)`, absorbed into the poly coefficient). Hence `detAddTiedField_iff_sharpP_bitProgClass` (discharged iff for `1 ≤ K`, TierC9's index at `P := BitProgClass` with the discharged closure).

### 5. The joint and the trichotomy composition (discharged modulo the one named field)

`TierC13ID G := ∀ est, G est ↔ BitProgClass est`; `TierC13Joint G := TierC13ID G ∧ TierC13Sharp`. Consumption discharged: `joint_consumption_detAdd` (`TierC13Joint G → DetAddTiedField K BitProgClass`, via the sharp index), `joint_consumption_circuit` / `joint_consumption_tied`, `consume_chain_joint` (Maj-padding chain rides along), and `trichotomy_of_joint` (`TierC13Joint G` + randomized + DET-ADD arms → `TrichotomyRestricted` over `PolyTimeClass (runtimeOfClass BitProgClass) K`). `joint_iff_id_of_sharp` records the TierC11 shape: modulo `TierC13Sharp`, the joint *is* the identification. The full record is `tierc13_verdict`.

### 6. The one named sub-field

`TierC13Sharp := SharpPHardCircuitCountP BitProgClass`, i.e. `¬ BitProgClass admCircuit` — settled #P-hardness of circuit counting relative to the value-faithful class. This is *genuine* external #P-hardness (for `ProgClass` the same statement was a growth triviality, TierC11; the growth proof is dead here by construction since the class permits exponential values — nothing in this loop proves or refutes it). It is named, never inhabited here. With it: the joint, the tied field, and the trichotomy composition all go through (discharged consumption above). Without it: no #P fact is claimed.

## Build receipt

* Dependency oleans rebuilt via wrapper (only in-repo TierC chain files): `FrontierTierC1.lean` … `FrontierTierC12.lean`.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-13 -Command "cd lean; lake env lean -R . FrontierTierC13.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-13 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`BitProg.eval_payment` … `tierc13_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL with one named sub-field.** The TierC12Exp residue is answered structurally: the value-faithful class model `BitProgClass` (poly output bit-length, exponential values allowed) is exhibited with payment, adequacy, honesty, rounding+patch closure, the sharp iff, the sanity members and the witness containment all discharged by construction/induction — and the identification with it has the *positive* necessary condition `G expEst`, escaping the TierC12 growth refutation (the class is provably not poly-valued). The one minimal exact remaining step is the genuine #P-hardness field `TierC13Sharp := ¬ BitProgClass admCircuit` (named, never inhabited here): with it, the joint yields the tied field and the restricted-trichotomy composition (discharged); it is not a growth triviality at this class, so it is the real residue — for the first time in the Tier C chain, the remaining field is the actual #P fact rather than a model artifact. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **OPEN at `P := BitProgClass` as `TierC13Sharp` (tierc-13)** — for the first time the field is the genuine #P fact, not a model artifact. As an abstract field it remains the named face of the residue (class identification ∧ #P-hardness).
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11 `sharpP_progClass` (and non-membership, tierc-10); at `BitProgClass` it is discharged *consumption* modulo `TierC13Sharp` (tierc-13 `joint_consumption_circuit`); refuted at the StepClass index (tierc-7, for cube-count families).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **iff-discharged at `P := BitProgClass`** (tierc-13 `detAddTiedField_iff_sharpP_bitProgClass`), with the field itself consumed modulo `TierC13Sharp`. Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10 `progClass_roundPatchClosure`; tierc-13 `bitProgClass_roundPatchClosure`, by construction). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10 `progClass_adequate`; tierc-13 `bitProgClass_adequate`).
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11, `joint_iff_id`) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12, `exp_refutes_joint`)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12, `exp_refutes_id`)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**: the value-faithful class `BitProgClass` contains `expEst` (`bitProgClass_expEst`), so the genuine-containment property is compatible with a faithful identification; the identification's necessary condition is now `id13_imp_exp` (forces `G expEst`), and the class provably escapes poly-valuedness (`bitProgClass_exp_not_polyValued`). As a G-field it is discharged modulo the new identification `TierC13ID G` — see next.
* `TierC13ID G` (tierc-13, NEW) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∀ est, G est ↔ BitProgClass est`. The faithful-next loop goal: identify the external genuine poly-time TM class with the bit-length-faithful program class. Its compatibility is discharged (`id13_imp_exp` / sanity), and modulo `TierC13Sharp` it *is* the joint (`joint_iff_id_of_sharp`).
* `TierC13Sharp` (tierc-13, NEW) — **THE minimal exact remaining step, OPEN** (named, never inhabited here): `¬ BitProgClass admCircuit`, genuine #P-hardness of circuit counting. This, with `TierC13ID G`, is the Tier C residue.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): the TierC12Exp residue is answered by a genuine bit-length-faithful class model — `BitProgClass` is built by construction (payment, adequacy, honesty, rounding closure, sharp iff, witness containment `bitProgClass_expEst` and non-poly-valuedness all kernel-checked), so the TierC12 growth refutation is escaped: the identification's necessary condition flips to `G expEst` (`id13_imp_exp`), and the full joint→tied-field→trichotomy consumption chain is discharged modulo the single named field `TierC13Sharp` (genuine #P-hardness relative to the faithful class) plus the identification `TierC13ID G`. The Tier C chain's remaining residue is thus, for the first time, the actual #P fact. No P=NP/P!=NP claim.
