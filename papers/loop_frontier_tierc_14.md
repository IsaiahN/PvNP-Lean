# Loop frontier_tierc_14: SETTLEMENT / FRONTIER-LINK — `TierC13Sharp` attempted: the named statement is DISCHARGED by parity, but as an expressiveness gap, not #P-hardness; the genuine #P residue remains open with a changed exhibit

DECIDES: whether the TierC13 named residue — `TierC13Sharp := ¬ BitProgClass admCircuit`, billed as genuine #P-hardness of circuit counting relative to the value-faithful class — can be settled, and whether settling it in that form would settle any #P fact.
HOURS: one separate Lean file (`lean/FrontierTierC14.lean`, namespace `FrontierTierC.TierC14`, importing only in-repo `FrontierTierC13`/`FrontierTierC11`) via the serialized slot (owner tierc-14). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-13 (`TierC13Sharp` named as the minimal exact remaining step; growth refutation dead by construction since `BitProgClass` permits exponential values; identification's necessary condition `id13_imp_exp` discharged).
ANALOGUE: tierc-11's odd-input majority count (`admCircuit (2m+1) = 2^(2m)`, flip-pairing) — TierC14 replays the same involution-sum shape one level up, with the half-swap involution on `Cube (2m)` giving a parity recursion instead of an exact count.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the Mint56 cited fields, and the genuine #P residue below are named, never inhabited here.

## Result: the named statement `TierC13Sharp` is DISCHARGED (kernel-checked) — by parity of the toy language, with the #P-hardness reading REFUTED by calibration (kernel-checked proof + external FP fact)

### 1. Monotonicity and parity stabilisation of `BitProg` (discharged)

`eval_mono_ge_two`: every `BitProg` eval is monotone on arguments ≥ 2, by induction — on `n ≥ 2` the `jz`/`jo` tests both take the else branch, and `succ`/`add`/`mul`/`pred`/`pow2` all preserve order.

`parity_eventually_const_even`: for every program `p` there are `N, c ≤ 1` with `p.eval (2m) % 2 = c` for all `m ≥ N`, by induction on `p`. The combinator cases are parity algebra (`add`/`mul`/`succ` on the constant); `jz`/`jo` reduce to the else branch at even arguments; `pred`/`pow2` are handled by the monotone dichotomy (either some value at an even argument ≥ 1, hence all later ones are by monotonicity, or all are 0). So the parity of any program at even inputs is eventually constant — a rigid invariant of the language.

### 2. Parity recursion for the exhibit (discharged)

Let `A n = bruteAccept (majPred n)`, so `⌊admCircuit n⌋₊ = A n` (TierC4). The half-swap on `Cube (2m)` — swap the two halves of the coordinates (`halfShift`, addition of `m` modulo `2m`) — is an involution (`halfShift_involutive`, `halfSwap_involutive`) preserving weight and hence `majPred` (`wt_halfSwap`, `majPred_halfSwap`). Its fixed points are exactly the doubled points of `Cube m` (`halfSwap_dbl`, `dbl_rst_of_fixed`, bijection `rst`/`dbl` reusing the `Fin.sum_univ_add` split for `wt_dbl : wt (dbl y) = 2 · wt y`), so the fixed-point majority sum is exactly `A m` (`fixed_sum_eq`). The off-fixed-point part is even: `Finset.sum_involution` over `ZMod 2` (the summand is invariant, and on the non-fixed set the involution has no fixed point where the summand is 1), cast back to `ℕ` via `ZMod.natCast_eq_zero_iff` (`even_offFixed`). Hence

`adm_parity_rec : A (2m) % 2 = A m % 2`.

Iterating from TierC11's odd values `A 1 = 1` and `A 3 = 4`: `adm_parity_pow2 : A (2^(t+1)) % 2 = 1` and `adm_parity_three_pow2 : A (3 * 2^(t+1)) % 2 = 0`, for all `t`.

### 3. The contradiction (discharged)

`not_bitProgClass_admCircuit`: a program computing `admCircuit` agrees with `A` at every input (`admCircuit_floor` + the class equation), so its even-argument parity is `A (2m) % 2`. By parity stabilisation it is eventually a constant `cpar`; taking `t = N` (so `2^t ≥ N` and `3·2^t ≥ N` by `Nat.lt_pow_self`), the two families force `cpar = 1` and `cpar = 0`. Hence `tierc13Sharp : TierC13.TierC13Sharp` outright, and with it the TierC13 consumption goes through without the named conjunct: `detAddTiedField_bitProgClass`, `circuitCountTiedHardness_bitProgClass`, `trichotomy_bitProgClass` (randomized and DET-ADD arms still named hypotheses). Full record: `tierc14_verdict`.

### 4. Calibration: why this is not #P-hardness (load-bearing)

The majority count `admCircuit` is in genuine FP: it is the binomial sum `∑_{k>n/2} C(n,k)`, computable in polynomial time by DP (equivalently by the closed forms on odd inputs and the central-binomial correction on even inputs). So `¬ BitProgClass admCircuit` proves that the toy class is strictly weaker than FP as a class of functions — an expressiveness gap of the `BitProg` language (stable parity at even inputs is a property genuine FP demonstrably lacks: the exhibit itself, in FP, has unstable even-input parity, §2) — and it proves nothing about #P-hardness of circuit counting. In particular the TierC4/TierC13 narrative billing `admCircuit` as the #P-hard exhibit does not survive this loop: the exhibit is FP-easy, so `SharpPHardCircuitCountP` relative to genuine FP is *false* for this exhibit, not merely open. The genuine #P residue is therefore re-stated with a changed exhibit: a genuinely #P-complete counting family (e.g. #SAT / permanent counting) relative to genuine FP — not attempted here, and not claimed. The kernel-checked content of this loop is exactly the non-membership (§3) and its consumption; the FP-membership of `admCircuit` is the external calibration fact that fixes the interpretation (recorded in-file as `sharp_is_expressiveness_gap`).

## Build receipt

* Dependency oleans: `FrontierTierC13.olean` built via wrapper with `-o` (in-repo TierC chain only; TierC11 and earlier oleans already in `.lake/build/lib/lean`) and copied into the lake search path.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-14 -Command "cd lean; lake env lean -R . FrontierTierC14.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-14 EXIT=0`, 0 errors, 0 warnings.
* `#print axioms` for all items (`eval_mono_ge_two` … `tierc14_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio; `sharp_is_expressiveness_gap` depends on no axioms). No `sorryAx` anywhere.

## Verdict

**CLOSED as a statement, REFUTED as #P-hardness.** The TierC13 named field `TierC13Sharp := ¬ BitProgClass admCircuit` is discharged outright (`not_bitProgClass_admCircuit`, `tierc13Sharp`), by a two-step invariant (program parity stabilises at even inputs; the majority count's parity satisfies `A(2m) % 2 = A(m) % 2` and hence oscillates on the families `2^(t+1)` vs `3·2^(t+1)`). The TierC13 joint consumption (tied field, circuit-count tied hardness, restricted trichotomy) therefore goes through at `BitProgClass` without the named conjunct. But the settlement this was billed as does not follow: `admCircuit` is in genuine FP, so the non-membership is an expressiveness gap of the toy language, not #P-hardness, and the genuine #P-hardness residue (a genuinely #P-complete family relative to genuine FP) remains open — with the exhibit now required to change. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but CALIBRATED as an expressiveness gap, not #P-hardness** (the exhibit is in genuine FP). As an abstract field it remains the named face of the residue (class identification ∧ #P-hardness), now with the exhibit to be changed to a genuinely #P-complete family.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness; refuted at the StepClass index (tierc-7, for cube-count families). The discharged instance is a toy-class statement, not a #P fact (see previous item).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **DISCHARGED at `P := BitProgClass`** (tierc-14, `detAddTiedField_bitProgClass`). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13).
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**; see tierc-13.
* `TierC13ID G` (tierc-13) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∀ est, G est ↔ BitProgClass est`. Its compatibility is discharged (`id13_imp_exp` / sanity); **new calibration (tierc-14): this identification is now REFUTED as a faithfulness claim for genuine FP**, since `admCircuit ∈ genuine FP` but `admCircuit ∉ BitProgClass` — `BitProgClass ⊊ FP` strictly, so no identification of `BitProgClass` with genuine FP can hold. The faithful-next goal must use a class model at least as expressive as FP on counting functions.
* `TierC13Sharp` (tierc-13) — **CLOSED as a statement (tierc-14, `tierc13Sharp` discharged by parity); REFUTED as #P-hardness** (expressiveness gap; the exhibit is FP-easy). The genuine residue it was billed as — #P-hardness of circuit counting relative to genuine FP — is **OPEN, with the exhibit changed to a genuinely #P-complete family (e.g. #SAT)**: not attempted here, not claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): the TierC13Sharp residue is closed as a statement by a parity invariant of the toy language — program parity stabilises at even inputs (`parity_eventually_const_even`, via monotonicity) while the majority count satisfies `A(2m) % 2 = A(m) % 2` (`adm_parity_rec`, half-swap involution + ZMod-2 involution sum), so it oscillates on `2^(t+1)` vs `3·2^(t+1)` and no program computes it (`not_bitProgClass_admCircuit`); the TierC13 consumption chain then goes through outright (`tierc14_verdict`). The calibration flips the meaning: since the majority count is in genuine FP, the result refutes `BitProgClass` as a faithful model of FP (`BitProgClass ⊊ FP`) rather than settling #P-hardness, and the Tier C route to #P-hardness must change its exhibit to a genuinely #P-complete family and its class model to one at least FP-faithful on counting functions. No P=NP/P!=NP claim.
