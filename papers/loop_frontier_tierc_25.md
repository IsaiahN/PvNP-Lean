# Loop frontier_tierc_25: SETTLEMENT / FRONTIER-LINK — attempt `TierC24Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; exact levels 5–6, complement counting, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-24 — `TierC24Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC25.lean`, namespace `FrontierTierC.TierC25`, importing only in-repo TierC24) via the serialized slot (owner tierc-25). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-24 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC24Sharp G`; first non-vacuous levels `satCircuit 3 = 7`, `satCircuit 4 = 14`; exact probability threshold `accProb = 1 ↔ n < 3`; Monte-Carlo arms + monotonicity; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-24 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC25Sharp G := ¬ G satCircuit` (proved iff to `TierC24Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC24 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC25Sharp G`. No vacuous `True` marker theorem is included.

### 2. Exact levels n=5,6 (new at tierc-25, discharged)

By direct brute-force evaluation (`by decide`): at `n = 5` the clause triples summing to 5 are `(0,1,4)` and `(0,2,3)`, falsifying 7 of 32 assignments, so `bruteAccept (satPred 5) = 25` and `satCircuit 5 = 25` (`bruteAccept_satPred_five25`, `satCircuit_five25`), and `accProb 5 (satPred 5) = 25/32` (`accProb_sat_five25`). At `n = 6` the triples are `(0,1,5)`, `(0,2,4)`, `(1,2,3)`, giving `bruteAccept (satPred 6) = 45` and `satCircuit 6 = 45` (`bruteAccept_satPred_six25`, `satCircuit_six25`; the intermediate value 56 was rejected by the `decide` check and corrected to 45). The exact-value chain now runs 1, 2, 4, 7, 14, 25, 45 for n = 0…6.

### 3. Complement counting (new at tierc-25, discharged)

Accepted and rejected assignments partition the cube exactly: `bruteAccept_complement25`: `bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2^n` for every n; in ℝ the complement mass is `2^n - satCircuit n` (`satCircuit_complement25`). For `n ≥ 3` both sides are positive — the complement contains the all-false assignment (`complement_pos25`, via `Finset.single_le_sum` at that point), the accepted set contains the all-true assignment (`accept_pos25`) — so the candidate is non-vacuous on both sides at every non-vacuous level. The candidate is not the full-cube function: `satCircuit_ne_fullCube25` (already at n=3, `7 ≠ 8`).

### 4. Anti-monotonicity of the complement (new at tierc-25, discharged)

The rejected set is downward-closed: if `y` is rejected and `x ≤ y` pointwise then `x` is rejected (`satPred_false_mono25`), the contrapositive of TierC24 `satPred_mono24`. Consistency: the all-false assignment is the bottom of the rejected family (`satPred_allFalse25`).

### 5. The three-way factorization (replayed from tierc-24)

`TierC25CompletenessField` (the Mint56 chain as written), `TierC24Sharp G` (FP non-membership), `TierC24ID G` (identification). The joint is proved exactly equal to the three-way package (`joint25_iff_threeWay`), with the citation discharged as written. The minimal exact remaining step is exactly the joint `TierC24Joint G` (`joint25_iff_joint24`).

### 6. The hardness witness (discharged, conditional on the named field)

`TierC25Sharp G := ¬ G satCircuit` (proved iff to `TierC24Sharp G`, `sharp25_iff_sharp24`). With it: tied hardness (`sharp25_imp_tiedHardness_sat`), `CircuitCountTiedHardness satCircuit K` (`sharp25_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp25_imp_genuine_instance_sat`), the restricted trichotomy (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp25_iff_tiedHardness_sat` for `1 ≤ K`). Full witness in `consume_all_sat` — sharp field + inhabited chain, no remaining chain hypothesis. Presentation transfer (`sharp25_imp_neq`) and subclass heredity as exact iff (`sharp25_imp_subclass`, `sharp25_iff_all_subclasses`) replayed.

### 7. The honesty wiring (discharged)

`runtimeHonest25` unconditional (TierC4 via TierC24); `id25_imp_adequate` / `id25_imp_adm` / `id25_imp_exp` from `TierC25ID G`; `bitProgClass_honest25` at the exhibited class; output-size discharges replayed (`satCircuit_bitLenPoly25`, `satCircuit_bitLen_le25`).

### 8. The joint separation shape + trichotomy (discharged)

`TierC25Joint G := TierC24Joint G` (proved iff to `TierC24Joint G`) yields `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat25`), `joint_imp_neq25`, `joint_imp_subclass_sharp25`, and the restricted trichotomy at the candidate (`joint_trichotomy_sat25`, taking the minimal remaining step `TierC24Joint G` directly). Full record: `tierc25_verdict`.

### 9. Calibration (discharged)

The sharp conjunct holds at the empty class (`sharp25_empty`) and tied hardness is inhabited there (`tiedHardness_empty25_sat`), but the empty class fails `TierC25ID G` (`not_id25_empty`) and the joint (`not_joint25_empty`). The Mint56 absolute exact-arm refutation at the exhibit is replayed (`not_exactCountingIsHardField_sat25`). No parity argument is claimed for the candidate; no `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency olean: `FrontierTierC24.olean` was present alongside the source in `lean/` but not in `.lake/build/lib/lean/`; copied there via the slot wrapper before building (in-repo dependency only).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-25 -Command "cd PvNP-Lean\lean; lake env lean -R . FrontierTierC25.lean"` → `BUILD-END owner=tierc-25 EXIT=0`, 0 errors. (Two interim failures, both in new TierC25 content and both fixed: the guessed value 56 at n=6 — the `decide` check refuted it and the correct value 45 was discharged; and a `Finset.single_le_sum` elaboration issue in `complement_pos25`, fixed by naming the summand function.)
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc25_verdict`): `cnfChain_inhabited` and `chain_witness_calibration25` have no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). 0 `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-24, `TierC24Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), the hardness witness is factorized three ways (exact, `joint25_iff_threeWay`), and the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC25Sharp G := ¬ G satCircuit` (proved iff to `TierC24Sharp G`). Three genuinely new discharges distinguish this loop from a bare relabel: (i) exact levels `satCircuit 5 = 25` and `satCircuit 6 = 45` (`satCircuit_five25`, `satCircuit_six25`), with `accProb 5 = 25/32`; (ii) exact complement counting (`bruteAccept_complement25`, `satCircuit_complement25`) with both-sides non-vacuity for `n ≥ 3` (`complement_pos25`, `accept_pos25`) and separation from the full-cube function (`satCircuit_ne_fullCube25`); (iii) anti-monotonicity of the rejected set (`satPred_false_mono25`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest25`, `id25_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat25`), the joint separation shape (`joint_separation_sat25`), the presentation transfer (`sharp25_imp_neq`), and the reflection index (`sharp25_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is exactly the conjunction `TierC24Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5); **REFUTED at the `satCircuit` exhibit (tierc-22, `not_exactCountingIsHardField_sat`)** (false for every estimator; too strong as a hardness face), replayed at tierc-23/24/25 (`not_exactCountingIsHardField_sat25`). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp25_imp_circuitCountTiedHardness_sat` (tierc-25) conditional on the named `TierC25Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8/9) — **DISCHARGED at `P := ProgClass`** (tierc-11); **DISCHARGED at `P := BitProgClass`** (tierc-14). Remains a named hypothesis only for abstract `P`.
* `RoundPatchClosure K P` (tierc-9) — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `BinaryRuntimeAdequate P` — **DISCHARGED for the exhibited classes** (tierc-10; tierc-13). Remains a named hypothesis only for abstract `P`.
* `TierC10Joint G` (tierc-10) — **REDUCED (tierc-11) to `TierC11ID G`**, then **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a route to settling #P-hardness of circuit counting.
* `TierC11ID G` (tierc-11) — **REFUTED modulo `TierC12Exp G` (tierc-12)**. CLOSED as a statement; its consumption chain is discharged.
* `TierC12Exp G` (tierc-12) — **ANSWERED STRUCTURALLY (tierc-13)**; see tierc-13.
* `TierC13ID G` (tierc-13) — **OPEN as a G-field** (named, never inhabited here since `G` is external): `∃ est, G est ∧ BitProgClass est`. Compatibility discharged (`id13_imp_exp` / sanity); **REFUTED as a faithfulness claim for genuine FP (tierc-14)**: `admCircuit ∈ genuine FP` but `∉ BitProgClass`, so `BitProgClass ⊊ FP` strictly.
* `TierC13Sharp` (tierc-13) — **CLOSED as a statement (tierc-14, discharged by parity); REFUTED as #P-hardness** (expressiveness gap; the exhibit is FP-easy).
* `TierC15Sharp G` / `TierC15ID G` / `TierC15Joint G` (tierc-15) — **SUPERSEDED (tierc-22) by `TierC22Sharp G` / `TierC22ID G` / `TierC22Joint G` (proved iff)**; the candidate `satCircuit` is unchanged. All reductions discharged.
* `TierC16Sharp G` / `TierC16ID G` / `TierC16Joint G` (tierc-16) — **SUPERSEDED (tierc-23) by `TierC23Sharp G` / `TierC23ID G` / `TierC23Joint G` (proved iff)**. All reductions discharged. (Intermediate relabels tierc-17…tierc-22 commute via the iff chain.)
* `TierC21Sharp G` / `TierC21ID G` / `TierC21Joint G` (tierc-21) — **SUPERSEDED (tierc-23) by `TierC23Sharp G` / `TierC23ID G` / `TierC23Joint G` (proved iff)**. All reductions discharged.
* `TierC22Sharp G` / `TierC22ID G` / `TierC22Joint G` (tierc-22) — **SUPERSEDED (tierc-23) by `TierC23Sharp G` / `TierC23ID G` / `TierC23Joint G` (proved iff)**. All reductions discharged.
* `TierC23Sharp G` / `TierC23ID G` / `TierC23Joint G` (tierc-23) — **SUPERSEDED (tierc-24) by `TierC24Sharp G` / `TierC24ID G` / `TierC24Joint G` (proved iff)**. All reductions discharged.
* `TierC24Sharp G` / `TierC24ID G` / `TierC24Joint G` (tierc-24) — **SUPERSEDED (tierc-25) by `TierC25Sharp G` / `TierC25ID G` / `TierC25Joint G` (proved iff)**; Mint56 chain discharge replayed (identity witness, vacuous). New at tierc-25: exact levels 5–6 (`satCircuit_five25`/`satCircuit_six25`), complement counting (`bruteAccept_complement25`), anti-monotonicity (`satPred_false_mono25`). All reductions discharged.
* `TierC25Sharp G` / `TierC25ID G` / `TierC25Joint G` (tierc-25) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit; Tier C last residue)**: the named field restated, the witness factorized three ways (`joint25_iff_threeWay`), exact levels 5–6 and complement counting discharged, presentation transfer (`sharp25_imp_neq`), and the chain discharge replayed. All reductions are discharged (`consume_all_sat`, `runtimeHonest25`, `trichotomy_sat`, `joint_separation_sat25`, `sharp25_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, replayed at tierc-17, tierc-20, tierc-21, tierc-22, tierc-23, tierc-24 and tierc-25.**

Pathmap addendum (this room): the tierc-24 genuine residue `TierC24Sharp G := ¬ G satCircuit` is relabeled `TierC25Sharp G` (proved iff, `sharp25_iff_sharp24`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. New at tierc-25: (i) exact levels 5–6 — `satCircuit 5 = 25` and `satCircuit 6 = 45` by direct brute-force evaluation (`satCircuit_five25`, `satCircuit_six25`), with `accProb 5 = 25/32` (`accProb_sat_five25`); (ii) exact complement counting — the rejected assignments are counted exactly and partition the cube with the accepted ones (`bruteAccept_complement25`, `satCircuit_complement25`), both sides positive for `n ≥ 3` (`complement_pos25`, `accept_pos25`), and the candidate is not the full-cube function (`satCircuit_ne_fullCube25`); (iii) anti-monotonicity of the rejected set (`satPred_false_mono25`, `satPred_allFalse25`); (iv) the witness factorized three ways (`joint25_iff_threeWay`: identification ∧ completeness citation ∧ FP non-membership, with the citation discharged as written); (v) non-membership transfers to every `G`-computed estimator (`sharp25_imp_neq`). All reductions are discharged conditional on the named field: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat25` on the minimal remaining step `TierC24Joint G`), the honesty wiring (`runtimeHonest25` unconditional, `id25_imp_adequate` from `TierC25ID G`, `bitProgClass_honest25` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat25`), and the reflection index (`sharp25_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC24Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
