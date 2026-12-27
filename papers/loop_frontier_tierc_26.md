# Loop frontier_tierc_26: SETTLEMENT / FRONTIER-LINK — attempt `TierC25Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; exact level 7, exact rejected counts and the complement-probability law, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-25 — `TierC25Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC26.lean`, namespace `FrontierTierC.TierC26`, importing only in-repo TierC25) via the serialized slot (owner tierc-26). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-25 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC25Sharp G`; exact levels `satCircuit 5 = 25`, `satCircuit 6 = 45`; exact complement counting with both-sides non-vacuity for `n≥3`; anti-monotonicity of the rejected set; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-25 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC26Sharp G := ¬ G satCircuit` (proved iff to `TierC25Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC25 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC26Sharp G`. No vacuous `True` marker theorem is included.

### 2. Exact level n=7 (new at tierc-26, discharged)

At `n = 7` the clause triples summing to 7 are `(0,1,6)`, `(0,2,5)`, `(0,3,4)`, `(1,2,4)`, giving `bruteAccept (satPred 7) = 82` and `satCircuit 7 = 82` (`bruteAccept_satPred_seven26`, `satCircuit_seven26`), with `accProb 6 (satPred 6) = 45/64` (`accProb_sat_six26`) and `accProb 7 (satPred 7) = 41/64` (`accProb_sat_seven26`). The `decide` check at this level needs `maxRecDepth 16384` (the n=6 check did not). The exact-value chain now runs 1, 2, 4, 7, 14, 25, 45, 82 for n = 0…7, and it is strictly increasing through level 7 (`satCircuit_chain_increasing26`: 7 < 14 < 25 < 45 < 82) — a concrete calibration, not a general monotonicity claim.

### 3. Exact rejected counts and the complement-probability law (new at tierc-26, discharged)

The complement counts at levels 5 and 6 are `32 - 25 = 7` and `64 - 45 = 19` (`bruteAccept_rejected_five26`, `bruteAccept_rejected_six26`). The probability face of the TierC25 complement partition is now discharged: `accProb_complement_add26` — `accProb n (fun x => !satPred n x) + accProb n (satPred n) = 1` for every n — hence the rejected mass is exactly `1 - accProb n (satPred n)` (`accProb_rejected26`). Complementing twice is the identity on the brute count: `bruteAccept_double_complement26` (`bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n)`), i.e. complementation is an involution.

### 4. The three-way factorization (replayed from tierc-25)

`TierC26CompletenessField` (the Mint56 chain as written), `TierC25Sharp G` (FP non-membership), `TierC25ID G` (identification). The joint is proved exactly equal to the three-way package (`joint26_iff_threeWay`), with the citation discharged as written. The minimal exact remaining step is exactly the joint `TierC25Joint G` (`joint26_iff_joint25`).

### 5. The hardness witness (discharged, conditional on the named field)

`TierC26Sharp G := ¬ G satCircuit` (proved iff to `TierC25Sharp G`, `sharp26_iff_sharp25`). With it: tied hardness (`sharp26_imp_tiedHardness_sat`), `CircuitCountTiedHardness satCircuit K` (`sharp26_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp26_imp_genuine_instance_sat`), the restricted trichotomy (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp26_iff_tiedHardness_sat` for `1 ≤ K`). Full witness in `consume_all_sat` — sharp field + inhabited chain, no remaining chain hypothesis. Presentation transfer (`sharp26_imp_neq`) and subclass heredity as exact iff (`sharp26_imp_subclass`, `sharp26_iff_all_subclasses`) replayed.

### 6. The honesty wiring (discharged)

`runtimeHonest26` unconditional (TierC4 via TierC25); `id26_imp_adequate` / `id26_imp_adm` / `id26_imp_exp` from `TierC26ID G`; `bitProgClass_honest26` at the exhibited class; output-size discharges replayed (`satCircuit_bitLenPoly26`, `satCircuit_bitLen_le26`).

### 7. The joint separation shape + trichotomy (discharged)

`TierC26Joint G := TierC25Joint G` (proved iff to `TierC25Joint G`) yields `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat26`), `joint_imp_neq26`, `joint_imp_subclass_sharp26`, and the restricted trichotomy at the candidate (`joint_trichotomy_sat26`, taking the minimal remaining step `TierC25Joint G` directly). Full record: `tierc26_verdict`.

### 8. Calibration (discharged)

The sharp conjunct holds at the empty class (`sharp26_empty`) and tied hardness is inhabited there (`tiedHardness_empty26_sat`), but the empty class fails `TierC26ID G` (`not_id26_empty`) and the joint (`not_joint26_empty`). The Mint56 absolute exact-arm refutation at the exhibit is replayed (`not_exactCountingIsHardField_sat26`). No parity argument is claimed for the candidate; no `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency olean: `FrontierTierC25.olean` was absent from the search path; built it in-slot via `lake env lean -R . -o .lake\build\lib\lean\FrontierTierC25.olean FrontierTierC25.lean` (in-repo dependency only), then built TierC26.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-26 -Command "cd PvNP-Lean\lean; lake env lean -R . FrontierTierC26.lean"` → `BUILD-END owner=tierc-26 EXIT=0`, 0 errors. (Interim failures, both in new TierC26 content and both fixed: the n=7 `decide` hit `maxRecDepth` — fixed with `set_option maxRecDepth 16384 in` placed before the docstring; a first placement after the docstring was a parse error and was corrected.)
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc26_verdict`): `cnfChain_inhabited` and `chain_witness_calibration26` have no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). 0 `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-25, `TierC25Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), the hardness witness is factorized three ways (exact, `joint26_iff_threeWay`), and the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC26Sharp G := ¬ G satCircuit` (proved iff to `TierC25Sharp G`). Two genuinely new discharges distinguish this loop from a bare relabel: (i) exact level 7, `satCircuit 7 = 82` with `accProb 7 = 41/64` and `accProb 6 = 45/64`, and the strictly increasing chain 7 < 14 < 25 < 45 < 82 (`satCircuit_seven26`, `satCircuit_chain_increasing26`); (ii) exact rejected counts at levels 5–6 (7 and 19), the complement-probability law `accProb(rejected) + accProb(accepted) = 1` (`accProb_complement_add26`, `accProb_rejected26`), and double-complement involution (`bruteAccept_double_complement26`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest26`, `id26_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat26`), the joint separation shape (`joint_separation_sat26`), the presentation transfer (`sharp26_imp_neq`), and the reflection index (`sharp26_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is exactly the conjunction `TierC25Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5); **REFUTED at the `satCircuit` exhibit (tierc-22, `not_exactCountingIsHardField_sat`)** (false for every estimator; too strong as a hardness face), replayed at tierc-23/24/25/26 (`not_exactCountingIsHardField_sat26`). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL as an abstract `P`-relative field; **DISCHARGED at `P := ProgClass` (tierc-11, `sharpP_progClass`) by growth-triviality**; **DISCHARGED at `P := BitProgClass` as a statement (tierc-14, `not_bitProgClass_admCircuit`) by parity, but REFUTED as #P-hardness** (the exhibit is FP-easy). As an abstract field it remains the named face of the residue.
* `CircuitCountTiedHardness` (TierC3) — discharged at `ProgClass` via tierc-11; **discharged outright at `BitProgClass` (tierc-14, `circuitCountTiedHardness_bitProgClass`)** via the discharged sharpness (toy-class statement, not a #P fact); refuted at the StepClass index (tierc-7, for cube-count families); **at the changed exhibit: `sharp26_imp_circuitCountTiedHardness_sat` (tierc-26) conditional on the named `TierC26Sharp G`, with the chain witness discharged (`consume_all_sat`, `cnfChain_inhabited`).**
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
* `TierC24Sharp G` / `TierC24ID G` / `TierC24Joint G` (tierc-24) — **SUPERSEDED (tierc-25) by `TierC25Sharp G` / `TierC25ID G` / `TierC25Joint G` (proved iff)**; Mint56 chain discharge replayed (identity witness, vacuous). New at tierc-25: exact levels 5–6, complement counting, anti-monotonicity. All reductions discharged.
* `TierC25Sharp G` / `TierC25ID G` / `TierC25Joint G` (tierc-25) — **SUPERSEDED (tierc-26) by `TierC26Sharp G` / `TierC26ID G` / `TierC26Joint G` (proved iff)**; Mint56 chain discharge replayed (identity witness, vacuous). New at tierc-26: exact level 7 (`satCircuit_seven26`), exact rejected counts, complement-probability law. All reductions discharged.
* `TierC26Sharp G` / `TierC26ID G` / `TierC26Joint G` (tierc-26) — **NEW, OPEN (the genuine residue, at the `satCircuit` exhibit; Tier C last residue)**: the named field restated, the witness factorized three ways (`joint26_iff_threeWay`), exact level 7 and the complement-probability law discharged, presentation transfer (`sharp26_imp_neq`), and the chain discharge replayed. All reductions are discharged (`consume_all_sat`, `runtimeHonest26`, `trichotomy_sat`, `joint_separation_sat26`, `sharp26_iff_tiedHardness_sat`). No #P-hardness claimed.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here; **`CnfCountingReductionChain` discharged as written at tierc-16 (`cnfChain_inhabited`, identity pair) — vacuous Prop, replayed at tierc-17, tierc-20, tierc-21, tierc-22, tierc-23, tierc-24, tierc-25 and tierc-26.**

Pathmap addendum (this room): the tierc-25 genuine residue `TierC25Sharp G := ¬ G satCircuit` is relabeled `TierC26Sharp G` (proved iff, `sharp26_iff_sharp25`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. New at tierc-26: (i) exact level 7 — `satCircuit 7 = 82` by direct brute-force evaluation with raised recursion depth (`satCircuit_seven26`), `accProb 6 = 45/64`, `accProb 7 = 41/64`, and the strictly increasing small-level chain (`satCircuit_chain_increasing26`); (ii) exact rejected counts at levels 5–6 (7 and 19) and the complement-probability law (`accProb_complement_add26`, `accProb_rejected26`), with double-complement involution (`bruteAccept_double_complement26`); (iii) the witness factorized three ways (`joint26_iff_threeWay`: identification ∧ completeness citation ∧ FP non-membership, with the citation discharged as written); (iv) non-membership transfers to every `G`-computed estimator (`sharp26_imp_neq`). All reductions are discharged conditional on the named field: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat26` on the minimal remaining step `TierC25Joint G`), the honesty wiring (`runtimeHonest26` unconditional, `id26_imp_adequate` from `TierC26ID G`, `bitProgClass_honest26` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat26`), and the reflection index (`sharp26_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC25Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
