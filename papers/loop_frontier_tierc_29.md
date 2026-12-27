# Loop frontier_tierc_29: SETTLEMENT / FRONTIER-LINK — attempt `TierC28Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; exact level 10, exact rejected count at level 10, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-28 — `TierC28Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC29.lean`, namespace `FrontierTierC.TierC29`, importing only in-repo TierC28) via the serialized slot (owner tierc-29). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-28 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC28Sharp G`; exact level `satCircuit 9 = 252`, `accProb 9 = 63/128`; exact rejected count 260 at n=9; complement-probability law; double-complement involution; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-28 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC29Sharp G := ¬ G satCircuit` (proved iff to `TierC28Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC28 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC29Sharp G`. No vacuous `True` marker theorem is included.

### 2. Exact level n=10 (new at tierc-29, discharged)

At `n = 10` the clause triples summing to 10 are `(0,1,9)`, `(0,2,8)`, `(0,3,7)`, `(0,4,6)`, `(1,2,7)`, `(1,3,6)`, `(1,4,5)`, `(2,3,5)`, giving `bruteAccept (satPred 10) = 463` and `satCircuit 10 = 463` (`bruteAccept_satPred_ten29`, `satCircuit_ten29`), with `accProb 9 (satPred 9) = 63/128` and `accProb 10 (satPred 10) = 463/1024` (`accProb_sat_ten29`). The `decide` checks at this level need `maxRecDepth 131072` and `maxHeartbeats 1000000`. The exact-value chain now runs 1, 2, 4, 7, 14, 25, 45, 82, 149, 252, 463 for n = 0…10, and it is strictly increasing through level 10 (`satCircuit_chain_increasing29`: 82 < 149 < 252 < 463) — a concrete calibration, not a general monotonicity claim.

### 3. Exact rejected count at level 10 (new at tierc-29, discharged)

The complement count at level 10 is `1024 - 463 = 561` (`bruteAccept_rejected_ten29`). Exact rejected counts 7/19/46/107/260 at levels 5–9, the complement-probability law, and the double-complement involution are replayed from tierc-26/27/28.

### 4. The three-way factorization (replayed from tierc-28)

`TierC29CompletenessField` (the Mint56 chain as written), `TierC28Sharp G` (FP non-membership), `TierC28ID G` (identification). The joint is proved exactly equal to the three-way package (`joint27_iff_threeWay`), with the citation discharged as written. The minimal exact remaining step is exactly the joint `TierC28Joint G` (`joint27_iff_joint26`).

### 5. The hardness witness (discharged, conditional on the named field)

`TierC29Sharp G := ¬ G satCircuit` (proved iff to `TierC28Sharp G`, `sharp27_iff_sharp26`). With it: tied hardness (`sharp27_imp_tiedHardness_sat`), `CircuitCountTiedHardness satCircuit K` (`sharp27_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp27_imp_genuine_instance_sat`), the restricted trichotomy (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp27_iff_tiedHardness_sat` for `1 ≤ K`). Full witness in `consume_all_sat` — sharp field + inhabited chain, no remaining chain hypothesis. Presentation transfer (`sharp27_imp_neq`) and subclass heredity as exact iff (`sharp27_imp_subclass`, `sharp27_iff_all_subclasses`) replayed.

### 6. The honesty wiring (discharged)

`runtimeHonest27` unconditional (TierC4 via TierC28); `id27_imp_adequate` / `id27_imp_adm` / `id27_imp_exp` from `TierC29ID G`; `bitProgClass_honest27` at the exhibited class; output-size discharges replayed (`satCircuit_bitLenPoly27`, `satCircuit_bitLen_le27`).

### 7. The joint separation shape + trichotomy (discharged)

`TierC29Joint G := TierC28Joint G` (proved iff to `TierC28Joint G`) yields `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat27`), `joint_imp_neq27`, `joint_imp_subclass_sharp27`, and the restricted trichotomy at the candidate (`joint_trichotomy_sat27`, taking the minimal remaining step `TierC28Joint G` directly). Full record: `tierc29_verdict`.

### 8. Calibration (discharged)

The sharp conjunct holds at the empty class (`sharp27_empty`) and tied hardness is inhabited there (`tiedHardness_empty27_sat`), but the empty class fails `TierC29ID G` (`not_id27_empty`) and the joint (`not_joint27_empty`). The Mint56 absolute exact-arm refutation at the exhibit is replayed (`not_exactCountingIsHardField_sat27`). No parity argument is claimed for the candidate; no `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency oleans: `FrontierTierC25/26/27/28.olean` were absent from the search path (`.lake/build/lib/lean`); built in-slot via `lake env lean -R . -o FrontierTierC25.olean FrontierTierC25.lean` etc. (in-repo dependencies only), copied the oleans into `.lake/build/lib/lean/`, then built TierC29.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-29 -Command "cd lean; lake env lean -R . FrontierTierC29.lean"` → `BUILD-END owner=tierc-29 EXIT=0`, 0 errors.
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc29_verdict`): `cnfChain_inhabited` and `chain_witness_calibration27` have no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). 0 `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-28, `TierC28Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), the hardness witness is factorized three ways (exact, `joint27_iff_threeWay`), and the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC29Sharp G := ¬ G satCircuit` (proved iff to `TierC28Sharp G`). Two genuinely new discharges distinguish this loop from a bare relabel: (i) exact level 10, `satCircuit 10 = 463` with `accProb 10 = 463/1024` and the strictly increasing chain 82 < 149 < 252 < 463 (`satCircuit_ten29`, `satCircuit_chain_increasing29`); (ii) exact rejected count at level 10 (561) (`bruteAccept_rejected_ten29`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest27`, `id27_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat27`), the joint separation shape (`joint_separation_sat27`), the presentation transfer (`sharp27_imp_neq`), and the reflection index (`sharp27_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is exactly the conjunction `TierC28Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list: all TierC28 entries carried forward with `TierC28Sharp G / TierC28ID G / TierC28Joint G` SUPERSEDED (tierc-29) by `TierC29Sharp G / TierC29ID G / TierC29Joint G` (proved iff); Mint56 chain discharge replayed (identity witness, vacuous); new at tierc-29: exact level 10 (`satCircuit_ten29`), exact rejected count 561. All reductions discharged. The genuine residue `TierC29Sharp G` remains OPEN (named, never inhabited here since `G` is external). No #P-hardness claimed.

Pathmap addendum (this room): the tierc-28 genuine residue `TierC28Sharp G := ¬ G satCircuit` is relabeled `TierC29Sharp G` (proved iff, `sharp27_iff_sharp26`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. New at tierc-29: (i) exact level 10 — `satCircuit 10 = 463` by direct brute-force evaluation with raised recursion depth and heartbeat limit (`satCircuit_ten29`), `accProb 9 = 63/128`, `accProb 10 = 463/1024`, and the strictly increasing small-level chain (`satCircuit_chain_increasing29`: 82 < 149 < 252 < 463); (ii) exact rejected count at level 10 (561) (`bruteAccept_rejected_ten29`); (iii) the witness factorized three ways (`joint27_iff_threeWay`: identification ∧ completeness citation ∧ FP non-membership, with the citation discharged as written); (iv) non-membership transfers to every `G`-computed estimator (`sharp27_imp_neq`). All reductions are discharged conditional on the named field: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat27` on the minimal remaining step `TierC28Joint G`), the honesty wiring (`runtimeHonest27` unconditional, `id27_imp_adequate` from `TierC29ID G`, `bitProgClass_honest27` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat27`), and the reflection index (`sharp27_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC28Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
