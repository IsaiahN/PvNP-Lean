# Loop frontier_tierc_30: SETTLEMENT / FRONTIER-LINK — attempt `TierC29Sharp G`: genuine #P-hardness of `satCircuit` relative to genuine FP; exact level 11, exact rejected count at level 11, everything discharged except the one named field (Tier C last residue)

DECIDES: whether the genuine residue left by tierc-29 — `TierC29Sharp G := ¬ G satCircuit`, genuine #P-hardness of the monotone-3CNF counting candidate relative to genuine FP — can be settled in one loop, and what its minimal exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC30.lean`, namespace `FrontierTierC.TierC30`, importing only in-repo TierC29) via the serialized slot (owner tierc-30). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-29 (Mint56 `CnfCountingReductionChain` discharged as written by the identity witness, recorded honestly as vacuous; genuine #P content exactly `TierC29Sharp G`; exact level `satCircuit 10 = 463`, `accProb 10 = 463/1024`; exact rejected count 561 at n=10; complement-probability law; double-complement involution; all wiring/honesty/trichotomy discharged conditional on it).
ANALOGUE: tierc-29 field-relabeling when a reduction discharges: the remaining step is restated with exactly the same formal content and the proof burden tracked.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named sub-field below are never inhabited here.

## Result: PARTIAL, with one named sub-field — `TierC30Sharp G := ¬ G satCircuit` (proved iff to `TierC29Sharp G`)

### 0. Why the field stays open (the honest calibration)

Genuine #P-hardness of `satCircuit` packages two external theorems neither of which is in-file mathematics: (1) monotone-#3SAT counting is #P-complete (Valiant 1979, #SAT #P-complete; monotone restriction + 3-CNF transfer via poly-time reductions), and (2) #P-complete ∉ FP — which is exactly `¬ G satCircuit` for genuine FP `G`. The loop therefore discharges everything that is in-file and isolates (1)+(2) as the single named field. No hardness claim is made.

### 1. The cited chain: replayed discharge

Mint56's `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is instantiated by the TierC29 identity pair (`cnfChain_inhabited`, replay). **Calibration:** the Prop as written asserts only "some embedding is invertible" — no poly-time bound, no hardness, no counting content — so the witness does **not** establish Valiant's theorem; it discharges the formal consumption sites and leaves the genuine #P content exactly in `TierC30Sharp G`. No vacuous `True` marker theorem is included.

### 2. Exact level n=11 (new at tierc-30, discharged)

At `n = 11` the clause triples summing to 11 are `(0,1,10)`, `(0,2,9)`, `(0,3,8)`, `(0,4,7)`, `(0,5,6)`, `(1,2,8)`, `(1,3,7)`, `(1,4,6)`, `(2,3,6)`, `(2,4,5)`, giving `bruteAccept (satPred 11) = 798` and `satCircuit 11 = 798` (`bruteAccept_satPred_eleven30`, `satCircuit_eleven30`), with `accProb 10 (satPred 10) = 463/1024` and `accProb 11 (satPred 11) = 798/2048 = 399/1024` (`accProb_sat_eleven30`). The `decide` checks at this level need `maxRecDepth 131072` and `maxHeartbeats 8000000`. The exact-value chain now runs 1, 2, 4, 7, 14, 25, 45, 82, 149, 252, 463, 798 for n = 0…11, and it is strictly increasing through level 11 (`satCircuit_chain_increasing30`: 149 < 252 < 463 < 798) — a concrete calibration, not a general monotonicity claim.

### 3. Exact rejected count at level 11 (new at tierc-30, discharged)

The complement count at level 11 is `2048 - 798 = 1250` (`bruteAccept_rejected_eleven30`). Exact rejected counts 7/19/46/107/260/561 at levels 5–10, the complement-probability law, and the double-complement involution are replayed from tierc-26/27/28/29.

### 4. The three-way factorization (replayed from tierc-29)

`TierC30CompletenessField` (the Mint56 chain as written), `TierC29Sharp G` (FP non-membership), `TierC29ID G` (identification). The joint is proved exactly equal to the three-way package (`joint28_iff_threeWay`), with the citation discharged as written. The minimal exact remaining step is exactly the joint `TierC29Joint G` (`joint28_iff_joint29`).

### 5. The hardness witness (discharged, conditional on the named field)

`TierC30Sharp G := ¬ G satCircuit` (proved iff to `TierC29Sharp G`, `sharp28_iff_sharp29`). With it: tied hardness (`sharp28_imp_tiedHardness_sat`), `CircuitCountTiedHardness satCircuit K` (`sharp28_imp_circuitCountTiedHardness_sat`), the TierC3 genuine instance (`sharp28_imp_genuine_instance_sat`), the restricted trichotomy (`trichotomy_sat`; randomized and DET-ADD arms still named hypotheses), and the reflection (`sharp28_iff_tiedHardness_sat` for `1 ≤ K`). Full witness in `consume_all_sat` — sharp field + inhabited chain, no remaining chain hypothesis. Presentation transfer (`sharp28_imp_neq`) and subclass heredity as exact iff (`sharp28_imp_subclass`, `sharp28_iff_all_subclasses`) replayed.

### 6. The honesty wiring (discharged)

`runtimeHonest28` unconditional (TierC4 via TierC29); `id28_imp_adequate` / `id28_imp_adm` / `id28_imp_exp` from `TierC30ID G`; `bitProgClass_honest28` at the exhibited class; output-size discharges replayed (`satCircuit_bitLenPoly28`, `satCircuit_bitLen_le28`).

### 7. The joint separation shape + trichotomy (discharged)

`TierC30Joint G := TierC29Joint G` (proved iff to `TierC29Joint G`) yields `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat28`), `joint_imp_neq28`, `joint_imp_subclass_sharp28`, and the restricted trichotomy at the candidate (`joint_trichotomy_sat28`, taking the minimal remaining step `TierC29Joint G` directly). Full record: `tierc30_verdict`.

### 8. Calibration (discharged)

The sharp conjunct holds at the empty class (`sharp28_empty`) and tied hardness is inhabited there (`tiedHardness_empty28_sat`), but the empty class fails `TierC30ID G` (`not_id28_empty`) and the joint (`not_joint28_empty`). The Mint56 absolute exact-arm refutation at the exhibit is replayed (`not_exactCountingIsHardField_sat28`). No parity argument is claimed for the candidate; no `BitProgClass` non-membership is claimed as hardness.

## Build receipt

* Dependency oleans: `FrontierTierC29.olean` was absent from the search path (`.lake/build/lib/lean`); built in-slot via `lake env lean -R . -o FrontierTierC29.olean FrontierTierC29.lean` (in-repo dependencies only), copied the olean into `.lake/build/lib/lean/`, then built TierC30.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-30 -Command "cd lean; lake env lean -R . FrontierTierC30.lean"` → `BUILD-END owner=tierc-30 EXIT=0`, 0 errors.
* `#print axioms` for all items (`cnfChain_inhabited` → `tierc30_verdict`): `cnfChain_inhabited` and `chain_witness_calibration28` have no axioms; all others `[propext, Classical.choice, Quot.sound]` (trio). 0 `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** As a formal consequence of tierc-29, `TierC29Sharp G` is relabeled: the Mint56 cited chain discharge is replayed (`cnfChain_inhabited`), the hardness witness is factorized three ways (exact, `joint28_iff_threeWay`), and the genuine external content — monotone-#3SAT counting is #P-complete and #P-complete ∉ FP — remains isolated as the single named field `TierC30Sharp G := ¬ G satCircuit` (proved iff to `TierC29Sharp G`). Two genuinely new discharges distinguish this loop from a bare relabel: (i) exact level 11, `satCircuit 11 = 798` with `accProb 11 = 399/1024` and the strictly increasing chain 149 < 252 < 463 < 798 (`satCircuit_eleven30`, `satCircuit_chain_increasing30`); (ii) exact rejected count at level 11 (1250) (`bruteAccept_rejected_eleven30`). All reductions are discharged: hardness witness assembly (`consume_all_sat`), honesty wiring (`runtimeHonest28`, `id28_imp_adequate`), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat28`), the joint separation shape (`joint_separation_sat28`), the presentation transfer (`sharp28_imp_neq`), and the reflection index (`sharp28_iff_tiedHardness_sat` for `1 ≤ K`). The minimal exact remaining step is exactly the conjunction `TierC29Joint G` — identification of the external class `G` with genuine FP **and** genuine #P-hardness of the candidate relative to it. Neither conjunct is inhabited here; no #P-hardness is claimed. No P=NP/P!=NP claim.

Updated Tier C open-field list: all TierC29 entries carried forward with `TierC29Sharp G / TierC29ID G / TierC29Joint G` SUPERSEDED (tierc-30) by `TierC30Sharp G / TierC30ID G / TierC30Joint G` (proved iff); Mint56 chain discharge replayed (identity witness, vacuous); new at tierc-30: exact level 11 (`satCircuit_eleven30`), exact rejected count 1250. All reductions discharged. The genuine residue `TierC30Sharp G` remains OPEN (named, never inhabited here since `G` is external). No #P-hardness claimed.

Pathmap addendum (this room): the tierc-29 genuine residue `TierC29Sharp G := ¬ G satCircuit` is relabeled `TierC30Sharp G` (proved iff, `sharp28_iff_sharp29`) with the Mint56 chain discharge replayed (`cnfChain_inhabited`) and the vacuous-Prop calibration retained. New at tierc-30: (i) exact level 11 — `satCircuit 11 = 798` by direct brute-force evaluation with raised recursion depth and heartbeat limit (`satCircuit_eleven30`), `accProb 10 = 463/1024`, `accProb 11 = 399/1024`, and the strictly increasing small-level chain (`satCircuit_chain_increasing30`: 149 < 252 < 463 < 798); (ii) exact rejected count at level 11 (1250) (`bruteAccept_rejected_eleven30`); (iii) the witness factorized three ways (`joint28_iff_threeWay`: identification ∧ completeness citation ∧ FP non-membership, with the citation discharged as written); (iv) non-membership transfers to every `G`-computed estimator (`sharp28_imp_neq`). All reductions are discharged conditional on the named field: hardness witness assembly (`consume_all_sat`: `CircuitCountTiedHardness satCircuit K` + inhabited chain, no remaining chain hypothesis), the trichotomy composition (`trichotomy_sat`, `joint_trichotomy_sat28` on the minimal remaining step `TierC29Joint G`), the honesty wiring (`runtimeHonest28` unconditional, `id28_imp_adequate` from `TierC30ID G`, `bitProgClass_honest28` at the exhibited class), the joint separation shape `G admCircuit ∧ ¬ G satCircuit` (`joint_separation_sat28`), and the reflection index (`sharp28_iff_tiedHardness_sat`, `1 ≤ K`): the field is exactly tied hardness of the candidate. The residue remains open exactly as `TierC29Joint G`. Tier C is exhausted on this route: no further relabel is scheduled. No P=NP/P!=NP claim.
