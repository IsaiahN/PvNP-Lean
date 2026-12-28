# Loop frontier_tierc_33: SETTLEMENT / FRONTIER-LINK — attempt `TierC32Adm G`: the class-identification residue (Tier C last residue)

DECIDES: whether a genuine poly-time class `G` can be identified with the exhibited value-faithful class `BitProgClass` on the exhibit — i.e. whether the import-or-absence decision for `admCircuit` can be settled in favour of a faithful identification, or whether parity monodromy forces admiration (import of `admCircuit`) and hence absence of the identification.
HOURS: one separate Lean file (`lean/FrontierTierC33.lean`, namespace `FrontierTierC.TierC33`, importing only `FrontierTierC32` — deliberately **not** the sibling TierC31 draft, whose exact-level-12 witnesses are not needed here). No existing FrontierB3bMint*.lean file edited; only `FrontierTierC33.lean` among TierC files.
PRIOR CASE: tierc-13 (value-faithful `BitProg`/`BitProgClass`, `bitProgClass_expEst`), tierc-14 (`¬ BitProgClass admCircuit` by parity — an expressiveness gap, not #P-hardness), tierc-15 (`satCircuit` exhibit, `TierC15Sharp G := ¬ G satCircuit`), tierc-32 (identification `TierC32ID G` REFUTED modulo `TierC32Adm G := G admCircuit`).
ANALOGUE: tierc-12 refutation of `ProgClass`-identification modulo `TierC12Exp G` (growth obstruction); tierc-14 parity invariant as the TierC32 refutation leg.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named fields below are never inhabited here.

## Result: REFUTED modulo one minimal named G-field `TierC33Adm G := G admCircuit`

### 0. The import-or-absence decision (formalized)

For every class `G`, either `TierC33Adm G := G admCircuit` holds or it does not (`import_or_absence33`). Parity monodromy forces the fork: `BitProg` evals have eventually-constant parity at even inputs (`parity_monodromy33`, TierC14), while the majority count has unstable parity there (odd at `2^(t+1)`, even at `3*2^(t+1)`, for every `t` — `adm_parity_instability33`). Hence a faithful identification `TierC33ID G := ∀ est, G est ↔ BitProgClass est` forces `¬ G admCircuit` (`id33_imp_not_adm`), and admiration forces absence of the identification (`adm33_refutes_id`). The two cannot co-hold (`not_both_id_and_adm33`). Genuine FP contains `admCircuit` (poly-time binomial DP), so genuine `G` is on the import side and the identification — and with it the joint — is false for it (`joint33_refutes_adm`). This is the DM-class question answered negatively for the exhibited model, now with the decision itself as a theorem.

### 1. What is new in this loop (not a bare relabel)

- **Import-or-absence as decision:** `import_or_absence33` + `not_both_id_and_adm33` / `not_both_adm_and_id33` — the choice is exact, not a case split on a hunch.
- **Parity monodromy as stated invariant:** `parity_monodromy33` (TierC14 replay) against `adm_parity_instability33` (both parities at arbitrarily large even inputs) and `adm_parity_first_witnesses33` (odd at `2`, even at `6`).
- **Exact majority values:** `admCircuit 2 = 1`, `admCircuit 4 = 5`, `admCircuit 5 = 16`, `admCircuit 6 = 22` by direct `decide` — the level-6 value `22` (even) is the `3*2^1 = 6` instability witness, level 2 (`1`, odd) the `2^1` witness.
- **Three-way factorization:** `TierC33ThreeWay` (identification ∧ completeness citation ∧ FP non-membership) with the Mint56 chain discharged as written by the identity pair (`cnfChain_inhabited33`); the factorization is exact (`joint33_iff_threeWay`). Calibration retained: as written the chain asserts only an invertible embedding, so the witness establishes no Valiant content.

### 2. Necessary conditions — the polarity flip (discharged)

The identification forces the **positive** compatibility `G expEst` (`id33_imp_exp`, via `TierC13.bitProgClass_expEst`) — the opposite of TierC12 forcing — plus the sanity members (`id33_imp_zero`, `id33_imp_id_prog`, `id33_imp_square`). The poly-valuedness obstruction is dead (`not_polyValued_witness33`); the refutation comes from parity on the majority count instead. The TierC15 genuine-FP package already refutes the identification (`joint15_refutes_id33`, `id15_refutes_id33`) since it carries `G admCircuit`.

### 3. The `satCircuit`-outside leg (conditional residue, never discharged)

Under the identification `G satCircuit ↔ BitProgClass satCircuit` (`id33_sat_iff`); hence ID + sharp yields `¬ BitProgClass satCircuit` (`joint33_imp_not_bitProgClass_sat`). The sharp residue `TierC33Sharp G := ¬ G satCircuit` (proved iff to `TierC32Sharp G`, `sharp33_iff_sharp32`) is the separate genuine #P-hardness field, never inhabited here. The joint reduces to identification alone modulo it (`joint33_iff_id_of_sharp`). The identification shape is inhabited at the exhibited class itself (`id33_self`), so the refutation is not a shape vacuity.

### 4. Honesty / adequacy accounting (discharged)

`runtimeOfClass G` is honest for every `G` (`runtimeHonest33`); `admCircuit` and `satCircuit` both have poly bit-length (`admCircuit_bitLenPoly33`, `satCircuit_bitLenPoly33`), so any hardness can only come from non-computability — exactly the named sharp field. The hardness witness is discharged conditional on it: tied hardness (`sharp33_imp_tiedHardness_sat`), `CircuitCountTiedHardness` (`sharp33_imp_circuitCountTiedHardness_sat`), the restricted trichotomy (`trichotomy_of_joint33`; RAND/DET-ADD arms still named hypotheses), and the reflection index (`sharp33_iff_tiedHardness_sat`, `1 ≤ K`). Calibration: the sharp conjunct holds at the empty class (`sharp33_empty`) but the empty class fails the identification (`not_id33_empty`) and the joint (`not_joint33_empty`).

## Build receipt

`lake env lean -R . FrontierTierC33.lean` (after building the missing dependency olean `FrontierTierC32.olean` the same way, EXIT=0) — EXIT=0; all 54 `#print axioms` lines report trio axioms only (`propext`, `Classical.choice`, `Quot.sound`; `cnfChain_inhabited33` reports none); 0 `sorryAx`; no errors or warnings on the final build.

## Verdict

**REFUTED modulo one minimal named sub-field: `TierC33Adm G := G admCircuit`** (proved iff to `TierC32Adm G`, `adm33_iff_adm32`). The faithful-class identification over `BitProgClass` is impossible for any class containing the majority count — parity monodromy forces admiration, and admiration forces absence of the identification (`import_or_absence33`, `not_both_id_and_adm33`, `adm33_refutes_id`). The genuine poly-time class contains the majority count, so for genuine `G` the identification — and with it the joint `TierC33Joint G` — is false. The sharp residue `TierC33Sharp G := ¬ G satCircuit` remains OPEN as the separate genuine #P-hardness field, never inhabited here. No P=NP/P!=NP claim.

Updated Tier C open-field list: `TierC11ID G` REFUTED (tierc-12); `TierC13Sharp` DISCHARGED-as-expressiveness-gap (tierc-14); `TierC15Sharp G` / `TierC15Joint G` carried OPEN (genuine #P-hardness, external); TierC16–TierC31 relabels of the sharp field carried forward (sibling TierC31 draft not re-anchored here); `TierC32ID G` REFUTED modulo `TierC32Adm G` (tierc-32, SUPERSEDED) by `TierC33ID G` REFUTED modulo `TierC33Adm G` (this loop, proved iff). Tier C is exhausted on this route: no faithful exhibited class identified, no further relabel scheduled. P-vs-NP root remains visibly unsatisfied on this path: no node claims the genuine separation.

Pathmap addendum (this room): the TierC32 residue `TierC32Adm G := G admCircuit` is replayed as `TierC33Adm G` (proved iff, `adm33_iff_adm32`) with the identification `TierC33ID G := ∀ est, G est ↔ BitProgClass est` (proved iff to `TierC32ID G`) refuted modulo it. New at tierc-33: the import-or-absence decision as a theorem (`import_or_absence33`, `not_both_id_and_adm33`), parity monodromy stated as the forcing invariant (`parity_monodromy33` vs `adm_parity_instability33`), exact majority values at levels 2/4/5/6 (`admCircuit_two33`, `admCircuit_four33`, `admCircuit_five33`, `admCircuit_six33`) matching the first instability witnesses, and the three-way factorization with the chain discharged as written (`joint33_iff_threeWay`). Residue: `TierC33Sharp G` (named) + `TierC15Joint G` (carried); no faithful exhibited class identified. No P=NP/P!=NP claim.
