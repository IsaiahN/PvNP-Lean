# Loop frontier_tierc_32: SETTLEMENT / FRONTIER-LINK — attempt MH11ID G / MH12ID G: the faithful-class identification (Tier C last-new-residue)

DECIDES: whether there exists a class `G` containing the genuine poly-time class on `admCircuit` (`G admCircuit`) and excluding `satCircuit` (`¬ G satCircuit`) as the sharp statement — i.e. whether the exhibited value-faithful class `BitProgClass` *is* the genuine FP class as a class of functions (`∀ est, G est ↔ BitProgClass est`).
HOURS: one separate Lean file (`lean/FrontierTierC32.lean`, namespace `FrontierTierC.TierC32`, importing only `FrontierTierC15` — deliberately **not** the sibling TierC31 draft, whose exact-level-12 `decide` witnesses are kernel-infeasible as written). No existing FrontierB3bMint*.lean file edited; only `FrontierTierC32.lean` among TierC files.
PRIOR CASE: tierc-13 (value-faithful `BitProg`/`BitProgClass` with `pred`/`pow2`, `bitProgClass_expEst`), tierc-14 (`¬ BitProgClass admCircuit` by TierC14 parity invariant — an expressiveness gap, not #P-hardness), tierc-15 (`satCircuit` exhibit, `TierC15Sharp G := ¬ G satCircuit`).
ANALOGUE: tierc-12 refutation of `ProgClass`-identification modulo `TierC12Exp G` (poly-valuedness obstruction); tierc-13 escape of that obstruction by `BitProgClass` containing `expEst`.
LIMIT: no P=NP, no P!=NP claim. The external Turing-machine class `G`, the RAND/DET-ADD arms, and the named fields below are never inhabited here. No runtime class or tolerance was re-widened after the identification failed — the failure is recorded as a named refusal for the opposite direction.

## Result: REFUTED modulo one minimal named G-field `TierC32Adm G := G admCircuit`

### 0. The refusal (named, opposite direction)

`BitProgClass` escapes the TierC12 growth obstruction — it *contains* `2^(n-1)` by construction — but it provably *excludes* the majority count `admCircuit` by the TierC14 parity invariant: the `BitProg` language has eventually-constant parity at even inputs, while the majority count has unstable parity there (`TierC14.not_bitProgClass_admCircuit`). Genuine FP contains `admCircuit` (poly-time binomial DP). Hence no class satisfying genuine FP containment can equal `BitProgClass`: the identification `TierC32ID G` is **refuted** modulo `TierC32Adm G` (`adm32_refutes_id`, `joint32_refutes_adm`). This is the DM-class question answered negatively for the exhibited model: the faithful poly-time class must contain all genuinely poly-time functions including **both** `2^(n-1)` **and** `admCircuit` (majority); `BitProgClass` fails the second leg by parity, exactly as `ProgClass` failed the first leg by growth.

### 1. Three readings discharged

- (a) **Self-identification inhabited:** `id32_self : TierC32ID BitProgClass` — the identification *shape* is inhabited at the exhibited class itself, so the refutation is not a shape vacuity (unlike `ProgClass` under TierC12Exp, which was self-refuting).
- (b) **Absence proved modulo `TierC32Adm`:** `adm32_refutes_id` + `joint32_refutes_adm` + `joint15_refutes_id32` (the TierC15 joint already carries `G admCircuit`, so the genuine-FP package and the `BitProgClass` identification are incompatible).
- (c) **Reduction to identification alone proved:** `joint32_iff_id_of_sharp` — `TierC32Joint G ↔ TierC32ID G` modulo the named sharp conjunct `TierC32Sharp G := ¬ G satCircuit` (TierC11's `joint_iff_id` shape, TierC13's `joint_iff_id_of_sharp` shape).

### 2. Necessary conditions — the polarity flip (discharged)

TierC12's identification forced `¬ G expEst`; the faithful identification forces the **positive** compatibility `G expEst` (`id32_imp_exp`, via `TierC13.bitProgClass_expEst`) — the opposite polarity. The sanity members are likewise forced (`id32_imp_zero`, `id32_imp_id_prog`, `id32_imp_square`). The poly-valuedness obstruction is dead: `bitProgClass_exp_not_polyValued` — the class contains the exponential witness, so value-growth alone cannot refute the identification; the refutation comes from parity on the majority count instead (`id32_imp_not_adm`).

### 3. The `satCircuit`-outside leg (conditional residue, never discharged)

Under the identification, `G satCircuit ↔ BitProgClass satCircuit` (`id32_sat_iff`); hence ID + sharp yields `¬ BitProgClass satCircuit` (`joint32_imp_not_bitProgClass_sat`, `id32_sharp_imp_not_bitProgClass_sat`). This is exactly the sharp statement the DM-class question asked for — but it remains a **conditional residue**: it is left as the named `TierC32Sharp` conjunct, never inhabited, and the genuine #P-hardness content (Valiant #P-completeness of monotone-#3SAT counting + #P ∉ FP) is not claimed.

### 4. Honesty / adequacy accounting (replayed)

`BitProgClass` is binary-runtime adequate (`TierC13.bitProgClass_adequate`) and `runtimeOfClass BitProgClass` is honest (`TierC13.bitProgClass_honest`); `admCircuit` and `satCircuit` both have poly bit-length (TierC4 / TierC15), so any hardness can only come from non-computability, not output size. The Mint56 cited chain is consumed only alongside named hypotheses (`trichotomy_of_joint32` takes `RAND_ADD_COUNT` / `DET_ADD_COUNT` as named arms).

### 5. Calibration

The sharp conjunct alone is meaningless: it holds at the empty class (`sharp32_empty`) but the empty class fails the identification (`not_id32_empty` — it misses `expEst`) and the joint (`not_joint32_empty`). The `ProgClass` identification is likewise refuted modulo `TierC32Adm` (`adm32_refutes_progClass_id`) — the faithful-class failure is shared by both exhibited models.

## Build receipt

`lake env lean -R . -o FrontierTierC32.olean FrontierTierC32.lean` — EXIT=0; all 26 `#print axioms` lines report trio axioms only (`propext`, `Classical.choice`, `Quot.sound`); 0 `sorryAx`. (The sole defect in the pre-existing draft — `.mp` vs `.mpr` in `not_id32_empty` — was fixed to `(h TierC12.expEst).mpr TierC13.bitProgClass_expEst`; no other change.)

## Verdict

**REFUTED modulo one minimal named sub-field: `TierC32Adm G := G admCircuit`.** The faithful-class identification over `BitProgClass` is impossible for any class containing the majority count; the genuine poly-time class contains it, so for genuine `G` the identification — and with it the joint `TierC32Joint G` — is false. The sharp residue `TierC32Sharp G := ¬ G satCircuit` (iff to `TierC15Sharp G`) remains OPEN as the separate genuine #P-hardness field, never inhabited here. No P=NP/P!=NP claim.

Updated Tier C open-field list: `TierC11ID G` REFUTED (tierc-12); `TierC13Sharp` DISCHARGED-as-expressiveness-gap (tierc-14); `TierC15Sharp G` / `TierC15Joint G` carried OPEN (genuine #P-hardness, external); TierC16–TierC31 relabels of the sharp field — sibling TierC31 draft kernel-infeasible at exact level 12 as written (named refusal: do not re-anchor, do not re-widen); `TierC32ID G` REFUTED modulo `TierC32Adm G` (this loop). P-vs-NP root remains visibly unsatisfied on this path: no node claims the genuine separation.

Pathmap addendum (this room): the TierC15 genuine residue `TierC15Sharp G := ¬ G satCircuit` is replayed as `TierC32Sharp G` (proved iff, `sharp32_iff_sharp15`); the identification `TierC32ID G := ∀ est, G est ↔ BitProgClass est` is stated over the value-faithful class and refuted modulo `TierC32Adm G` (`adm32_refutes_id`), with reading (a) self-inhabitation (`id32_self`), reading (b) absence (`joint32_refutes_adm`, `joint15_refutes_id32`), reading (c) reduction (`joint32_iff_id_of_sharp`). New at tierc-32: polarity flip of the TierC12 necessary condition (`id32_imp_exp` forces `G expEst`), parity-based exclusion leg (`id32_imp_not_adm`), shared failure of `ProgClass` (`adm32_refutes_progClass_id`), and the conditional satCircuit-outside consequence (`joint32_imp_not_bitProgClass_sat`). Residue: `TierC32Sharp G` (named) + `TierC15Joint G` (carried); no faithful exhibited class identified. No P=NP/P!=NP claim.
