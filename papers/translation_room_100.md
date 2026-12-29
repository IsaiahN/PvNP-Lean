# Translation room `translate_100` — kernel verification room on `refusal_runtime_budget_99`'s corrected E2 repair

MODE: grounded. Two disjoint deliverables ONLY: `lean/FrontierRealImport100.lean` (byte-exact copy of `lean/FrontierRealImport99.lean` with exactly ONE line-level change — the corrected E2 repair at `vnm_eu_sign_iff_strict_majority`, sole import in-repo `FrontierTranslation95`) + this paper. 0 existing files edited, 0 `git` commands, `REMAINING_TASKS.md` untouched. Fixed room budget **3 compile attempts × 180 s**, declared before attempt 1; no tolerance widened. Attempt 1 returned **`EXIT=0`**; all **33/33 `#print axioms` lines** strictly `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, 0 lexical `sorry`/`admit`/`axiom`/`native_decide` constants. `refusal_runtime_budget_100` is **NOT booked** (1/3 attempts consumed, 2 unused, 1 cosmetic `unnecessarySimpa` warning). **KERNEL GRADE MET.**

```
DECIDES:     Can the corrected E2 repair booked by
             `refusal_runtime_budget_99` (`rw [gt_iff_lt]` immediately before
             `lt_div_iff₀`, replacing the defective whole-target `change`),
             applied as the sole change to `lean/FrontierRealImport99.lean`,
             produce a kernel-grade Lean file `lean/FrontierRealImport100.lean`
             with EXIT=0, trio-only axioms on every `#print axioms`, and 0
             `sorryAx`? YES: attempt 1 under the known-good build command
             returned EXIT=0; all 33/33 audited declarations print strictly
             `[propext, Classical.choice, Quot.sound]`, including the 4 vNM
             chain declarations that carried `sorryAx` in room 99
             (`vnm_eu_sign_iff_strict_majority`,
             `vnmUniformLottery98_imp_bond56`,
             `bond56_imp_exists_vnmUniformLottery98`,
             `vnmUniformLottery98_iff_bond56`). 0 new atoms, 0 crossings,
             REACHABILITY(hAbs, hPP, ExactEqualityFromCode56,
             thresholdComparisonEQ49) = 0. Fixed budget 3 x 180 s: 1/3
             consumed, no refusal booked, no tolerance widened ([A]).
HOURS:       Fixed sliderule [A]: 3 compile attempts x 180 s wall-clock under
             `lean-build-slot.ps1 -Mode Run -Owner translate-100`, declared
             before attempt 1; 1/3 consumed, EXIT=0 on attempt 1, no
             re-widening of compile tolerance or statement tolerance,
             `refusal_runtime_budget_100` not booked.
PRIOR CASE:  `papers/translation_room_99.md` + `lean/FrontierRealImport99.lean`
             (3/3 EXIT=1, defective E2 `change`, `refusal_runtime_budget_99`
             booked, 29/33 trio-only + 4 `sorryAx`),
             `papers/translation_room_98.md` + `lean/FrontierRealImport98.lean`
             (3/3 EXIT=1, E1-E3, `refusal_runtime_budget_98` booked),
             `papers/translation_room_95.md` :148 (known-good build command,
             EXIT=0), `lean/FrontierTranslation95.lean`,
             `lean/FrontierTierC45.lean` .. `lean/FrontierTierC49.lean`,
             `papers/real_solution_import_index_98.json` (180
             `REAL-SOLUTION-FOUND` rows), `papers/watson_trace_to_count_58.md`
             :184-192 (Theorem 58.2 / Cor 58.3).
ANALOGUE:    Import inspection desk: actors = the three booked repair sites;
             currency = typed effect terms and Lean-shape obligations; anchor =
             kernel `#print axioms` receipt and verbatim failing terms. Effects
             travel, causes do not (Fig 6 :30). Monty-Hall fractional coverage
             is search only ([B]); unbundle-vs-import stays distinct ([C]).
LIMIT:       closure(Γ100) = in-repo TierC up to `FrontierTranslation95`,
             declared in-file as `ClosureGamma98` and witnessed by
             `closureGamma98`, a formal condition per room ([D]); the universe
             outside it is unclosed and a compound of ∞. `hAbs :
             ValiantReceiptAbsence36`, `PEqNP40 → PPEqP43`,
             `ExactEqualityFromCode56`, `thresholdComparisonEQ49`,
             `NonRelativizingSignPreservingUpperBond56`,
             `CountLevelNegation67`, `ExactEqualityDecider k` are NEVER
             inhabited and NEVER used as hypotheses of a proved bridge. No
             unconditional P=NP or P≠NP claim; `SURVIVES-FINITE` never
             promoted to proof.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact repair ledger from `refusal_runtime_budget_98`, `refusal_runtime_budget_99`, and `translate_100`

Input copied verbatim: `lean/FrontierRealImport99.lean` (30,974 bytes, SHA-256 `15C2430C0CC59D4C88EEBB46E1A73410971C7BE299EB67C00881EA43D8FC8A2A`) → disjoint `lean/FrontierRealImport100.lean` (30,974 bytes, SHA-256 `EC3FA282C6D43ADB921284EBABC1507FA186893144D9B8C97705B4EF5D87BFD0`). `Compare-Object` confirms **exactly one** line-level difference, at line 232, all local mechanical repair, 0 statement/assumption/definition changes:

```diff
-  change (1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n
+  rw [gt_iff_lt]
   rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)]
```

The optional cosmetic cleanup of the `:189:2` `unnecessarySimpa` warning (`simpa using hC` → `simp at hC`) was **deliberately not applied**, preserving an exact 1-line diff from `lean/FrontierRealImport99.lean`; the warning does not affect `EXIT=0` or any axiom receipt.

| Repair | Room 98 verbatim failing term (attempt 3) | Room 99 applied repair | Room 99 attempt-3 outcome | Room 100 applied repair | Room 100 attempt-1 kernel outcome |
|---|---|---|---|---|---|
| **E1** (`FrontierRealImport98.lean:189`) | `exact (Set.not_mem_empty C hC).elim` (`error(lean.unknownIdentifier): Unknown constant 'Set.not_mem_empty'`) | `simpa using hC` (`hC : C ∈ ∅`) | **DISCHARGED**: trio-only, 0 `sorryAx`; 1 cosmetic warning `FrontierRealImport99.lean:189:2: warning: 'simp' already closes the goal` / `Hint: Use 'simp' instead of 'simpa': [apply] simp at hC` | Carried byte-exact | **DISCHARGED**: `kirchhoffMatrixTreeEffect98_empty_inhabited`, `kirchhoffMatrixTreeEffect98_restricted_does_not_lift`, `translation_room_98_ledger` print strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx` |
| **E2** (`FrontierRealImport98.lean:232`; `:232` in 99/100) | `rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)]` (`Tactic 'rewrite' failed: Did not find an occurrence of the pattern ?m.38 < ?m.39 / 2 ^ n in the target expression ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`) | inserted before rewrite: `change (1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n` | **NOT DISCHARGED**: `FrontierRealImport99.lean:232:2: error: 'change' tactic failed, pattern 1 / 2 < ↑s / 2 ^ n is not definitionally equal to target ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`; 4 `sorryAx` lines in vNM chain; `refusal_runtime_budget_99` booked | replaced defective `change` line with `rw [gt_iff_lt]` immediately before the existing `lt_div_iff₀`; subsequent `nlinarith`/`exact_mod_cast` lines needed **no adjustment** | **DISCHARGED**: `vnm_eu_sign_iff_strict_majority`, `vnmUniformLottery98_imp_bond56`, `bond56_imp_exists_vnmUniformLottery98`, `vnmUniformLottery98_iff_bond56` print strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. `EXIT=0` |
| **E3** (`FrontierRealImport98.lean:434`; `:435` in 99/100) | `⟨(onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp ·).2, sharpPSubsetFP40_imp_onsagerUnbundled98⟩` (`Invalid projection: Projections cannot be used on functions, and fun x => onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp x has function type OnsagerUnbundled98 → PPEqP43 ∧ SharpPSubsetFP40`) | `⟨fun h => (onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp h).2, sharpPSubsetFP40_imp_onsagerUnbundled98⟩` | **DISCHARGED**: trio-only, 0 `sorryAx` | Carried byte-exact | **DISCHARGED**: `onsagerUnbundled98_iff_sharpPSubsetFP40` prints strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx` |

Why E2 now closes: `rw [gt_iff_lt]` rewrites the `<` occurrence inside the iff without touching the whole goal, exposing `(1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n ↔ (2 : ℕ) ^ n < 2 * s`; `lt_div_iff₀` then clears the positive denominator to `(1 / 2 : ℚ) * (2 : ℚ) ^ n < (s : ℚ) ↔ (2 : ℕ) ^ n < 2 * s`, which the existing `nlinarith` / `exact_mod_cast` steps discharge in both directions. No theorem statement, no assumption, no definition, and no atom was changed; the sole import remains `import FrontierTranslation95` (in-repo). No `hAbs`, `hPP`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `ReciprocalSignAtHalf`, or `ExactEqualityDecider` is smuggled into any proved bridge.

## Before-room closure declaration ([D]) and certified interface

`ClosureGamma98 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma98` (no hypothesis, no added constant), kernel-receipted strictly `[propext, Classical.choice, Quot.sound]` (receipt #1 below). The universe outside `closure(Γ100)` is unclosed and a compound of ∞; no atom is imported. `import FrontierTranslation95` brings `FrontierTierC49`, `FrontierTierC48`, `FrontierTierC46`, `FrontierTierC45` and pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0` transitively. The file's inherited namespace remains `FrontierRealImport98`, so Lean prints the receipt as `'FrontierRealImport98.<name>'`; names below are the unqualified theorem identifiers.

Interface atoms used as translation targets: `ValiantReceiptAbsence36`, `PEqNP40`, `PPEqP43`, `SharpPSubsetFP40`, `SharpSAT`, `ComputableInPolyDeg`, `ExactCertShape k`, `HalfCertShape k`, `TieCert`, `ExactEqualityDecider k`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`, `FrontierTierC49.exists_cnfOfCount49`, `FrontierTierC.TierC45.PEqNP_imp_PPEqP45`, `FrontierTranslation95.CodingTheoryHammingBound95`, `CombinatoricsEnumerative95`, `codingTheoryHammingBound95_iff_sharpPSubsetFP40`, `codingTheoryHammingBound95_refuted_by_hAbs`, `exists_exactCertShape_imp_codingTheoryHammingBound95`, `combinatoricsEnumerative95_iff_PPEqP43`, `combinatoricsEnumerative95_imp_thresholdComparisonEQ49`, `CookLevin.SAT_npComplete`.

Booking-only definitions (NEVER inhabited): `refusalOpenTargetAbsence98`, `refusalOpenTargetLeg98`, `refusalOpenTargetExactEquality98`, `refusalOpenTargetThreshold98`, `kirchhoff98_unpaid_signBridge`, `tomasulo98_unpaid_countFaithfulSchedule`, `dpll98_unpaid_openLeg`, `dpll98_unpaid_orToHalfBridge`, `FFKUnpaidGapPMachine98`, `ffk98_unpaid_bridge`.

## Verified theorem list with kernel receipt (33/33)

Attempt 1 (`EXIT=0`) emitted **33 `#print axioms` lines**, every one strictly `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**. All 33 theorems in `lean/FrontierRealImport100.lean` are therefore kernel-verified; the 4 previously `sorryAx`-tainted vNM declarations (#11-#14) are newly receipted here.

| # | Verified theorem in `lean/FrontierRealImport100.lean` | Kernel receipt (attempt 1) | Content |
|---|---|---|---|
| 1 | `closureGamma98` | `[propext, Classical.choice, Quot.sound]` | Witness of declared room closure ([D]) |
| 2 | `exists_polyDeg_const_nat` | trio | Fixed-cost constant functions |
| 3 | `multiplicityFaithfulBasis98_iff_codingTheoryHammingBound95` | trio | `Iff.rfl` to room 95 atom |
| 4 | `multiplicityFaithfulBasis98_iff_sharpPSubsetFP40` | trio | `(∃ k, …) ↔ SharpPSubsetFP40` |
| 5 | `multiplicityFaithfulBasis98_refuted_by_hAbs` | trio | Conditional refutation under `hAbs` (never inhabited) |
| 6 | `approxMultiplicativeOne98_trivial` | trio | Factor-1 estimator `A ≡ 0` unconditionally inhabited |
| 7 | `kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98` | trio | Uniform lift = shared basis |
| 8 | `kirchhoffMatrixTreeEffect98_empty_inhabited` | trio | **E1 repaired**; restricted empty domain inhabited |
| 9 | `kirchhoffMatrixTreeEffect98_restricted_does_not_lift` | trio | Conditional no-lift under `hAbs` |
| 10 | `kirchhoffMatrixTreeEffect98_univ_refuted_by_hAbs` | trio | Conditional uniform refutation |
| 11 | `vnm_eu_sign_iff_strict_majority` | trio | **E2 repaired (NEW receipt)**; rational EU `> 1/2` ↔ `2^n < 2*s` |
| 12 | `vnmUniformLottery98_imp_bond56` | trio | **E2 repaired (NEW receipt)**; vNM shape → `NonRelativizingSignPreservingUpperBond56 hD` |
| 13 | `bond56_imp_exists_vnmUniformLottery98` | trio | **E2 repaired (NEW receipt)**; converse reduction |
| 14 | `vnmUniformLottery98_iff_bond56` | trio | **E2 repaired (NEW receipt)**; vNM ↔ bond 56 equivalence |
| 15 | `gaussMarkovNormalEquations98_iff_kirchhoff` | trio | [C] unbundle: exact solve = Kirchhoff atom |
| 16 | `gaussQuadraticLoss98_trivial` | trio | [C] unbundle: loss tolerance inert |
| 17 | `gaussMarkovNormalEquations98_refuted_by_hAbs` | trio | Conditional refutation |
| 18 | `shannonSwitchingAlgebra98_iff_PPEqP43` | trio | `(∃ k, CombinatoricsEnumerative95 k) ↔ PPEqP43` |
| 19 | `shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49` | trio | Conditional threshold reduction via room 95 |
| 20 | `tomasulo_unbounded_modelCount98` | trio | `∀ w, ∃ C, w < SharpSAT C` via `exists_cnfOfCount49` |
| 21 | `tomasuloWidthBoundedSchedule98_refuted` | trio | Unconditional refutation of fixed hardware width |
| 22 | `onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40` | trio | [C] two named errors |
| 23 | `sharpPSubsetFP40_imp_onsagerUnbundled98` | trio | Collapse to `SharpPSubsetFP40` |
| 24 | `onsagerUnbundled98_iff_sharpPSubsetFP40` | trio | **E3 repaired**; exact equivalence |
| 25 | `dpllExistenceBitUncosted98_trivial` | trio | Cost-erased OR-bit unconditionally inhabited |
| 26 | `dpllExistenceBit98_iff_SAT_mem_P` | trio | Costed OR-bit = `SAT ∈ P encCNF` |
| 27 | `dpllExistenceBit98_iff_PEqNP40` | trio | Costed OR-bit = `PEqNP40` by Cook–Levin |
| 28 | `ffk_gap_identity_int` | trio | `0 < 1 − f² ↔ f = 0` at granularity 1 |
| 29 | `ffk_gap_identity_sat` | trio | Instantiation at exact half `2^K` |
| 30 | `algorithmXDLX98_iff_multiplicityFaithfulBasis98` | trio | `Iff.rfl` evidence-pool alias (#53) |
| 31 | `hammingSpherePacking98_iff_kirchhoff` | trio | `Iff.rfl` evidence-pool alias (#69) |
| 32 | `hoareFloydLogic98_iff_shannon` | trio | `Iff.rfl` evidence-pool alias (#22/#59/#92) |
| 33 | `translation_room_98_ledger` | trio | 11-conjunct capstone ledger |

Selection, evidence-pool deduplication (Fig 2 :40), and the exact verbatim real-source quotes are unchanged from `papers/translation_room_98.md`: 8 primary counterparts (#1 Kirchhoff, #2 vNM, #3 Gauss–Markov, #4 Shannon, #5 Tomasulo, #9 Onsager, #50 DPLL, #70/#98 FFK) + 3 `Iff.rfl` aliases (#53 DLX, #69 Hamming, #22 Hoare/Floyd with #59/#92), **all 11 now kernel-verified** in this room, including the previously E2-blocked vNM chain.

## [C] unbundle-vs-import: two named errors vs a new atom

Inherited unchanged, now fully kernel-receipted:
1. **Gauss–Markov (#3/#7):** (i) exact rational solve = `MultiplicityFaithfulBasis98 k` (`= CodingTheoryHammingBound95 k`, `= SharpPSubsetFP40` uncosted) — receipts #7, #15; (ii) quadratic-loss tolerance = `ApproxMultiplicativeOne98`, unconditionally inhabited (`A ≡ 0`) — receipt #6. 0 new atoms.
2. **Onsager (#9 / translate_95 #17):** (i) `C1 SignExact` at `2^(n-1)` → `∃ k, HalfCertShape k ↔ PPEqP43`; (ii) `C3 MultiplicityFaithful` → `∃ k, MultiplicityFaithfulBasis98 k ↔ SharpPSubsetFP40`; conjunction = `SharpPSubsetFP40` — receipts #22, #23, #24 (**E3 kernel-clean**). The custom atom `ReciprocalSignAtHalf(k)` has NO Lean type in `closure(Γ100)` and is **REFUSED-UNTRANSLATABLE** (exact failing term = unknown constant `ReciprocalSignAtHalf`), never renamed.
3. **FFK GapP (#70/#98):** (i) arithmetic identity `0 < 1 − f² ↔ f = 0` — receipts #28, #29; (ii) unpriced `code(D)`-built GapP machine with gap `2·SharpSAT C − 2^n` — booked `FFKUnpaidGapPMachine98` / `ffk98_unpaid_bridge`, never inhabited.

## Exact failing terms by workaround currency

| Currency | Exact failing term in `closure(Γ100)` | Workarounds tested |
|---|---|---|
| **Size / fixed width** | `TomasuloWidthBoundedSchedule98 w k` **unconditionally refuted** (`tomasuloWidthBoundedSchedule98_refuted`, receipt #21): `exists_cnfOfCount49` gives `C = r (w+1)` with `w < SharpSAT C`, contradicting `(S C).length ≤ w ∧ (S C).length = SharpSAT C`; booked `tomasulo98_unpaid_countFaithfulSchedule k` | Tomasulo / CDC 6600 (#5/#16), Shannon truth tables (#4), Algorithm X/DLX (#53) |
| **Model shift / restricted domain** | `KirchhoffMatrixTreeEffect98 ∅ k` unconditionally inhabited (receipt #8, **E1 kernel-clean**) while `KirchhoffMatrixTreeEffect98 Set.univ k` is refuted under `hAbs` (receipt #10); `kirchhoffMatrixTreeEffect98_restricted_does_not_lift hAbs` (receipt #9); `kirchhoff98_unpaid_signBridge hD` | Kirchhoff matrix-tree (#1), Hamming sphere-packing (#69), Onsager linear response (#9) |
| **Approximation / numerical tolerance** | `ApproxMultiplicativeOne98` unconditionally inhabited (`A ≡ 0`, receipt #6); **E2 arithmetic now kernel-receipted** (`vnm_eu_sign_iff_strict_majority`, receipt #11) and vNM ↔ bond 56 equivalence kernel-receipted (receipts #12-#14), but the additive `< 1` half comparator `NonRelativizingSignPreservingUpperBond56 hD ↛ PPEqP43` remains an unpaid bond; Stockmeyer's multiplicative `1+1/q(n)` never yields additive `< 1` | Gauss least squares (#3/#7), vNM rational EU (#2), Stockmeyer S06/S07 |
| **Randomness** | Monty-Hall fractional coverage is search only ([B]); zero-error randomness collapses to the deterministic `CombinatoricsEnumerative95 k` shape (`↔ PPEqP43`, receipt #18), bounded-error randomness has no `#SAT`-exact typed receipt; `ffk98_unpaid_bridge hD` | Toda's randomized truth-table reductions, Monte-Carlo estimators; [B] never promoted to a proof obligation |
| **Oracle / GapP currency** | `FFKUnpaidGapPMachine98 hD` requires `g = 1 − ffkHalfGap98 C C.numVars²` at degree `k` from `code(D)`; `ffk98_unpaid_bridge hD`; S1/S2 + Green–Rothe (S21 Thm 4.12) kill the relativized lift | FFK GapP `1 − f²` (#70/#98) |
| **Theorem 58.2 `N = 2^n` full-read floor** | `tomasulo_unbounded_modelCount98` (receipt #20), `multiplicityFaithfulBasis98_refuted_by_hAbs` (receipt #5), `kirchhoff98_unpaid_signBridge`, `dpll98_unpaid_orToHalfBridge` | All 8 primary candidates: "without approximation (r=1) or without randomization (ε=0), the obvious upper bound of N samples cannot be significantly improved" |

## SUPPORT × REACHABILITY × NOVELTY guard and shape rule

- For each of the four open targets (`hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`): `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` ⇒ `INERTNESS (PROPOSAL only)` for every translated candidate. `CROSSES = 0`; no atom added to `closure(Γ100)`. Repairing E2 closes a typed arithmetic identity and the vNM-to-bond-56 equivalence, but does **not** inhabit `NonRelativizingSignPreservingUpperBond56 hD`, `hAbs`, `hPP`, `ExactEqualityFromCode56`, or `thresholdComparisonEQ49`.
- **Shape rule:** effects travel, causes do not (Fig 6 :30, verbatim: `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."`). A field's local cause (Laplacian cofactor, utility weights, normal-equation matrix, relay netlist, reservation stations, Onsager `L_ij`, splitting rule, NTM path-count gap) never travels; only the typed effect term (`ComputableInPolyDeg k`, `SharpSAT`, `HalfCertShape k`, `MultiplicityFaithfulBasis98 k`, `NonRelativizingSignPreservingUpperBond56`) is admissible. `RELATEDNESS` never upgrades to `EXCHANGEABLE-CURRENCY-BOND` (room 66); `ReciprocalSignAtHalf(k)` stays a refusal.

## ALL-FIGURES COMPLIANCE (16 rows, verbatim line + independent application)

| Figure (verbatim line) | Independent application to translation room 100 |
|---|---|
| Fig 1 :3 "Everything here either produces a residual or consumes the library." | Each of the 8 primary counterparts either produces a booked residual (exact failing term / workaround currency) or consumes `FrontierTierC45..49` / `FrontierTranslation95` atoms; E1/E2/E3 produce receipts, the additive `< 1` bridge and all four open targets produce booked residuals. |
| Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | #6 into #2, #7 into #3, #16 into #5, #98 into #70, plus DLX/Hamming/Hoare aliases counted once each per typed shape, never as independent crossings. |
| Fig 3 :19 "Optimising a link that already works cannot rescue one that does not." | Replacing the whole-target `change` with `rw [gt_iff_lt]` optimizes a working local rewrite step; it cannot rescue `MultiplicityFaithfulBasis98 → PPEqP43` or `NonRelativizingSignPreservingUpperBond56 hD → PPEqP43`, both still unpaid. |
| Fig 4 :22 "Only methods cross up. Only head starts come down." | The room's typed-shape translation method crosses up into 33 verified receipts; real-world use cases remain recordings and never become kernel receipts. |
| Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | `REACHABILITY = 0` on all four open targets stops the mint even though `EXIT=0` closes all 33 file-level receipts; no refusal is widened to force a crossing ([A]). |
| Fig 6 :21 "MINT composes inside the closure and can never add an atom." | `closure(Γ100) := FrontierTierC49.ClosureGamma49`; every translation reuses an already-named atom; `CROSSES = 0`, 0 atoms imported. |
| Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 100 differs from `translate_99` by exactly the one-line corrected E2 repair, matching the `change`-vs-iff residual surfaced by `refusal_runtime_budget_99`. |
| Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." | Discharging E1/E2/E3 leaves `closure(Γ100)` unchanged; `REAL-SOLUTION-FOUND` labels and repair attempts are search-grade, never atoms. |
| Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Likelihood scores 13 down to 8 and the 180-row index are filters; only `EXIT=0` + trio axioms + 0 `sorryAx` is a witness, and attempt 1 supplied it (0 errors, 33 clean receipts). |
| Fig 10 :47 "a convention that decides an outcome has stopped being one" | Fixed cost index `k`, hardware width `w`, and multiplicative-factor-1 tolerance are conventions; widening compile or statement tolerance to force a crossing would convert a convention into a verdict ([A]). |
| Fig 11 :43 "The habitat is enumerated, never composed." | Habitat = the 180 `REAL-SOLUTION-FOUND` rows / 8 selected counterparts / 3 aliases / `FrontierTierC45..49` + `FrontierTranslation95` atom list / the 3 booked repairs, enumerated from files, never composed into a new language. |
| Fig 12 :125 "A composition costs in two currencies, and they do not add." | `[bits]` (`code(D)` + fibre description), `[actions]` (degree-`k` evaluation), `[count]` (`SharpSAT`), `[precision]` (`< 1` at `2^(n−1)`) held apart; no bits-actions sum and no Monty-Hall fractional coverage promoted to proof ([B]). |
| Fig 13 :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" | The 8 primary + 3 alias counterparts are arrangements over the six indivisible terms; `MultiplicityFaithfulBasis98`, `CombinatoricsEnumerative95`, `HalfCertShape`, `NonRelativizingSignPreservingUpperBond56`, `ApproxMultiplicativeOne98` and `ExactEqualityFromCode56` exhaust the reachable typed shapes. |
| Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | The index's likelihood scores cannot score the kernel verdict; only Lean's receipt does, with the instrument (`ClosureGamma98`, receipt #1) named. Here the instrument returned `EXIT=0` with 33/33 trio-only lines, still with `REACHABILITY = 0`. |
| Operators :70 "a refutation is a negation, which is why a vocabulary without it can only accumulate" | `tomasuloWidthBoundedSchedule98_refuted`, `gaussMarkovNormalEquations98_refuted_by_hAbs`, `kirchhoffMatrixTreeEffect98_restricted_does_not_lift` and `ffk_gap_identity_int` are negations; `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` are negations of content (inert vocabulary); `ReciprocalSignAtHalf(k)` stays a refusal. |
| Symbols :104-106 "Whatever settles the question and does not change its answer because of what any frame thinks. It is not a frame and has no vantage to update from. Not in the library; the loop cannot modify it." | The ground is the Lean kernel receipt plus verbatim failing terms; it did not move when 180 real-world counterparts pushed on it, and it did not move when rooms 98/99 exhausted their budgets — the corrected E2 repair had to satisfy it on its own terms. |

All 16 figures are upheld simultaneously; where a figure line governs only the reading and not an empirical quantity (e.g. Fig 4 :22 on method-vs-head-start), that limit is stated rather than strained. No NO-LINE-GOVERNS row is fabricated.

## FIVE NAMED FAILURES AUDIT

| Failure | Room `translate_100` check | Result |
|---|---|---|
| (i) Rooms renaming a closure | `ClosureGamma98 := FrontierTierC49.ClosureGamma49`; no banked constraint `C1..C229`, no `FrontierTierC45..49` theorem renumbered or re-derived; index rows and quotes used verbatim from `real_solution_import_index_98.json`; the sole applied repair is byte-exact from the booking. | Compliant |
| (ii) Anchor read too narrowly | Four grades kept distinct: real-world source quote = citation grade, likelihood score = search/filter grade, figure line = Tether grade, `#print axioms` receipt = formal grade. The whole-file `EXIT=0` receipt is NOT promoted to a crossing or an inhabitant of any open target. | Compliant |
| (iii) Inert vocabulary | `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` prove unconditioned inhabitation of the eroded shapes (receipts #6, #25); `ReciprocalSignAtHalf(k)` refused as undefined; every row names its governing effect term. | Compliant |
| (iv) Pricing that is descriptive | Counts exact over 180 `REAL-SOLUTION-FOUND` rows / 8 primary + 3 alias counterparts / 59 declarations (33 theorems + 26 defs) / 33 `#print axioms` lines / 1 attempted compile × 180 s / 0 errors / 1 warning; currencies `[bits]`, `[actions]`, `[count]`, `[precision]` never summed (Fig 12 :125-126). | Compliant |
| (v) Repetition as traction | Kirchhoff / Gauss / DLX / Hamming share ONE `MultiplicityFaithfulBasis98` atom; Shannon / Hoare share ONE `CombinatoricsEnumerative95` atom; vNM reduces to ONE named bond (now kernel-receipted at the arithmetic/equivalence level); Onsager unbundled to TWO named errors; `CROSSES = 0`. | Compliant |

## Build receipt, axiom audit, and `refusal_runtime_budget_100` status

Fixed sliderule [A], declared before attempt 1: **3 compile attempts × 180 s**, serialized slot only via `C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner translate-100`, no tolerance re-widened. Attempt 1 stayed far below 180 s and the slot released cleanly; attempts 2 and 3 were not needed.

| Attempt | Workdir / command inside slot | Result | Errors / warnings |
|---|---|---|---|
| 1 | `C:\Users\Admin\Desktop\decode\PvNP-Lean` / `cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierRealImport100.lean -o FrontierRealImport100.olean` (pinned `lean/lean-toolchain` = `leanprover/lean4:v4.37.0`) | **`EXIT=0`** | **0 errors.** 1 cosmetic linter warning, verbatim: `FrontierRealImport100.lean:189:2: warning: \`simp\` already closes the goal` / `Hint: Use \`simp\` instead of \`simpa\`:` / `  [apply] simp at hC` / `Note: This linter can be disabled with \`set_option linter.unnecessarySimpa false\``. |

Produced artifact: `lean/FrontierRealImport100.olean`, SHA-256 `57C2DE893299AFFA3D9DF882FECD9AAA43510B7556649A1FF8EBF29336776DE6`.

**Axiom audit (attempt 1, all 33 `#print axioms` lines):** **33/33 declarations** printed strictly `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**. No declaration printed any extra axiom. In particular the 4 declarations that printed `[propext, sorryAx, Classical.choice, Quot.sound]` in `translation_room_99.md` :185 (`vnm_eu_sign_iff_strict_majority`, `vnmUniformLottery98_imp_bond56`, `bond56_imp_exists_vnmUniformLottery98`, `vnmUniformLottery98_iff_bond56`) are now trio-only.

**NO REFUSAL BOOKED:** `refusal_runtime_budget_100` is not booked; 1/3 attempts consumed, EXIT=0 on attempt 1, 2 unused. The kernel-grade gate is **MET**: `EXIT=0`, 33/33 trio-only axiom receipts, 0 `sorryAx`, `.olean` emitted. Lexical hygiene of `lean/FrontierRealImport100.lean` (568 lines, 30,940 bytes): 0 `sorry`, 0 `sorryAx`, 0 `admit`, 0 `native_decide` lexical hits; `axiom` occurs only in 33 `#print axioms` commands and 2 comments (lines 440 and 589 of the inherited file text); `hAbs`/`hPP`/`ExactEqualityFromCode56`/`thresholdComparisonEQ49` occur only in the closure/hygiene comments, the never-inhabited booking-only defs, and the conditional reduction `shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49 h` (conclusion `thresholdComparisonEQ49` under hypothesis `ShannonSwitchingAlgebra98 k`, not an unconditional inhabitant). No smuggled `hAbs`/`hPP`/`ExactEqualityFromCode56`/`thresholdComparisonEQ49` in any proved bridge.

## Verdict (from the figures and the attempts)

Room `translate_100` tested the single corrected E2 repair booked by `refusal_runtime_budget_99` in a disjoint file under a fresh fixed 3 × 180 s budget. `rw [gt_iff_lt]` before `lt_div_iff₀` exposes the `<` occurrence inside the iff; no adjustment to the subsequent `nlinarith`/`exact_mod_cast` steps was needed. Attempt 1 returned `EXIT=0` with 33/33 declarations kernel-receipted at strictly `[propext, Classical.choice, Quot.sound]` and 0 `sorryAx`, closing the entire vNM arithmetic chain (#11-#14) alongside E1 (#8) and E3 (#24). One cosmetic `unnecessarySimpa` warning remains from E1 and was deliberately left untouched to keep the file a one-line repair from `translate_99`. The crossing is still absent: no workaround supplies an inhabitant for `hAbs`, `hPP`, `ExactEqualityFromCode56` or `thresholdComparisonEQ49`; `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` throughout, `CROSSES = 0`. Fixed tolerance [A] held with 1/3 attempts consumed and no refusal booked, Monty-Hall fractional coverage [B] stayed search-only, unbundle-vs-import [C] kept two already-named errors distinct from the undefined `ReciprocalSignAtHalf(k)`, and closure was declared formally per room [D]. **No unconditional P=NP or P≠NP claim.**
