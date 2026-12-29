# Translation room `translate_99` — kernel verification room on `refusal_runtime_budget_98`'s three local repairs

MODE: grounded. Two disjoint deliverables ONLY: `lean/FrontierRealImport99.lean` (byte-exact copy of `lean/FrontierRealImport98.lean` with exactly the three local mechanical repairs E1/E2/E3 from `refusal_runtime_budget_98`, sole import in-repo `FrontierTranslation95`) + this paper. 0 existing files edited, 0 `git` commands, `REMAINING_TASKS.md` untouched. Fixed room budget **3 compile attempts × 180 s**, declared before attempt 1; no tolerance widened; **`refusal_runtime_budget_99` booked**, no fourth compile ([A]).

```
DECIDES:     Can the three local mechanical repairs booked by
             `refusal_runtime_budget_98` (E1 `Set.not_mem_empty`, E2 missing
             `< a / b` rewrite occurrence, E3 invalid projection on a
             function) produce a kernel-grade Lean file `lean/FrontierRealImport99.lean`
             with EXIT=0, trio-only axioms on every `#print axioms`, and 0 `sorryAx`?
             NO: E1 and E3 are discharged cleanly (E1 with one `unnecessarySimpa`
             linter warning), but the verbatim E2 repair is itself defective —
             `change` replaces the WHOLE target (an iff), not the `<` subterm —
             so attempt 3 returned EXIT=1 with one error and 4 `sorryAx`-tainted
             declarations. 29/33 audited declarations are strictly
             `[propext, Classical.choice, Quot.sound]`; 0 new atoms,
             0 crossings, REACHABILITY(hAbs, hPP, ExactEqualityFromCode56,
             thresholdComparisonEQ49) = 0. Fixed budget 3 x 180 s exhausted
             with EXIT=1 on attempt 3; `refusal_runtime_budget_99` is booked
             and no fourth compile is run ([A]). KERNEL GRADE NOT MET.
HOURS:       Fixed sliderule [A]: 3 compile attempts x 180 s wall-clock under
             `lean-build-slot.ps1 -Mode Run -Owner translate-99`, declared
             before attempt 1; 3/3 consumed, EXIT=1 on attempt 3, no
             re-widening of compile tolerance or statement tolerance,
             `refusal_runtime_budget_99` booked with exact errors.
PRIOR CASE:  `papers/translation_room_98.md` and `lean/FrontierRealImport98.lean`
             (3/3 EXIT=1, E1-E3, `refusal_runtime_budget_98` booked, no
             tolerance widened), `papers/translation_room_95.md`,
             `lean/FrontierTranslation95.lean`, `lean/FrontierTierC45.lean` ..
             `lean/FrontierTierC49.lean`, `papers/real_solution_import_index_98.json`
             (180 `REAL-SOLUTION-FOUND` rows), `papers/watson_trace_to_count_58.md`
             :184-192 (Theorem 58.2 / Cor 58.3).
ANALOGUE:    Import inspection desk: actors = the three booked repair sites;
             currency = typed effect terms and Lean-shape obligations; anchor =
             kernel `#print axioms` receipt and verbatim failing terms. Effects
             travel, causes do not (Fig 6 :30). Monty-Hall fractional coverage
             is search only ([B]); unbundle-vs-import stays distinct ([C]).
LIMIT:       closure(Γ99) = in-repo TierC up to `FrontierTranslation95`,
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

## Exact repair ledger from `refusal_runtime_budget_98` (3 repairs, no theorem statement or assumption changed, no new atom)

Input copied verbatim: `lean/FrontierRealImport98.lean` → disjoint `lean/FrontierRealImport99.lean` (30,936 → 30,974 bytes, SHA-256 `15C2430C0CC59D4C88EEBB46E1A73410971C7BE299EB67C00881EA43D8FC8A2A`); `Compare-Object` confirms **exactly three** line-level differences, all local mechanical repairs:

| Repair | Room 98 verbatim failing term (attempt 3) | Room 99 verbatim applied replacement | Attempt-3 kernel outcome |
|---|---|---|---|
| **E1** (`FrontierRealImport98.lean:189`) | `exact (Set.not_mem_empty C hC).elim` (error(lean.unknownIdentifier): Unknown constant `'Set.not_mem_empty'`) | `simpa using hC` (`hC : C ∈ ∅`) | **DISCHARGED**: `kirchhoffMatrixTreeEffect98_empty_inhabited` and its dependents `kirchhoffMatrixTreeEffect98_restricted_does_not_lift`, `translation_room_98_ledger` print strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. One linter warning at `:189:2`: `` `simp` already closes the goal `` (`Hint: Use simp instead of simpa: [apply] simp at hC`). |
| **E2** (`:232`, room 98 line numbering; `:232` in room 99) | `rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)]` (Tactic `'rewrite' failed: Did not find an occurrence of the pattern ?m.38 < ?m.39 / 2 ^ n in the target expression ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`) | inserted immediately before the rewrite: `change (1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n` | **NOT DISCHARGED — exact error**: `FrontierRealImport99.lean:232:2: error: 'change' tactic failed, pattern 1 / 2 < ↑s / 2 ^ n is not definitionally equal to target ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`. `change` replaces the WHOLE target (an iff), not a `<` subterm; the verbatim repair does not reach the `> 1/2` occurrence. Room 98's recorded alternative (`rw [gt_iff_lt]` before `lt_div_iff₀`, or `change ((1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n) ↔ (2 : ℕ) ^ n < 2 * s`) remains **uncompiled** per [A]. |
| **E3** (`:434`, room 98 line numbering; `:435` in room 99 after E2's inserted line) | `⟨(onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp ·).2, sharpPSubsetFP40_imp_onsagerUnbundled98⟩` (error: `Invalid projection: Projections cannot be used on functions, and fun x => onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp x has function type OnsagerUnbundled98 → PPEqP43 ∧ SharpPSubsetFP40`) | `⟨fun h => (onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp h).2, sharpPSubsetFP40_imp_onsagerUnbundled98⟩` | **DISCHARGED**: `onsagerUnbundled98_iff_sharpPSubsetFP40` prints strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. |

No theorem statement, no assumption, and no definition was changed; no new atom added to `closure(Γ99)`. The sole import remains `import FrontierTranslation95` (in-repo). No `hAbs`, `hPP`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `ReciprocalSignAtHalf`, or `ExactEqualityDecider` is smuggled into any proved bridge.

## Before-room closure declaration ([D]) and certified interface

`ClosureGamma98 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma98` (no hypothesis, no added constant), kernel-receipted strictly `[propext, Classical.choice, Quot.sound]`. The universe outside `closure(Γ99)` is unclosed and a compound of ∞; no atom is imported. `import FrontierTranslation95` brings `FrontierTierC49`, `FrontierTierC48`, `FrontierTierC46`, `FrontierTierC45` and pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0` transitively.

Interface atoms used as translation targets: `ValiantReceiptAbsence36`, `PEqNP40`, `PPEqP43`, `SharpPSubsetFP40`, `SharpSAT`, `ComputableInPolyDeg`, `ExactCertShape k`, `HalfCertShape k`, `TieCert`, `ExactEqualityDecider k`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`, `FrontierTierC49.exists_cnfOfCount49`, `FrontierTierC.TierC45.PEqNP_imp_PPEqP45`, `FrontierTranslation95.CodingTheoryHammingBound95`, `CombinatoricsEnumerative95`, `codingTheoryHammingBound95_iff_sharpPSubsetFP40`, `codingTheoryHammingBound95_refuted_by_hAbs`, `exists_exactCertShape_imp_codingTheoryHammingBound95`, `combinatoricsEnumerative95_iff_PPEqP43`, `combinatoricsEnumerative95_imp_thresholdComparisonEQ49`, `CookLevin.SAT_npComplete`.

Booking-only definitions (NEVER inhabited): `refusalOpenTargetAbsence98`, `refusalOpenTargetLeg98`, `refusalOpenTargetExactEquality98`, `refusalOpenTargetThreshold98`, `kirchhoff98_unpaid_signBridge`, `tomasulo98_unpaid_countFaithfulSchedule`, `dpll98_unpaid_openLeg`, `dpll98_unpaid_orToHalfBridge`, `FFKUnpaidGapPMachine98`, `ffk98_unpaid_bridge`.

## Verified reductions from `translation_room_98` with kernel receipts

From attempt 3 (the only attempt reaching elaboration of the file), **29 of 33 `#print axioms` lines** printed strictly `[propext, Classical.choice, Quot.sound]` with **0 `sorryAx`**. Every one of the 29 is a carried-over reduction, refutation, triviality or arithmetic identity from `translation_room_98`, now with a room-99 kernel receipt:

| # | Verified theorem in `lean/FrontierRealImport99.lean` | Kernel receipt (attempt 3) | Content |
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
| 11 | `gaussMarkovNormalEquations98_iff_kirchhoff` | trio | [C] unbundle: exact solve = Kirchhoff atom |
| 12 | `gaussQuadraticLoss98_trivial` | trio | [C] unbundle: loss tolerance inert |
| 13 | `gaussMarkovNormalEquations98_refuted_by_hAbs` | trio | Conditional refutation |
| 14 | `shannonSwitchingAlgebra98_iff_PPEqP43` | trio | `(∃ k, CombinatoricsEnumerative95 k) ↔ PPEqP43` |
| 15 | `shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49` | trio | Threshold discharge via room 95 |
| 16 | `tomasulo_unbounded_modelCount98` | trio | `∀ w, ∃ C, w < SharpSAT C` via `exists_cnfOfCount49` |
| 17 | `tomasuloWidthBoundedSchedule98_refuted` | trio | Unconditional refutation of fixed hardware width |
| 18 | `onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40` | trio | [C] two named errors |
| 19 | `sharpPSubsetFP40_imp_onsagerUnbundled98` | trio | Collapse to `SharpPSubsetFP40` |
| 20 | `onsagerUnbundled98_iff_sharpPSubsetFP40` | trio | **E3 repaired**; exact equivalence |
| 21 | `dpllExistenceBitUncosted98_trivial` | trio | Cost-erased OR-bit unconditionally inhabited |
| 22 | `dpllExistenceBit98_iff_SAT_mem_P` | trio | Costed OR-bit = `SAT ∈ P encCNF` |
| 23 | `dpllExistenceBit98_iff_PEqNP40` | trio | Costed OR-bit = `PEqNP40` by Cook–Levin |
| 24 | `ffk_gap_identity_int` | trio | `0 < 1 − f² ↔ f = 0` at granularity 1 |
| 25 | `ffk_gap_identity_sat` | trio | Instantiation at exact half `2^K` |
| 26 | `algorithmXDLX98_iff_multiplicityFaithfulBasis98` | trio | `Iff.rfl` evidence-pool alias (#53) |
| 27 | `hammingSpherePacking98_iff_kirchhoff` | trio | `Iff.rfl` evidence-pool alias (#69) |
| 28 | `hoareFloydLogic98_iff_shannon` | trio | `Iff.rfl` evidence-pool alias (#22/#59/#92) |
| 29 | `translation_room_98_ledger` | trio | 11-conjunct capstone ledger |

**UNRECEIPTED (4 declarations, `sorryAx` error-recovery artifacts of E2, NOT kernel receipts):** `vnm_eu_sign_iff_strict_majority`, `vnmUniformLottery98_imp_bond56`, `bond56_imp_exists_vnmUniformLottery98`, `vnmUniformLottery98_iff_bond56` — all printed `[propext, sorryAx, Classical.choice, Quot.sound]`. The vNM reduction to `NonRelativizingSignPreservingUpperBond56` is therefore carried from `translation_room_98` as a **booked, unreceipted in this room** item, not as a verified theorem here. No equivalence, refutation, or triviality is claimed as a kernel receipt of the file as a whole: `EXIT=1` and 4 `sorryAx` lines fail the kernel-grade gate.

Selection, evidence-pool deduplication (Fig 2 :40), and the exact verbatim real-source quotes are unchanged from `papers/translation_room_98.md`: 8 primary counterparts (#1 Kirchhoff, #2 vNM, #3 Gauss–Markov, #4 Shannon, #5 Tomasulo, #9 Onsager, #50 DPLL, #70/#98 FFK) + 3 `Iff.rfl` aliases (#53 DLX, #69 Hamming, #22 Hoare/Floyd with #59/#92), all kernel-verified above except the E2-blocked vNM chain.

## [C] unbundle-vs-import: two named errors vs a new atom

Inherited unchanged and now kernel-receipted:
1. **Gauss–Markov (#3/#7):** (i) exact rational solve = `MultiplicityFaithfulBasis98 k` (`= CodingTheoryHammingBound95 k`, `= SharpPSubsetFP40` uncosted) — receipts #7, #11; (ii) quadratic-loss tolerance = `ApproxMultiplicativeOne98`, unconditionally inhabited (`A ≡ 0`) — receipt #6. 0 new atoms.
2. **Onsager (#9 / translate_95 #17):** (i) `C1 SignExact` at `2^(n-1)` → `∃ k, HalfCertShape k ↔ PPEqP43`; (ii) `C3 MultiplicityFaithful` → `∃ k, MultiplicityFaithfulBasis98 k ↔ SharpPSubsetFP40`; conjunction = `SharpPSubsetFP40` — receipts #18, #19, #20 (**E3 now kernel-clean**). The custom atom `ReciprocalSignAtHalf(k)` has NO Lean type in `closure(Γ99)` and is **REFUSED-UNTRANSLATABLE** (exact failing term = unknown constant `ReciprocalSignAtHalf`), never renamed.
3. **FFK GapP (#70/#98):** (i) arithmetic identity `0 < 1 − f² ↔ f = 0` — receipts #24, #25; (ii) unpriced `code(D)`-built GapP machine with gap `2·SharpSAT C − 2^n` — booked `FFKUnpaidGapPMachine98` / `ffk98_unpaid_bridge`, never inhabited.

## Exact failing terms by workaround currency

| Currency | Exact failing term in `closure(Γ99)` | Workarounds tested |
|---|---|---|
| **Size / fixed width** | `TomasuloWidthBoundedSchedule98 w k` **unconditionally refuted** (`tomasuloWidthBoundedSchedule98_refuted`, receipt #17): `exists_cnfOfCount49` gives `C = r (w+1)` with `w < SharpSAT C`, contradicting `(S C).length ≤ w ∧ (S C).length = SharpSAT C`; booked `tomasulo98_unpaid_countFaithfulSchedule k` | Tomasulo / CDC 6600 (#5/#16), Shannon truth tables (#4), Algorithm X/DLX (#53) |
| **Model shift / restricted domain** | `KirchhoffMatrixTreeEffect98 ∅ k` unconditionally inhabited (receipt #8, **E1 kernel-clean**) while `KirchhoffMatrixTreeEffect98 Set.univ k` is refuted under `hAbs` (receipt #10); `kirchhoffMatrixTreeEffect98_restricted_does_not_lift hAbs` (receipt #9); `kirchhoff98_unpaid_signBridge hD` | Kirchhoff matrix-tree (#1), Hamming sphere-packing (#69), Onsager linear response (#9) |
| **Approximation / numerical tolerance** | `ApproxMultiplicativeOne98` unconditionally inhabited (`A ≡ 0`, receipt #6); additive `< 1` at `2^(n-1)` is the unbridged `NonRelativizingSignPreservingUpperBond56 hD ↛ PPEqP43` (**E2 repair failed**, so the vNM arithmetic receipt `vnm_eu_sign_iff_strict_majority` carries `sorryAx` in this room); Stockmeyer's multiplicative `1+1/q(n)` never yields additive `< 1` | Gauss least squares (#3/#7), vNM rational EU (#2), Stockmeyer S06/S07 |
| **Randomness** | Monty-Hall fractional coverage is search only ([B]); zero-error randomness collapses to the deterministic `CombinatoricsEnumerative95 k` shape (`↔ PPEqP43`, receipt #14), bounded-error randomness has no `#SAT`-exact typed receipt; `ffk98_unpaid_bridge hD` | Toda's randomized truth-table reductions, Monte-Carlo estimators; [B] never promoted to a proof obligation |
| **Oracle / GapP currency** | `FFKUnpaidGapPMachine98 hD` requires `g = 1 − ffkHalfGap98 C C.numVars²` at degree `k` from `code(D)`; `ffk98_unpaid_bridge hD`; S1/S2 + Green–Rothe (S21 Thm 4.12) kill the relativized lift | FFK GapP `1 − f²` (#70/#98) |
| **Theorem 58.2 `N = 2^n` full-read floor** | `tomasulo_unbounded_modelCount98` (receipt #16), `multiplicityFaithfulBasis98_refuted_by_hAbs` (receipt #5), `kirchhoff98_unpaid_signBridge`, `dpll98_unpaid_orToHalfBridge` | All 8 primary candidates: "without approximation (r=1) or without randomization (ε=0), the obvious upper bound of N samples cannot be significantly improved" |

## SUPPORT × REACHABILITY × NOVELTY guard and shape rule

- For each of the four open targets (`hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`): `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` ⇒ `INERTNESS (PROPOSAL only)` for every translated candidate. `CROSSES = 0`; no atom added to `closure(Γ99)`.
- **Shape rule:** effects travel, causes do not (Fig 6 :30, verbatim: `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."`). A field's local cause (Laplacian cofactor, utility weights, normal-equation matrix, relay netlist, reservation stations, Onsager `L_ij`, splitting rule, NTM path-count gap) never travels; only the typed effect term (`ComputableInPolyDeg k`, `SharpSAT`, `HalfCertShape k`, `MultiplicityFaithfulBasis98 k`, `NonRelativizingSignPreservingUpperBond56`) is admissible. `RELATEDNESS` never upgrades to `EXCHANGEABLE-CURRENCY-BOND` (room 66); `ReciprocalSignAtHalf(k)` stays a refusal, and the defective E2 `change` repair stays a booked refusal rather than a fourth compile ([A]).

## ALL-FIGURES COMPLIANCE (16 rows, verbatim line + independent application)

| Figure (verbatim line) | Independent application to translation room 99 |
|---|---|
| Fig 1 :3 "Everything here either produces a residual or consumes the library." | Each of the 8 primary counterparts either produces a booked residual (exact failing term / workaround currency) or consumes `FrontierTierC45..49` / `FrontierTranslation95` atoms; E1 and E3 produce receipts, E2 produces a booked residual. |
| Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | #6 into #2, #7 into #3, #16 into #5, #98 into #70, plus DLX/Hamming/Hoare aliases counted once each per typed shape, never as independent crossings. |
| Fig 3 :19 "Optimising a link that already works cannot rescue one that does not." | Repairing the E1/E3 elaboration defects cannot rescue the broken `MultiplicityFaithfulBasis98 → PPEqP43` link; the E2 `change` substitution optimizes a working-looking line without fixing the rewrite occurrence. |
| Fig 4 :22 "Only methods cross up. Only head starts come down." | The room's typed-shape translation method crosses up into the 29 verified receipts; real-world use cases remain recordings and never become kernel receipts. |
| Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | `REACHABILITY = 0` on all four open targets stops the mint; the 3/3 compile budget exhaustion is booked as `refusal_runtime_budget_99` rather than re-widened ([A]). |
| Fig 6 :21 "MINT composes inside the closure and can never add an atom." | `closure(Γ99) := FrontierTierC49.ClosureGamma49`; every translation reuses an already-named atom; `CROSSES = 0`, 0 atoms imported. |
| Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 99 differs from `translate_98` by applying exactly the three verbatim repairs of `refusal_runtime_budget_98` to a disjoint file, matching the E1-E3 residual surfaced there. |
| Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." | Testing the three repairs leaves `closure(Γ99)` unchanged; `REAL-SOLUTION-FOUND` labels and repair attempts are search-grade, never atoms. |
| Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Likelihood scores 13 down to 8 and the 180-row index are filters; only `EXIT=0` + trio axioms + 0 `sorryAx` is a witness, and attempt 3 did NOT supply it (1 error, 4 `sorryAx` lines). |
| Fig 10 :47 "a convention that decides an outcome has stopped being one" | Fixed cost index `k`, hardware width `w`, and multiplicative-factor-1 tolerance are conventions; widening compile or statement tolerance to force a crossing would convert a convention into a verdict ([A]). |
| Fig 11 :43 "The habitat is enumerated, never composed." | Habitat = the 180 `REAL-SOLUTION-FOUND` rows / 8 selected counterparts / 3 aliases / `FrontierTierC45..49` + `FrontierTranslation95` atom list / the 3 booked repairs, enumerated from files, never composed into a new language. |
| Fig 12 :125 "A composition costs in two currencies, and they do not add." | `[bits]` (`code(D)` + fibre description), `[actions]` (degree-`k` evaluation), `[count]` (`SharpSAT`), `[precision]` (`< 1` at `2^(n−1)`) held apart; no bits-actions sum and no Monty-Hall fractional coverage promoted to proof ([B]). |
| Fig 13 :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" | The 8 primary + 3 alias counterparts are arrangements over the six indivisible terms; `MultiplicityFaithfulBasis98`, `CombinatoricsEnumerative95`, `HalfCertShape`, `NonRelativizingSignPreservingUpperBond56`, `ApproxMultiplicativeOne98` and `ExactEqualityFromCode56` exhaust the reachable typed shapes. |
| Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | The index's likelihood scores cannot score the kernel verdict; only Lean's receipt does, with the instrument (`ClosureGamma98`, receipt #1) named. Here the instrument returned `EXIT=1`, so no whole-file receipt is claimed. |
| Operators :70 "a refutation is a negation, which is why a vocabulary without it can only accumulate" | `tomasuloWidthBoundedSchedule98_refuted`, `gaussMarkovNormalEquations98_refuted_by_hAbs`, `kirchhoffMatrixTreeEffect98_restricted_does_not_lift` and `ffk_gap_identity_int` are negations; `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` are negations of content (inert vocabulary); `ReciprocalSignAtHalf(k)` and the unrepaired E2 term are refusals. |
| Symbols :104-106 "Whatever settles the question and does not change its answer because of what any frame thinks. It is not a frame and has no vantage to update from. Not in the library; the loop cannot modify it." | The ground is the Lean kernel receipt plus verbatim failing terms; it did not move when 180 real-world counterparts pushed on it, and it did not move when the 3-attempt budget was exhausted with the E2 error. |

All 16 figures are upheld simultaneously; where a figure line governs only the reading and not an empirical quantity (e.g. Fig 4 :22 on method-vs-head-start), that limit is stated rather than strained. No NO-LINE-GOVERNS row is fabricated.

## FIVE NAMED FAILURES AUDIT

| Failure | Room `translate_99` check | Result |
|---|---|---|
| (i) Rooms renaming a closure | `ClosureGamma98 := FrontierTierC49.ClosureGamma49`; no banked constraint `C1..C229`, no `FrontierTierC45..49` theorem renumbered or re-derived; index rows and quotes used verbatim from `real_solution_import_index_98.json`; the 3 applied repairs are byte-exact from the booking. | Compliant |
| (ii) Anchor read too narrowly | Four grades kept distinct: real-world source quote = citation grade, likelihood score = search/filter grade, figure line = Tether grade, `#print axioms` receipt = formal grade. Attempt 3's 29 clean lines are NOT promoted to a whole-file kernel receipt. | Compliant |
| (iii) Inert vocabulary | `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` prove unconditioned inhabitation of the eroded shapes (receipts #6, #21); `ReciprocalSignAtHalf(k)` refused as undefined; every row names its governing effect term. | Compliant |
| (iv) Pricing that is descriptive | Counts exact over 180 `REAL-SOLUTION-FOUND` rows / 8 primary + 3 alias counterparts / 59 declarations / 33 `#print axioms` lines / 3 attempted compiles × 180 s / 1 error / 1 warning; currencies `[bits]`, `[actions]`, `[count]`, `[precision]` never summed (Fig 12 :125-126). | Compliant |
| (v) Repetition as traction | Kirchhoff / Gauss / DLX / Hamming share ONE `MultiplicityFaithfulBasis98` atom; Shannon / Hoare share ONE `CombinatoricsEnumerative95` atom; vNM reduces to ONE named bond (unreceipted here due to E2); Onsager unbundled to TWO named errors; `CROSSES = 0`. | Compliant |

## Build receipt, axiom audit, and `refusal_runtime_budget_99`

Fixed sliderule [A], declared before attempt 1: **3 compile attempts × 180 s**, serialized slot only via `C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner translate-99`, no tolerance re-widened, no fourth compile. Every attempt stayed well below 180 s; the slot released cleanly each time.

| Attempt | Workdir / command inside slot | Result | Exact errors |
|---|---|---|---|
| 1 | `C:\Users\Admin\Desktop\decode\PvNP-Lean` / `$env:LEAN_PATH='.'; lake env lean lean/FrontierRealImport99.lean` | `EXIT=1` | `lean/FrontierRealImport99.lean:45:0: error: unknown module prefix 'FrontierTranslation95'`; `No directory 'FrontierTranslation95' or file 'FrontierTranslation95.olean' in the search path entries: c:\Users\Admin\.elan\toolchains\leanprover--lean4---v4.37.1\lib\lean`, `.`, `...\v4.37.1\lib\lean` (sibling `.olean` files live in `lean/`, not repo root; root picks up default toolchain v4.37.1). |
| 2 | `C:\Users\Admin\Desktop\decode\PvNP-Lean` / `$env:LEAN_PATH='.;.\lean'; lake env lean lean/FrontierRealImport99.lean` | `EXIT=1` | `lean/FrontierRealImport99.lean:45:0: error: failed to read file '.\lean\FrontierTranslation95.olean', incompatible header` (olean header `4.37.0` vs default toolchain `v4.37.1`). |
| 3 | `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean` / `$env:LEAN_PATH='.'; lake env lean -R . FrontierRealImport99.lean` (pinned `lean/lean-toolchain` = `leanprover/lean4:v4.37.0`, imports resolve) | **`EXIT=1`** | 1 error, verbatim: `FrontierRealImport99.lean:232:2: error: 'change' tactic failed, pattern 1 / 2 < ↑s / 2 ^ n is not definitionally equal to target ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`. 1 warning, verbatim: `FrontierRealImport99.lean:189:2: warning: 'simp' already closes the goal` / `Hint: Use 'simp' instead of 'simpa': [apply] simp at hC`. |

**Axiom audit (attempt 3, all 33 `#print axioms` lines):** 29 declarations printed **strictly `[propext, Classical.choice, Quot.sound]`** (the 29 verified theorems listed above, including E1's `kirchhoffMatrixTreeEffect98_empty_inhabited`, E3's `onsagerUnbundled98_iff_sharpPSubsetFP40`, and `translation_room_98_ledger`). 4 declarations printed `[propext, sorryAx, Classical.choice, Quot.sound]`: `vnm_eu_sign_iff_strict_majority`, `vnmUniformLottery98_imp_bond56`, `bond56_imp_exists_vnmUniformLottery98`, `vnmUniformLottery98_iff_bond56` — all transitive error-recovery artifacts of the single E2 failure.

**BOOKED: `refusal_runtime_budget_99`.** 3/3 attempts consumed, `EXIT=1` on attempt 3, no fourth compile, no re-widening of [A] (neither compile tolerance nor statement tolerance). The kernel-grade gate is **NOT MET**: `EXIT=1`, 4 `sorryAx` lines; no `.olean` produced for `FrontierRealImport99.lean`. Lexical hygiene of `lean/FrontierRealImport99.lean`: 0 `sorry`, 0 `admit`, 0 `native_decide` constants (0 lexical hits at all; `axiom` appears only in two comments at lines 440 and 589 and in the 33 `#print axioms` commands; `sorryAx` appears solely as Lean's error-recovery artifact for E2). No smuggled `hAbs`/`hPP`/`ExactEqualityFromCode56`/`thresholdComparisonEQ49` in any proved bridge.

**Exact residual diagnosis (recorded, NOT compiled):** `change` replaces the entire goal, so `change (1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n` cannot match the iff target `↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s`; room 98's recorded alternative (`rw [gt_iff_lt]` before `lt_div_iff₀`, or `change ((1 / 2 : ℚ) < (s : ℚ) / (2 : ℚ) ^ n) ↔ (2 : ℕ) ^ n < 2 * s`) stays uncompiled by [A]. E1's warning is cosmetic (`simp at hC` would silence it) and is likewise left untouched, since room 99 applies ONLY the three specified repairs.

## Verdict (from the figures and the attempts)

Room `translate_99` tested the three verbatim local repairs booked by `refusal_runtime_budget_98` in a disjoint file under a fresh fixed 3 × 180 s budget. E1 and E3 are discharged with clean trio-axiom receipts; E2 is not, because the specified `change` line targets the whole iff rather than the `<` occurrence, leaving one error and four `sorryAx`-tainted declarations in the vNM chain. 29/33 declarations are kernel-verified at strictly `[propext, Classical.choice, Quot.sound]`, covering the Kirchhoff restricted-domain triviality and no-lift, Gauss unbundling, Shannon threshold reduction, unconditional Tomasulo refutation, Onsager unbundling equivalence, DPLL `PEqNP40` equivalence, FFK arithmetic identity, all three evidence-pool aliases, and the 11-conjunct ledger. No workaround supplies an inhabitant for `hAbs`, `hPP`, `ExactEqualityFromCode56` or `thresholdComparisonEQ49`; `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` throughout, `CROSSES = 0`. Fixed tolerance [A] held with `refusal_runtime_budget_99` booked, Monty-Hall fractional coverage [B] stayed search-only, unbundle-vs-import [C] kept two already-named errors distinct from the undefined `ReciprocalSignAtHalf(k)`, and closure was declared formally per room [D]. **No unconditional P=NP or P≠NP claim.**
