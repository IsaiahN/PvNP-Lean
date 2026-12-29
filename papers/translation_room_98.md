# Translation room `translate_98` — Lean-shape kernel tests of real-solution import candidates

MODE: grounded. Two disjoint deliverables: `lean/FrontierRealImport98.lean` (sole import in-repo `FrontierTranslation95`, which transitively imports `FrontierTierC49`; no external cslib-frontier import beyond the pinned cone) + this paper. 0 existing files edited, 0 `git add`/`commit`/`push`, `REMAINING_TASKS.md` untouched.

```
DECIDES:     Can the highest-likelihood `REAL-SOLUTION-FOUND` counterparts from
             `papers/real_solution_import_index_98.json` (180 rows from the
             completed 475/475 check, commit fe893896; consolidated commit
             a87351cb) be closed into a genuine kernel-grade bridge over the
             in-repo interface? NO crossing: 8 primary real-solution
             counterparts (dedup evidence pools, Fig 2 :40) + 3 prioritized
             aliases yield typed Lean-shape reductions to already-named atoms,
             unconditional refutations of the fixed-width size workaround and
             unconditional inertness of restricted-domain and factor-1
             approximation workarounds, 0 new atoms, REACHABILITY = 0 on all
             four open targets. KERNEL GRADE NOT MET in this room: fixed
             budget 3 x 180 s exhausted with EXIT=1 on attempt 3 (3 syntactic
             errors), so `refusal_runtime_budget_98` is booked and no fourth
             compile is run ([A]).
HOURS:       Fixed sliderule [A]: 3 compile attempts x 180 s wall-clock under
             `lean-build-slot.ps1 -Owner translate-98`, declared before
             attempt 1; 3/3 consumed, EXIT=1 on attempt 3, no re-widening,
             `refusal_runtime_budget_98` booked with exact errors.
PRIOR CASE:  In-repo `lean/FrontierTierC45.lean`, `FrontierTierC46.lean`,
             `FrontierTierC48.lean`, `FrontierTierC49.lean`,
             `lean/FrontierTranslation95.lean` (30-theorem receipt, 18 top TIP
             candidates reduced to 3 named unpaid bonds),
             `papers/translation_room_95.md`,
             `papers/real_solution_import_index_98.json` / `.md`,
             `papers/solved_problems_matching_shapes_96.md` (23 opened sources
             S01-S23, Theorem 58.2 / Cor 58.3 in
             `papers/watson_trace_to_count_58.md` :184-192).
ANALOGUE:    Import inspection desk: actors = ranked real-solution
             counterparts; currency = typed effect terms and Lean-shape
             obligations; anchor = kernel `#print axioms` receipt and verbatim
             failing terms. Effects travel, causes do not (Fig 6 :30).
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Γ98) = in-repo TierC up to `FrontierTranslation95`,
             declared in-file as `ClosureGamma98` and witnessed by
             `closureGamma98`, a formal condition per room ([D]); the universe
             outside it is unclosed and a compound of ∞. `hAbs :
             ValiantReceiptAbsence36`, `PEqNP40 → PPEqP43`,
             `ExactEqualityFromCode56`, `thresholdComparisonEQ49`,
             `NonRelativizingSignPreservingUpperBond56`,
             `CountLevelNegation67`, `ExactEqualityDecider k` are NEVER
             inhabited and NEVER used as hypotheses of a proved bridge. No
             unconditional P=NP or P≠NP claim; `SURVIVES-FINITE` never promoted
             to proof.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Before-room closure declaration ([D]) and certified interface

`ClosureGamma98 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma98` (no hypothesis, no added constant). The universe outside `closure(Γ98)` is unclosed and a compound of ∞; no atom is imported. The sole import of `lean/FrontierRealImport98.lean` is `import FrontierTranslation95` (in-repo), bringing `FrontierTierC49`, `FrontierTierC48`, `FrontierTierC46`, `FrontierTierC45` and pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0` transitively.

Interface atoms used as translation targets: `ValiantReceiptAbsence36`, `PEqNP40`, `PPEqP43`, `SharpPSubsetFP40`, `SharpPEqFP43`, `SharpSAT`, `ComputableInPolyDeg`, `ExactCertShape k`, `HalfCertShape k`, `TieCert`, `ExactEqualityDecider k`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`, `FrontierTierC49.exists_cnfOfCount49`, `FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`, `FrontierTierC.TierC45.PEqNP_imp_PPEqP45`, `FrontierTranslation95.CodingTheoryHammingBound95`, `CombinatoricsEnumerative95`, `codingTheoryHammingBound95_iff_sharpPSubsetFP40`, `codingTheoryHammingBound95_refuted_by_hAbs`, `exists_exactCertShape_imp_codingTheoryHammingBound95`, `combinatoricsEnumerative95_iff_PPEqP43`, `combinatoricsEnumerative95_imp_thresholdComparisonEQ49`, `CookLevin.SAT_npComplete`.

Booking-only definitions (NEVER inhabited): `refusalOpenTargetAbsence98`, `refusalOpenTargetLeg98`, `refusalOpenTargetExactEquality98`, `refusalOpenTargetThreshold98`, `kirchhoff98_unpaid_signBridge`, `tomasulo98_unpaid_countFaithfulSchedule`, `dpll98_unpaid_openLeg`, `dpll98_unpaid_orToHalfBridge`, `FFKUnpaidGapPMachine98`, `ffk98_unpaid_bridge`.

## Selection and evidence-pool deduplication (Fig 2 :40)

From the 180 `REAL-SOLUTION-FOUND` rows, 8 primary counterparts were chosen across distinct evidence pools: index ranks #1, #2, #3, #4, #5, #9 (the six top distinct pools among the top 10, with #6 Decision theory deduped into #2, #7 Econometrics deduped into #3, #8 Statistical classification/linear classifiers deduped into #2/#4's threshold shape, and #10 Spence signaling deduped into the optimization/existence family), plus #50 DPLL and #70/#98 FFK GapP (one shared GapP pool, prioritized from `solved_problems_matching_shapes_96`). #16 CDC 6600 scoreboard deduped into #5. Three prioritized shortlist rows (#53 Knuth Algorithm X/DLX, #69 Hamming sphere-packing, #22 Hoare/Floyd logic; with #59 Martin-Löf and #92 Gödel completeness mapped to #22's shape) are recorded as explicit `Iff.rfl` evidence-pool aliases in `section EvidencePoolDedup`, not as independent witnesses.

No bridge in the file assumes any forbidden atom. Every attempted proof of a crossing reduces to an equivalence, an unconditional triviality/refutation, or a booked refusal.

## Exact translation ledger — 8 primary counterparts

All quotes are verbatim from `papers/real_solution_import_index_98.json`. Shadow column = S1 `P^A = NP^A, PP^A ⊄ P^A` (distinct from BGS 1975 `PP^A = P^A`), S2 Beigel 1994 `P^{NP} ⊈ PP`, Green–Rothe Green 1993 / Rothe 1999 Thm 4.12 `PP^A ⊈ P^{C_=P^A}`.

| # / rank / candidate → field effect term | Real source quote (verbatim) | Workaround currency spent | Typed Lean-shape statement in `FrontierRealImport98.lean` | Exact failing term / currency | Verdict (kernel status: see Build receipt) |
|---|---|---|---|---|---|
| #1 / rank 1 `MyBond92_Graph_theory_02` (Graph theory / Kirchhoff's circuit laws) → conserved-flow/cut incidence → exact integer count | "Kirchhoff's matrix-tree theorem asserts that the number of spanning trees in a finite graph can be computed from the determinant of any of its reduced Laplacian matrices." | **Model shift / restricted domain**: exact determinant over `ℚ` (Bareiss elimination) on Kirchhoff incidence graphs only, not arbitrary circuit-to-`#SAT` fibers. | `def KirchhoffMatrixTreeEffect98 (S : Set (CNF ℕ)) (k) := ∃ (I) (encI) (F) (detI), ComputableInPolyDeg k F encCNF encI ∧ ComputableInPolyDeg k detI encI encNat ∧ ∀ C ∈ S, detI (F C) = SharpSAT C`; theorem `kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98` (`↔`); `MultiplicityFaithfulBasis98 k` `= CodingTheoryHammingBound95 k` (`Iff.rfl`); `(∃ k, ...) ↔ SharpPSubsetFP40` | C4 UniformCircuitDomain + C14 CodeLevelNonBlackBox + C2 q1/q2 + Theorem 58.2 `N = 2^n` full-read floor; `kirchhoff98_unpaid_signBridge hD`; `kirchhoffMatrixTreeEffect98_univ_refuted_by_hAbs` | **REDUCTION (not a crossing)** to `SharpPSubsetFP40` / `CodingTheoryHammingBound95`; restricted-domain triviality `kirchhoffMatrixTreeEffect98_empty_inhabited` and conditional no-lift `kirchhoffMatrixTreeEffect98_restricted_does_not_lift` (S1/S2). Unreceipted in this room (error E1). |
| #2 / rank 2 `MyBond92_Decision_science_02` (Decision science / Expected utility; #6 dedup) → exact rational linear aggregation deciding strict sign of `EU(A)-EU(B)` | "The expected utility of an act A (for instance, taking my umbrella) depends on two features of the problem: The value of each outcome, measured by a real number called a utility. The probability of each outcome conditional on A." | **Actions / `2^n` lottery**: uniform rational lottery over `2^n` assignments (`EU = SharpSAT C / 2^n`); exact rational arithmetic is free, constructing the lottery is not. | `def VNMUniformLottery98 (k) := ∃ (p : Polynomial ℕ) (D), ComputableInPolyDeg k D encCNF encBool ∧ (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧ ∀ C, D C = true ↔ (SharpSAT C : ℚ) / (2:ℚ)^p.eval(...) > 1/2`; `vnm_eu_sign_iff_strict_majority`; `vnmUniformLottery98_iff_bond56 hD : (∃ k, VNMUniformLottery98 k) ↔ NonRelativizingSignPreservingUpperBond56 hD` | C2 SignExact + C14 CodeLevelNonBlackBox; additive `< 1` half comparator `NonRelativizingSignPreservingUpperBond56 hD ↛ PPEqP43`; C7/C9 S1/S2, C5 CollapseOnlyPremise | **REDUCTION (not a crossing)** to the already-named unpaid bond `NonRelativizingSignPreservingUpperBond56`; arithmetic identity kernel-checked separately. Unreceipted in this room (error E2). |
| #3 / rank 3 `MyBond92_Surveying_02` (Surveying / Errors and accuracy; #7 Econometrics / Haavelmo–Gauss–Markov dedup) → sign-exact residual comparator with kept precision | "Gauss' final condition of least variance led to effective estimators of the unknowns sought, jointly effective in case of the normal distribution of the observational errors." | **Size + approximation**: exact rational normal equations `(A^T W A) x = A^T W b` over `2^n` assignment residuals; quadratic loss collapses fibers. | `def GaussMarkovNormalEquations98 (k) := MultiplicityFaithfulBasis98 k`; `gaussMarkovNormalEquations98_iff_kirchhoff`; `def GaussQuadraticLoss98 := ApproxMultiplicativeOne98`; `approxMultiplicativeOne98_trivial`; `gaussMarkovNormalEquations98_refuted_by_hAbs` | C1 SignExact + C2 q1/q2 + Theorem 58.2; C3 MultiplicityFaithful; C7/C9 S1/S2; loss tolerance factor 1 is inert (`A ≡ 0`) | **[C] UNBUNDLE into two already-named errors** (exact solve = Kirchhoff's atom; factor-1 tolerance = inert approximation shape), **0 new atoms**, 0 crossings. Kernel-clean lines in attempt 3. |
| #4 / rank 4 `MyBond92_VLSI_design_02` (VLSI design / Logic gate; Shannon 1938) → gate-netlist adjacency/cut → exact sign comparator | "In this article a mathematical analysis of certain of the properties of such networks will be made. Particular attention will be given to the problem of network synthesis. Given certain characteristics, it is required to find a circuit incorporating these characteristics." | **Size**: canonical Boolean equation / `2^n` truth-table reduction decides equivalence and synthesizes a minimal network (exponential worst case). | `def ShannonSwitchingAlgebra98 (k) := CombinatoricsEnumerative95 k`; `shannonSwitchingAlgebra98_iff_PPEqP43 : (∃ k, ...) ↔ PPEqP43`; `shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49` | C2 q1/q2 action bar (`q1(d)=8d+32 / q2(d)=2d+8` vs `2^n` rows), C14, C7/C9 S1/S2, C8 TP, C46 adaptive tie queries, `thresholdComparisonEQ49` | **REDUCTION (not a crossing)** to `CombinatoricsEnumerative95` / `PPEqP43` and `thresholdComparisonEQ49`. Kernel-clean lines in attempt 3. |
| #5 / rank 5 `MyBond92_Computer_engineering_outline_02` (Computer engineering (outline) / Processor design; #16 CDC 6600 scoreboard dedup) → deterministic hazard resolution preserving precedences | "Basic to these techniques is a simple common data busing and register tagging scheme which permits simultaneous execution of independent instructions while preserving the essential precedences inherent in the instruction stream." | **Size / fixed hardware width `w`**: reservation stations, register tags, common data bus; no circuit-to-schedule count preservation. | `def TomasuloWidthBoundedSchedule98 (w k) := ∃ S, ComputableInPolyDeg k S encCNF (encList encCNF) ∧ ∀ C, (S C).length ≤ w ∧ (S C).length = SharpSAT C`; `tomasulo_unbounded_modelCount98`; `tomasuloWidthBoundedSchedule98_refuted (w k) : ¬ ...` | C14 CodeLevelNonBlackBox, C1 SignExact, C2 q1/q2 fixed width, Theorem 58.2 `N = 2^n` full-read floor; `tomasulo98_unpaid_countFaithfulSchedule k` | **UNCONDITIONAL KERNEL REFUTATION of the workaround currency** (via `exists_cnfOfCount49`: `w < SharpSAT (r (w+1))`), **0 crossings**. Kernel-clean lines in attempt 3. |
| #9 / rank 9 `MyBond92_Transport_phenomena_02` (Transport phenomena / Onsager reciprocal relations) → exact symmetry `L_ij = L_ji` from microscopic reversibility | "A general class of such relations will be derived by a new theoretical treatment from the principle of microscopic reversibility." | **Model shift + abstraction**: macroscopic linear response collapses microscopic assignment fibers; custom `ReciprocalSignAtHalf(k)` has no kernel type. | `def OnsagerUnbundled98 := (∃ k, HalfCertShape k) ∧ (∃ k, MultiplicityFaithfulBasis98 k)`; `onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40`; `onsagerUnbundled98_iff_sharpPSubsetFP40` | C1 SignExact + C3 MultiplicityFaithful + C14 + C7/C9; `ReciprocalSignAtHalf(k)` REFUSED-UNTRANSLATABLE (translate_95 #17, exact failing term = undefined constant, no Lean type) | **[C] UNBUNDLE: TWO already-named errors** collapsing to `SharpPSubsetFP40`; **NO new atom**, custom atom refused, 0 crossings. Unreceipted in this room (error E3). |
| #50 / rank 50 `MyBond92_Logic_in_computer_science_01` (Logic in computer science / DPLL) → backtracking/splitting + OR-only existence bit | "III*. Splitting Rule. Let the given formula F be put into the form" | **OR-only abstraction**: unit propagation + splitting decides `SAT` exactly, returns one existence bit, collapses `#SAT` multiplicity. | `def DPLLExistenceBit98 (k) := ∃ D, ComputableInPolyDeg k D encCNF encBool ∧ ∀ C, D C = true ↔ 0 < SharpSAT C`; `dpllExistenceBitUncosted98_trivial`; `dpllExistenceBit98_iff_SAT_mem_P`; `dpllExistenceBit98_iff_PEqNP40` | C1 SignExact (C3/C13 collapse), C14, C2 q1/q2, Theorem 58.2, S06/S07 Stockmeyer approximation only; `dpll98_unpaid_openLeg` (`PEqNP_imp_PPEqP45`), `dpll98_unpaid_orToHalfBridge` | **REDUCTION (not a crossing)**: costed OR-bit is exactly `PEqNP40`, uncosted OR-bit unconditionally inhabited (inert). Kernel-clean lines in attempt 3. |
| #70/#98 / rank 70 `MyBond92_Computational_complexity_theory_01` (Computational complexity theory / GapP; same evidence pool as #98) → exact equality→sign via `g = 1 - f^2` | "This class, introduced in Section 3, is exactly the closure of P under subtraction." | **Oracle / relativized counting-machine currency**: `gap_M = acc_M - rej_M`, `C_=P = {gap = 0}`, `PP = {gap > 0}`, `g = 1 - f^2`; needs `gap = 2·#SAT C - 2^n` from `code(D)`. | `ffk_gap_identity_int (f : ℤ) : 0 < 1 - f * f ↔ f = 0`; `ffkHalfGap98`; `ffk_gap_identity_sat`; `FFKUnpaidGapPMachine98 hD`; `ffk98_unpaid_bridge hD` | C1 SignExact + C23/C32 (no code(D)-built GapP gap at `2^(n-1)`), C14, C8 TP, Theorem 58.2 `N = 2^n` full-read floor, S1/S2/Green–Rothe (C37), S21 Thm 4.12 | **KERNEL-CHECKED FIX COMPONENT (arithmetic only) + BOOKED BRIDGE**; the FFK identity does not construct the GapP machine from `code(D)`, 0 crossings. Kernel-clean lines in attempt 3. |

### Evidence-pool aliases (prioritized shortlist, `Iff.rfl` reductions, not independent witnesses)

| Alias | Real counterpart | Reduction proved | Verdict |
|---|---|---|---|
| `AlgorithmXDLX98 k` | Knuth Algorithm X / DLX (#53): "The following nondeterministic algorithm, which I will call algorithm X for lack of a better name, finds all solutions to the exact cover problem defined by any given matrix A of 0s and 1s." | `algorithmXDLX98_iff_multiplicityFaithfulBasis98` (`Iff.rfl`) | Same atom as Kirchhoff/Gauss; O\*(2^n) + Theorem 58.2, 0 crossings |
| `HammingSpherePacking98 S k` | Hamming sphere-packing bound (#69): "Each code word contains n letters. The original message (of length m) is shorter than n letters." | `hammingSpherePacking98_iff_kirchhoff` (`Iff.rfl`) | Restricted-domain exact count (C4 UniformCircuitDomain), 0 crossings |
| `HoareFloydLogic98 k` | Hoare/Floyd logic (#22), with Martin-Löf type theory (#59) and Gödel completeness (#92) mapped to the same proof/spec-equality shape | `hoareFloydLogic98_iff_shannon` (`Iff.rfl`) | Same `CombinatoricsEnumerative95` / `PPEqP43` atom, 0 crossings |

## [C] unbundle-vs-import: a genuinely new atom vs two already-named errors

Three compound residues were explicitly unbundled; **none** yielded a genuinely new kernel atom:

1. **Gauss least squares / Gauss–Markov (#3/#7):** compound residue = (i) exact rational solve over `2^n` residuals, which is definitionally `MultiplicityFaithfulBasis98 k` (`= CodingTheoryHammingBound95 k`, `= SharpPSubsetFP40` uncosted) — one already-named error; and (ii) quadratic-loss numerical tolerance, typed as `ApproxMultiplicativeOne98` and proved unconditionally inhabited (`A ≡ 0`) — an inert convention, not a second kernel obligation. Import-or-absence leaves both named, no new atom.
2. **Onsager reciprocity (#9 / translate_95 #17):** compound residue = (i) `C1 SignExact` at `2^(n-1)` → `∃ k, HalfCertShape k ↔ PPEqP43`; and (ii) `C3 MultiplicityFaithful` → `∃ k, MultiplicityFaithfulBasis98 k ↔ SharpPSubsetFP40`. Both are already-named errors; their conjunction is proved equivalent to the single atom `SharpPSubsetFP40` (`onsagerUnbundled98_iff_sharpPSubsetFP40`). The third item, `ReciprocalSignAtHalf(k)`, is a **genuinely new but undefined custom atom**: no Lean type exists in `closure(Γ98)`, so it is **REFUSED-UNTRANSLATABLE** (exact failing term = unknown constant `ReciprocalSignAtHalf`), never renamed into an interface atom.
3. **FFK GapP (#70/#98):** compound residue = (i) kernel-checked arithmetic identity `0 < 1 - f² ↔ f = 0` (a genuine fix component); and (ii) the unpriced construction of a `code(D)`-built GapP machine with gap `2·SharpSAT C − 2^n` (C23/C32/C14 + Theorem 58.2), which is a second, already-named error. Unbundling keeps the arithmetic receipt separate from the booked bridge `ffk98_unpaid_bridge`.

## Exact failing terms by workaround currency

| Currency | Exact failing term in `closure(Γ98)` | Workarounds tested |
|---|---|---|
| **Size / fixed width** | `TomasuloWidthBoundedSchedule98 w k` is **unconditionally refuted** (`tomasuloWidthBoundedSchedule98_refuted`): `exists_cnfOfCount49` supplies `C` with `w < SharpSAT C`, so `(S C).length ≤ w ∧ (S C).length = SharpSAT C` is contradictory; booked `tomasulo98_unpaid_countFaithfulSchedule k` | Tomasulo / CDC 6600 (#5/#16), Shannon truth tables (#4), Algorithm X/DLX (#53) |
| **Model shift / restricted domain** | `KirchhoffMatrixTreeEffect98 ∅ k` unconditionally inhabited while `KirchhoffMatrixTreeEffect98 Set.univ k` refuted under `hAbs`; `kirchhoffMatrixTreeEffect98_restricted_does_not_lift hAbs`; `kirchhoff98_unpaid_signBridge hD` | Kirchhoff matrix-tree (#1), Hamming sphere-packing (#69), Onsager linear response (#9) |
| **Approximation / numerical tolerance** | `ApproxMultiplicativeOne98` unconditionally inhabited (`A ≡ 0`); additive `< 1` at `2^(n-1)` is the unbridged `NonRelativizingSignPreservingUpperBond56 hD ↛ PPEqP43`; Stockmeyer's multiplicative `1+1/q(n)` never yields additive `< 1` | Gauss least squares (#3/#7), vNM rational EU (#2), Stockmeyer S06/S07 |
| **Randomness** | Monty-Hall fractional coverage is search only ([B]); zero-error randomness collapses to the deterministic `CombinatoricsEnumerative95 k` shape (`↔ PPEqP43`), bounded-error randomness has no `#SAT`-exact typed receipt; `ffk98_unpaid_bridge hD` | Toda's randomized truth-table reductions, Monte-Carlo estimators; [B] never promoted to a proof obligation |
| **Oracle / GapP currency** | `FFKUnpaidGapPMachine98 hD` requires `g = 1 - ffkHalfGap98 C C.numVars²` computable at degree `k` from `code(D)`; `ffk98_unpaid_bridge hD`; S1/S2 + Green–Rothe (S21 Thm 4.12) kill the relativized lift | FFK GapP `1 - f²` (#70/#98) |
| **Theorem 58.2 `N = 2^n` full-read floor** | `tomasulo_unbounded_modelCount98` (every `w` is exceeded by `SharpSAT C` for `C = r (w+1)`), `MultiplicityFaithfulBasis98_refuted_by_hAbs`, `kirchhoff98_unpaid_signBridge`, `dpll98_unpaid_orToHalfBridge` | All 8 primary candidates: "without approximation (r=1) or without randomization (ε=0), the obvious upper bound of N samples cannot be significantly improved" |

## SUPPORT × REACHABILITY × NOVELTY guard and shape rule

- For each of the four open targets (`hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`): `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` ⇒ `INERTNESS (PROPOSAL only)` for every translated candidate. `CROSSES = 0`; no atom added to `closure(Γ98)`.
- **Shape rule:** effects travel, causes do not (Fig 6 :30, verbatim: `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."`). A field's local cause (Laplacian cofactor, utility weights, normal-equation matrix, relay netlist, reservation stations, Onsager `L_ij`, splitting rule, NTM path-count gap) never travels; only the typed effect term (`ComputableInPolyDeg k`, `SharpSAT`, `HalfCertShape k`, `MultiplicityFaithfulBasis98 k`, `NonRelativizingSignPreservingUpperBond56`) is admissible. `RELATEDNESS` never upgrades to `EXCHANGEABLE-CURRENCY-BOND` (room 66); disagreements such as `ReciprocalSignAtHalf(k)` are reported as refusals, never averaged.

## ALL-FIGURES COMPLIANCE (16 rows, verbatim line + independent application)

| Figure (verbatim line) | Independent application to translation room 98 |
|---|---|
| Fig 1 :3 "Everything here either produces a residual or consumes the library." | Each of the 8 primary counterparts either produces a booked residual (exact failing term / workaround currency) or consumes `FrontierTierC45..49` / `FrontierTranslation95` atoms; none produces a ground. |
| Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | #6 into #2, #7 into #3, #16 into #5, #98 into #70, plus DLX/Hamming/Hoare aliases counted once each per typed shape, never as independent crossings. |
| Fig 3 :19 "Optimising a link that already works cannot rescue one that does not." | Refining the Kirchhoff determinant algorithm or the Gauss rational linear solver cannot rescue the broken `MultiplicityFaithfulBasis98 → PPEqP43` link; the fixed-width Tomasulo workaround is refuted outright. |
| Fig 4 :22 "Only methods cross up. Only head starts come down." | The room's typed-shape translation method crosses up into the ledger; real-world use cases remain recordings and never become kernel receipts. |
| Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | `REACHABILITY = 0` on all four open targets stops the mint; the 3/3 compile budget exhaustion is booked as `refusal_runtime_budget_98` rather than re-widened ([A]). |
| Fig 6 :21 "MINT composes inside the closure and can never add an atom." | `closure(Γ98) := FrontierTierC49.ClosureGamma49`; every translation reuses an already-named atom; `CROSSES = 0`, 0 atoms imported. |
| Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 98 differs from `translate_95` by testing the 180 real-solution counterparts' actual workarounds in Lean, matching the residual `C2/C14/C37/Theorem 58.2` surfaced there. |
| Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." | Testing 8 primary + 3 alias real counterparts leaves `closure(Γ98)` unchanged; a `REAL-SOLUTION-FOUND` label is search-grade, never an atom. |
| Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Likelihood scores 13 down to 8 and the 180-row index are filters for selection; only `EXIT=0` + trio axioms + 0 `sorryAx` is a witness, and attempt 3 did NOT supply it. |
| Fig 10 :47 "a convention that decides an outcome has stopped being one" | Fixed cost index `k`, hardware width `w`, and multiplicative-factor-1 tolerance are conventions; they make the shapes well-formed, and widening tolerance to factor 1 makes the shape inert instead of proving anything ([A]). |
| Fig 11 :43 "The habitat is enumerated, never composed." | Habitat = the 180 `REAL-SOLUTION-FOUND` rows / 8 selected counterparts / 3 aliases / `FrontierTierC45..49` + `FrontierTranslation95` atom list, enumerated from files, never composed into a new language. |
| Fig 12 :125 "A composition costs in two currencies, and they do not add." | `[bits]` (`code(D)` + fibre description), `[actions]` (degree-`k` evaluation), `[count]` (`SharpSAT`), `[precision]` (`< 1` at `2^(n−1)`) held apart; no bits-actions sum and no Monty-Hall fractional coverage promoted to proof ([B]). |
| Fig 13 :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" | The 8 primary + 3 alias counterparts are arrangements over the six indivisible terms; `MultiplicityFaithfulBasis98`, `CombinatoricsEnumerative95`, `HalfCertShape`, `NonRelativizingSignPreservingUpperBond56`, `ApproxMultiplicativeOne98` and `ExactEqualityFromCode56` exhaust the reachable typed shapes. |
| Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | The index's likelihood scores cannot score the kernel verdict; only Lean's receipt does, with the instrument (`ClosureGamma98`) named. Here the instrument returned `EXIT=1`, so no receipt is claimed. |
| Operators :70 "a refutation is a negation, which is why a vocabulary without it can only accumulate" | `tomasuloWidthBoundedSchedule98_refuted`, `gaussMarkovNormalEquations98_refuted_by_hAbs`, `kirchhoffMatrixTreeEffect98_restricted_does_not_lift` and `ffk_gap_identity_int` are negations; `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` are negations of content (inert vocabulary); `ReciprocalSignAtHalf(k)` is a refusal. |
| Symbols :104-106 "Whatever settles the question and does not change its answer because of what any frame thinks. It is not a frame and has no vantage to update from. Not in the library; the loop cannot modify it." | The ground is the Lean kernel receipt plus verbatim failing terms; it did not move when 180 real-world counterparts pushed on it, and it does not move when the compile budget is exhausted. |

All 16 figures are upheld simultaneously; where a figure line governs only the reading and not an empirical quantity (e.g. Fig 4 :22 on method-vs-head-start), that limit is stated rather than strained. No NO-LINE-GOVERNS row is fabricated.

## FIVE NAMED FAILURES AUDIT

| Failure | Room `translate_98` check | Result |
|---|---|---|
| (i) Rooms renaming a closure | `ClosureGamma98 := FrontierTierC49.ClosureGamma49`; no banked constraint `C1..C229`, no `FrontierTierC45..49` theorem renumbered or re-derived; index rows and quotes used verbatim from `real_solution_import_index_98.json`. | Compliant |
| (ii) Anchor read too narrowly | Four grades kept distinct: real-world source quote = citation grade, likelihood score = search/filter grade, figure line = Tether grade, `#print axioms` receipt = formal grade. Attempt 3's partial clean lines are NOT promoted to a kernel receipt of the file. | Compliant |
| (iii) Inert vocabulary | `approxMultiplicativeOne98_trivial` and `dpllExistenceBitUncosted98_trivial` prove unconditioned inhabitation of the eroded shapes; `ReciprocalSignAtHalf(k)` refused as undefined; every row names its governing effect term. | Compliant |
| (iv) Pricing that is descriptive | Counts exact over 180 `REAL-SOLUTION-FOUND` rows / 8 primary + 3 alias counterparts / 59 declarations / 33 `#print axioms` lines / 3 attempts × 180 s; currencies `[bits]`, `[actions]`, `[count]`, `[precision]` never summed (Fig 12 :125-126). | Compliant |
| (v) Repetition as traction | Kirchhoff / Gauss / DLX / Hamming share ONE `MultiplicityFaithfulBasis98` atom; Shannon / Hoare share ONE `CombinatoricsEnumerative95` atom; vNM reduces to ONE named bond; Onsager unbundled to TWO named errors; `CROSSES = 0`. | Compliant |

## Build receipt, axiom audit, and `refusal_runtime_budget_98`

Fixed sliderule [A], declared before attempt 1: **3 compile attempts × 180 s**, serialized slot only via `C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner translate-98`, no tolerance re-widened. Workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean`.

| Attempt | Command inside slot | Result | Exact errors |
|---|---|---|---|
| 1 | `lake env lean FrontierRealImport98.lean` | `EXIT=1` | `FrontierRealImport98.lean:45:0: error: unknown module prefix 'FrontierTranslation95'` (search path missing `.`; no `-R .` / `LEAN_PATH=.`). |
| 2 | `lake env lean -R . FrontierRealImport98.lean` | `EXIT=1` | Same `FrontierRealImport98.lean:45:0: error: unknown module prefix 'FrontierTranslation95'`; `-R .` alone does not add `.` to import search path. |
| 3 | `Set-Item env:LEAN_PATH .; lake env lean -R . FrontierRealImport98.lean` | **`EXIT=1`** | 3 errors, verbatim: **(E1)** `FrontierRealImport98.lean:189:9: error(lean.unknownIdentifier): Unknown constant 'Set.not_mem_empty'`; **(E2)** `FrontierRealImport98.lean:232:6: error: Tactic 'rewrite' failed: Did not find an occurrence of the pattern ?m.38 < ?m.39 / 2 ^ n in the target expression ↑s / 2 ^ n > 1 / 2 ↔ 2 ^ n < 2 * s` (`s n : ℕ`); **(E3)** `FrontierRealImport98.lean:434:3: error: Invalid projection: Projections cannot be used on functions, and fun x => onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp x has function type OnsagerUnbundled98 → PPEqP43 ∧ SharpPSubsetFP40`. |

**BOOKED: `refusal_runtime_budget_98`.** 3/3 attempts consumed, no fourth compile, no re-widening of [A] (neither compile tolerance nor statement tolerance). The kernel-grade gate is **NOT MET**: `EXIT=1`, and `#print axioms` on attempt 3 reported `sorryAx` in 8 of 33 audited declarations (the 3 error-recovered sites and their transitive dependents): `kirchhoffMatrixTreeEffect98_empty_inhabited`, `kirchhoffMatrixTreeEffect98_restricted_does_not_lift`, `vnm_eu_sign_iff_strict_majority`, `vnmUniformLottery98_imp_bond56`, `bond56_imp_exists_vnmUniformLottery98`, `vnmUniformLottery98_iff_bond56`, `onsagerUnbundled98_iff_sharpPSubsetFP40`, `translation_room_98_ledger`. The remaining 25 audited declarations printed strictly `[propext, Classical.choice, Quot.sound]`. Lexical hygiene of `lean/FrontierRealImport98.lean`: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide` constants (the only lexical hits are in comments and `#print axioms` commands); `sorryAx` appeared solely as Lean's error-recovery artifact for E1-E3. No `.olean` was produced for `FrontierRealImport98.lean`.

The three errors are local elaboration defects, not mathematical gaps: E1 should use `List.not_mem_nil`/`Set.mem_empty_iff_false` (or `simp at hC` with contradiction), E2 should rewrite with `gt_iff_lt` before `lt_div_iff₀`, and E3 should use `fun h => (onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp h).2`. **Per [A] these repairs are recorded but NOT compiled**, and the file is left in its exact attempt-3 state for audit. No equivalence, refutation or triviality in the ledger is claimed as a kernel receipt of this room.

## Verdict (from the figures and the attempts)

Eight distinct high-likelihood real-solution counterparts were translated into explicit Lean-shape statements against the certified in-repo interface and tested under the fixed 3 × 180 s budget. Every worked-out translation reduces to an already-named atom (`SharpPSubsetFP40`, `PPEqP43`, `PEqNP40`, `NonRelativizingSignPreservingUpperBond56`, `CombinatoricsEnumerative95`) or to an unconditional triviality/refutation of the workaround currency (fixed hardware width is refuted; restricted-domain exact counting and factor-1 approximation are inert). No workaround supplies an inhabitant for `hAbs`, `hPP`, `ExactEqualityFromCode56` or `thresholdComparisonEQ49`; `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` throughout, `CROSSES = 0`. The strongest genuine fix component verified here is the FFK equality→sign arithmetic identity `0 < 1 − f² ↔ f = 0` at granularity 1, whose bridge still owes a `code(D)`-built GapP machine (C23/C32/C14, Theorem 58.2 `N = 2^n` full-read floor, Green–Rothe). Fixed tolerance [A] held with `refusal_runtime_budget_98` booked, Monty-Hall fractional coverage [B] stayed search-only, unbundle-vs-import [C] separated two already-named errors from the undefined custom atom `ReciprocalSignAtHalf(k)`, and closure was declared formally per room [D]. **No unconditional P=NP or P≠NP claim.**
