# Translation room `translate_95` — Lean-shape translations and kernel tests of high-likelihood import candidates

MODE: grounded. One new Lean file `lean/FrontierTranslation95.lean`, one new paper `papers/translation_room_95.md`. 0 existing Lean or paper files edited, 0 `git add`/`commit`/`push`, `REMAINING_TASKS.md` untouched, 0 external cslib-frontier import beyond the pinned transitive cone.

```
DECIDES:     Can high-likelihood `TRANSLATABLE-IMPORT-PATH` candidates from
             `papers/generative_bond_library_93.json` be translated into
             explicit Lean-shape statements over the kernel-certified in-repo
             interface and tested in Lean so as to produce any of the four
             uninhabited items? NO crossing: 10 distinct field effect terms
             translate to already-named interface atoms, 1 naive shape is
             unconditionally inhabited (inert vocabulary), 0 new atoms,
             REACHABILITY = 0 on all four open targets.
HOURS:       Fixed sliderule [A]: 3 compile attempts x 180 s wall-clock under
             `lean-build-slot.ps1 -Owner translate-95`, declared before the
             first compile; 3/3 consumed, EXIT=0 on attempt 3, no refusal
             `refusal_runtime_budget_95` booked, no fourth compile.
             Serialized slot only; 0 tolerance widened.
PRIOR CASE:  In-repo `lean/FrontierTierC45.lean`, `FrontierTierC46.lean`,
             `FrontierTierC48.lean`, `FrontierTierC49.lean` (EXIT=0, strictly
             `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`);
             `papers/generative_bond_library_93.json` (339-row pinned
             snapshot in `candidate_likelihood_index_95.json`, later appends
             to 379 rows); `papers/candidate_likelihood_index_95.json`
             (18 `T1-SHORTLIST`, 243 `T2-TESTABLE`, 78 `T3-FILTER`).
ANALOGUE:    Card-catalogue translation desk: actors = candidate bond rows;
             currency = typed effect terms and Lean-shape obligations;
             anchor = kernel `#print axioms` receipt and verbatim failing
             terms. Effects travel, causes do not (Fig 6 :30). Monty-Hall
             fractional coverage is search only ([B]).
LIMIT:       closure(Γ95) = in-repo TierC up to `FrontierTierC49`, declared
             in-file as `ClosureGamma95` and witnessed by `closureGamma95`,
             a formal condition per room ([D]); the universe outside it is
             unclosed and a compound of ∞. `hAbs : ValiantReceiptAbsence36`,
             `PEqNP40 → PPEqP43`, `ExactEqualityFromCode56` and
             `thresholdComparisonEQ49` are NEVER inhabited; no unconditional
             P=NP or P≠NP claim. `SURVIVES-FINITE` is never promoted to proof.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Before-room closure declaration ([D]) and certified interface

`ClosureGamma95 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma95` (no hypothesis, no added axiom). The universe outside `closure(Γ95)` is unclosed and a compound of ∞; no atom is imported. The only Lean import in `lean/FrontierTranslation95.lean` is `import FrontierTierC49` (in-repo), which brings `FrontierTierC48`, `FrontierTierC46`, `FrontierTierC45` and the pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0` transitively.

Interface atoms used as translation targets: `ValiantReceiptAbsence36`, `PEqNP40`, `PPEqP43`, `SharpPSubsetFP40`, `SharpPEqFP43`, `SharpSAT`, `ExactCertShape k`, `HalfCertShape k`, `TieCert`, `tieCert_of_threshold_decider`, `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`, `ExactEqualityDecider k`, `EQMemP48`, `PPSubsetPCeqP48`, `ExactEqualityFromCode56`, `EQOracle48`, `thresholdComparisonEQ49`, `PPSubsetPCeqP48_iff_thresholdComparisonEQ49`, `shape_substitution_half`, `p_vs_NP_conditional45`, `P_subset_PWithOracle`.

Booking-only definitions (NEVER inhabited, `#check`/`Iff.rfl` only): `refusalOpenTargetAbsence95`, `refusalOpenTargetLeg95`, `refusalOpenTargetExactEquality95`, `refusalOpenTargetThreshold95`, `graphTheoryKirchhoff95_unpaid_bridge`, `dataStructuresBagInsertion95_unpaid_bridge`.

## Selection and re-prioritization ([A], [C])

1. At room start `papers/candidate_likelihood_index_95.json` did not exist; the fallback rule selected 10 high-exactness `TRANSLATABLE-IMPORT-PATH` rows across Coding theory, Combinatorics, Mathematical statistics, Category theory, Formal methods, Data structures, Decision science, Accounting, E-Business and Graph theory, plus explicit interface atoms named in the library's slot-8 typed specifications.
2. The 3/3 compile budget was consumed with `EXIT=0` on attempt 3 (3:43:31 PM).
3. `papers/candidate_likelihood_index_95.json` landed immediately afterward (3:43 PM) with 18 `T1-SHORTLIST` rows. Re-prioritization against the index is recorded **without a fourth compile** ([A]): all 18 T1 rows target `hPP`, all 18 have `top_failing_constraint = C2`, and their slot-8 typed shapes reduce to exactly three forms: `NonRelativizingSignPreservingUpperBond56` (14 rows, covered verbatim by `GraphTheoryKirchhoff95`, index rank #1), `∃ k, HalfCertShape k` (3 rows, covered verbatim by `DecisionScienceExpectedUtility95`, index rank #4), and `∃ k, ReciprocalSignAtHalf(k)` (1 row: `MyBond92_Transport_phenomena_02`, an undefined custom atom with no Lean anchor in the certified interface — booked with its exact failing term, not smuggled). No T1 obligation required a new kernel receipt beyond the already-certified file.

## Exact translation ledger — prioritized `T1-SHORTLIST` (18 rows)

All rows use the index's `exact_unpaid_kernel_obligation` verbatim. Shadow column = D3 folklore-oracle shadow FIRST: **S1** `P^A = NP^A, PP^A ≠ P^A` (distinct from BGS 1975 `PP^A = P^A`), **S2** Beigel 1994 `P^{NP} ⊄ PP`, **Green–Rothe** Green 1993 / Rothe 1999 Thm 4.12 `PP^A ⊄ P^{C_=P^A}`. `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` for every row; `CROSSES = 0`.

| # / candidate → field effect term | Typed Lean-shape statement (exact interface term) | Target slot | Exact kernel obligation / failing term | Shadow S1/S2/Green–Rothe | Verdict |
|---|---|---|---|---|---|
| #1 `MyBond92_Graph_theory_02` (13, Kirchhoff's circuit laws) → adjacency/cut/query-topology flow-to-sign | `def GraphTheoryKirchhoff95 (hD : SAT ∈ P encCNF) : Prop := NonRelativizingSignPreservingUpperBond56 hD`; theorem `graphTheoryKirchhoff95_iff_bond56 : GraphTheoryKirchhoff95 hD ↔ NonRelativizingSignPreservingUpperBond56 hD` | `hPP` | `degree-k non-black-box flow-to-sign comparator consuming code(D) with zero sign collisions at 2^(n−1); uninhabited`; booked `graphTheoryKirchhoff95_unpaid_bridge : GraphTheoryKirchhoff95 hD → PPEqP43` (NEVER INHABITED) | S1 kills relativizing sign comparator; S2 and Green–Rothe kill equality-oracle-only comparison | **TRANSLATED / IMPORT-OR-ABSENCE** — exact C46 atom; no new atom, 0 crossings |
| #2 `MyBond92_Surveying_02` (12, Errors and accuracy) → sign-exact residual comparator with kept precision | `NonRelativizingSignPreservingUpperBond56 hD` (slot-8 verbatim; covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k code-level sign-exact residual comparator with TP preserved (C2/C14/C5); uninhabited`; C2 SignExact | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** (Fig 2 :40, five-failures (v)); same interface atom as #1 |
| #3 `MyBond92_VLSI_design_02` (12, Logic gate) → gate-netlist adjacency/cut → sign comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing, non-algebrizing, natural-proofs-evading gate comparator consuming code(D) (C7/C8/C9/C14/C46); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool**; same interface atom as #1 |
| #4 `MyBond92_Decision_science_02` (12, Expected utility) → exact linear aggregation at additive `< 1/2` | `def DecisionScienceExpectedUtility95 (hD) : Prop := ∃ k, HalfCertShape k`; theorem `decisionScienceExpectedUtility95_iff_PPEqP43 : DecisionScienceExpectedUtility95 hD ↔ PPEqP43`; `..._imp_TieCert`; `..._imp_conditional45 (hAbs)` | `hPP` | `degree-k code-level additive-<1/2 exact comparator consuming code(D) with TP at every quotient (HalfCertShape k); uninhabited`; C2, and slot-8's `hD` premise is unused by `HalfCertShape k` ([C]) | S1 kills; S2 and Green–Rothe forbid relativizing construction | **TRANSLATED / IMPORT-OR-ABSENCE** — kernel theorem `↔ PPEqP43`; uninhabited |
| #5 `MyBond92_Computer_engineering_outline_02` (11, Processor design) → non-relativizing gate comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing non-algebrizing gate comparator (C5/C7/C8/C9/C14/C46); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #6 `MyBond92_Corporate_governance_02` (11, Government by algorithm) → code-level algorithmic rule | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing sign-preserving algorithmic rule consuming code(D) (C7/C8/C14); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #7 `MyBond92_Counter_terrorism_02` (11, Designing counterterrorist systems) → sign-preserving relay | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing sign-preserving architecture consuming code(D) (C7/C14/C5); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #8 `MyBond92_Decision_theory_02` (11, Expected utility) → code-level additive-`<1/2` comparator | `NonRelativizingSignPreservingUpperBond56 hD` (slot-8 verbatim; same evidence pool as #4's `HalfCertShape k`) | `hPP` | `degree-k code-level additive-<1/2 comparator consuming code(D) (HalfCertShape k); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #9 `MyBond92_Econometrics_02` (11, Theory) → deterministic additive-`<1/2` comparator | `∃ k, HalfCertShape k` (covered by `DecisionScienceExpectedUtility95`) | `hPP` | `degree-k deterministic additive-<1/2 code-level comparator (C2/C5/C14); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #10 `MyBond92_Mass_transit_02` (11, Comparing modes) → sign-preserving mode comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k code-level sign-preserving mode comparator (C2/C14/C46); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #11 `MyBond92_Statistical_classification_02` (11, Linear classifiers) → exact sign-exact hyperplane | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k exact sign-exact code-level hyperplane (C2/C5/C14); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #12 `MyBond92_Affect_control_theory_02` (11, Control theory (sociology)) → TP-preserving sign comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing TP-preserving sign comparator (C5/C7/C14); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #13 `MyBond92_Complex_systems_02` (11, Complexity and network science) → sign-exact topology comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k code-level sign-exact topology comparator (C2/C5/C14/C31/C40/C46); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #14 `MyBond92_Conceptual_systems_02` (11, Axiomatic system) → sign-exact comparator on `hD` only | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k code-level sign-exact comparator with premise hD only (C5/C10/C14/C37); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #15 `MyBond92_Perceptual_control_theory_02` (11, A hierarchy of control) → TP-preserving sign comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k non-relativizing TP-preserving sign comparator (C5/C7/C14/C94); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #16 `MyBond92_Ranks_02` (11, Rank (type theory)) → sign-preserving order comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k code-level sign-preserving order comparator avoiding C40 anchor cover (C2/C5/C14/C46); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |
| #17 `MyBond92_Transport_phenomena_02` (11, Onsager reciprocal relations) → sign-exact response matrix | `∃ k, ReciprocalSignAtHalf(k)` (slot-8 verbatim; **undefined custom atom**, no Lean anchor in `FrontierTierC45..49`) | `hPP` | `degree-k code-level sign-exact response matrix with TP preserved (Lemma 56.3); uninhabited`; C2; `ReciprocalSignAtHalf` has no kernel type | S1/S2 + Green–Rothe | **REFUSED-UNTRANSLATABLE** — exact failing term = undefined `ReciprocalSignAtHalf(k)`, booked, not smuggled or renamed into an interface atom |
| #18 `MyBond92_Artificial_neural_networks_02` (11, Universal approximation theorem) → sign-preserving layered comparator | `NonRelativizingSignPreservingUpperBond56 hD` (covered by `GraphTheoryKirchhoff95`) | `hPP` | `degree-k exact sign-preserving layered comparator consuming code(D) (C2/C5/C14); uninhabited`; C2 | S1/S2 + Green–Rothe | **BOOKED — duplicate evidence pool** |

T1 count check: 18 rows; 2 directly kernel-translated (#1, #4), 14 duplicate-interface bookings, 1 undefined-atom refusal (#17), 1 additional `HalfCertShape` duplicate (#9). The `C2 SignExact` wall is NOT overcome by any row; `CROSSES = 0`.

## Extended exact translation ledger — 8 further high-exactness candidates (same `EXIT=0` receipt)

| Candidate → field effect term | Typed Lean-shape statement | Target slot | Exact kernel obligation / failing term | Shadow S1/S2/Green–Rothe | Verdict |
|---|---|---|---|---|---|
| `MyBond92_Accounting_02` (Accounting / Auditing) → conserved debit=credit equality detects single-unit perturbation | `def AccountingAuditing95 (hD) : Prop := ExactEqualityFromCode56`; `..._iff_booking95 : ↔ refusalOpenTargetExactEquality95`; `..._imp_CeqPEqP48`; `..._imp_halfCertShape` | `ExactEqualityFromCode56` | `TP-preserving aggregation of exact audit comparisons into thresholdComparisonEQ49 without 2^n EQ queries; uninhabited`; C49 + C40 + C46; `half(8)=128` vs `plus(8)=129` single flipped entry missed | S1/S2 + Green–Rothe (non-relativizing code consumption required) | **TRANSLATED / BOOKED** — exact C48 external atom; no inhabitation |
| `MyBond92_E_Business_02` (E-Business / Revenue model) → transaction-consistency equality effect term | `def EBusinessRevenueModel95 (hD) : Prop := ExactEqualityFromCode56`; theorem `eBusinessRevenueModel95_iff_accountingAuditing95 : EBusinessRevenueModel95 hD ↔ AccountingAuditing95 hD` | `ExactEqualityFromCode56` | `degree-k code-level exact equality decider with TP preserved (C13/C49/C5); uninhabited`; room 60 `2^n` nonmonotone-EQ-query floor | S1/S2 + Green–Rothe | **TRANSLATED / UNBUNDLED ([C])** — two field effect terms, ONE named error |
| `MyBond92_Coding_theory_02` (Coding theory / Hamming bound) → radius-bounded packing → multiplicity-faithful basis | `def CodingTheoryHammingBound95 (k) := ∃ (β) (encβ) (F) (countβ), ComputableInPolyDeg k F encCNF encβ ∧ ComputableInPolyDeg k countβ encβ encNat ∧ ∀ C, countβ (F C) = SharpSAT C` | `hAbs` | `(∃ k, CodingTheoryHammingBound95 k) ↔ SharpPSubsetFP40`; theorem `codingTheoryHammingBound95_refuted_by_hAbs (hAbs) (k) : ¬ CodingTheoryHammingBound95 k`; failing term = uniform countable invariant basis at granularity 1 with TP preserved (C4/C8/C9/C64) | S1/S2; NOT a published theorem | **TRANSLATED / REFUTED UNDER `hAbs`** — imports onto `SharpPSubsetFP40`, no new atom |
| `MyBond92_Combinatorics__outline_01` (Combinatorics / Enumerative combinatorics) → uniform poly-action integral circuit-to-fibre decomposition at `< 1` around `2^(n−1)` | `def CombinatoricsEnumerative95 (k) := ∃ D : CNF ℕ × ℕ → Bool, ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧ ∀ C q, D (C,q)=true ↔ q ≤ SharpSAT C`; `..._iff_PPEqP43`; `..._imp_thresholdComparisonEQ49` | `hPP`, `thresholdComparisonEQ49` | `(∃ k, CombinatoricsEnumerative95 k) ↔ PPEqP43`; missing `TieCert` component is supplied by `tieCert_of_threshold_decider`; C1/C2/C4/C7 unpaid | S1/S2 + Green–Rothe | **TRANSLATED / IMPORT-OR-ABSENCE** — exact threshold component of `HalfCertShape k`, uninhabited |
| `MyBond92_Mathematical_statistics_01` (Mathematical statistics / Probability distributions) → integral circuit-to-fibre partition at `< 1` | `def MathematicalStatisticsFibrePartition95 (k) := ExactEqualityDecider k`; `..._iff_EQMemP48`; `..._imp_PPEqP43 (hBridge)` | `ExactEqualityFromCode56` / `hPP` | `ExactEqualityDecider k` = ∃ E, `ComputableInPolyDeg k E (encProd encCNF encCNF) encBool ∧ ∀ C C', E(C,C')=true ↔ SharpSAT C = SharpSAT C'`; C1/C2/C7 unpaid | S1/S2 + Green–Rothe (tie decidable, order not) | **TRANSLATED / IMPORT-OR-ABSENCE** — exact C48 atom |
| `MyBond92_Formal_methods__Formal_verification_01` (Formal methods / Specification) → typed circuit transform preserving exact `#SAT`, additive `< 1` sign, non-authoring checker | `def FormalMethodsSpecification95 (k) := HalfCertShape k`; `..._iff_PPEqP43`; `..._imp_TieCert`; `..._imp_conditional45 (hAbs)` | `hPP` | `HalfCertShape k`; "non-authoring checker" is a Fig 10 :43-44 convention-level guard, not a second kernel atom ([C] unbundle) | S1/S2 + Green–Rothe | **TRANSLATED / IMPORT-OR-ABSENCE** — definitionally `HalfCertShape k` |
| `MyBond92_Data_structures_01` (Data structures / Examples) → non-collapsing circuit-to-bag-container encoding | `def DataStructuresBagInsertion95 (hD) := CountLevelNegation67 hD`; booked `dataStructuresBagInsertion95_unpaid_bridge : DataStructuresBagInsertion95 hD → PPEqP43` | typed atom `(iii)` | `CountLevelNegation67 hD` = ∃ shift k, `ComputableInPolyDeg k shift encCNF encCNF ∧ ∀ C, SharpSAT (shift C) = SharpSAT C + 1`; C3/C13 set/hash quotient, C1/C2/C7 unpaid | S1/S2 | **TRANSLATED / BOOKED** — exact C46 room-67 atom; bridge NEVER INHABITED |
| `MyBond92_Category_theory_01` (Category theory / Universal constructions, limits, colimits) → concrete poly-action circuit endofunctor preserving exact `#SAT` | `def CategoryTheoryEndofunctor95 (hD) := ∃ (F) (k), ComputableInPolyDeg k F encCNF encCNF ∧ ∀ C, SharpSAT (F C) = SharpSAT C`; theorem `categoryTheoryEndofunctor95_trivial (hD)`; `categoryTheoryNaive_inhabited_while_countShape_refuted (hAbs) (hD) (k)` | typed atom `(iii)` | Naive shape UNCONDITIONALLY INHABITED by identity (`F = id`); faithful count-recovery companion `ExactCertShape k` refuted by `hAbs`; P4/P9 fail, C1/C2/C7 unpaid | S1/S2 | **REFUSED-INERT (INERT VOCABULARY)** — raw effect term has 0 kernel content |

## SUPPORT × REACHABILITY × NOVELTY guard and shape rule

- For each of the four open targets (`hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49`): `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` ⇒ `INERTNESS (PROPOSAL only)` for every translated candidate. `CROSSES = 0`; no atom added to `closure(Γ95)`.
- **Shape rule:** effects travel, causes do not (Fig 6 :30: "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."). A field's local cause (packing radius, expected utility, audit materiality, revenue scalar, Hamming alphabet, category object) never travels; only the typed effect term (cost-indexed `ComputableInPolyDeg` / `SharpSAT` / `HalfCertShape` / `ExactEqualityDecider`) is admissible. `RELATEDNESS` (shared cell/family or shared `C2` failure) never upgrades to `EXCHANGEABLE-CURRENCY-BOND` (room 66). Disagreement between a field's stated typed shape and its unpaid obligation is reported, never averaged (e.g. #17's `ReciprocalSignAtHalf(k)`).

## ALL-FIGURES COMPLIANCE (16 rows, verbatim line + independent application)

| Figure (verbatim line) | Independent application to translation room 95 |
|---|---|
| Fig 1 :3 "Everything here either produces a residual or consumes the library." | Each of the 10 translated candidates either produces a residual (exact failing term booked) or consumes `FrontierTierC45..49` atoms; none produces a ground. |
| Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The 14 `T1-SHORTLIST` rows with slot-8 `NonRelativizingSignPreservingUpperBond56` and the 3 `HalfCertShape` rows are one evidence pool each, counted as ONE kernel witness per typed shape, never 18 independent crossings. |
| Fig 3 :19 "Optimising a link that already works cannot rescue one that does not." | Refining Surveying's residual wording or VLSI's gate vocabulary cannot rescue the broken link from `NonRelativizingSignPreservingUpperBond56` to `PPEqP43` (booked `graphTheoryKirchhoff95_unpaid_bridge`). |
| Fig 4 :22 "Only methods cross up. Only head starts come down." | The reusable translation method crosses up into the ledger; a candidate's local Wikipedia use case is a recording and never a kernel receipt. |
| Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | `REACHABILITY = 0` stops the mint for all four open targets; the room books exact failing obligations rather than widening the tolerance ([A]). |
| Fig 6 :21 "MINT composes inside the closure and can never add an atom." | `closure(Γ95) := FrontierTierC49.ClosureGamma49`; every translation reuses an already-named atom; `CROSSES = 0`, 0 atoms imported. |
| Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 95 differs from `tierc_49` by turning field candidate rows into kernel-tested Lean-shape statements; a same-closure restatement would be motion, not progress. |
| Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." | Translating 18 `T1-SHORTLIST` rows plus 8 extended rows leaves `closure(Γ95)` unchanged; a `TRANSLATABLE-IMPORT-PATH` label is search-grade, never an atom. |
| Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The S1..S7 likelihood index (max 14, T1 ≥ 11) and D2 finite ground are filters for the budget; only `EXIT=0` + `#print axioms` trio + 0 `sorryAx` is a witness, and it witnesses only the translations, not the open targets. |
| Fig 10 :47 "a convention that decides an outcome has stopped being one" | Formal methods' "non-authoring checker" and the fixed cost index `k` are conventions; they make the statement well-formed but cannot decide `PPEqP43`, and no tolerance is re-widened ([A]). |
| Fig 11 :43 "The habitat is enumerated, never composed." | The habitat = the 339-row pinned TIP snapshot / 18 T1 rows / 10 translated candidates / `FrontierTierC45..49` atom list, enumerated from files, never composed into a new language. |
| Fig 12 :125 "A composition costs in two currencies, and they do not add." | `[bits]` (code(D) + fibre description), `[actions]` (degree-`k` evaluation), `[count]` (`SharpSAT`), `[precision]` (`< 1` at `2^(n−1)`) held apart; no bits-actions sum and no Monty-Hall fractional coverage promoted to proof ([B]). |
| Fig 13 :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" | The 26 candidate rows are arrangements over the six indivisible terms; `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape`, `ExactEqualityDecider`, `CountLevelNegation67` exhaust the reachable typed shapes here. |
| Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | The likelihood index (produced by the candidate scorer) cannot score the kernel verdict; only Lean's kernel receipt does, with the instrument (`ClosureGamma95`) named. |
| Operators :70 "a refutation is a negation, which is why a vocabulary without it can only accumulate" | `codingTheoryHammingBound95_refuted_by_hAbs` and `exactCertShape95_refuted_by_hAbs` are negations entered under `hAbs`; `categoryTheoryEndofunctor95_trivial` is a negation of content (inert vocabulary); #17 is a refusal, not an accumulation. |
| Symbols :104-106 "Whatever settles the question and does not change its answer because of what any frame thinks. It is not a frame and has no vantage to update from. Not in the library; the loop cannot modify it." | The ground is the Lean kernel receipt (`EXIT=0`, trio axioms, 0 `sorryAx`) plus the verbatim failing terms from the candidate files; it does not move when a field pushes on it. |

All 16 figures are upheld simultaneously; where a figure line governs only the reading and not an empirical quantity (e.g. Fig 4 :22 on method-vs-head-start), that limit is stated rather than strained. No NO-LINE-GOVERNS row is fabricated.

## FIVE NAMED FAILURES AUDIT

| Failure | Room `translate_95` check | Result |
|---|---|---|
| (i) Rooms renaming a closure | `ClosureGamma95 := FrontierTierC49.ClosureGamma49`; no banked constraint `C1..C229`, no `FrontierTierC45..49` theorem renumbered or re-derived; T1-SHORTLIST from `candidate_likelihood_index_95.json` used verbatim. | Compliant |
| (ii) Anchor read too narrowly | Four grades kept distinct: Wikipedia use case = citation grade, likelihood index S1..S7 = search/filter grade, figure line = Tether grade, `#print axioms` receipt = formal grade. No world source or index score treated as a kernel receipt. | Compliant |
| (iii) Inert vocabulary | `CategoryTheoryEndofunctor95 hD` is proved unconditionally inhabited by identity (`categoryTheoryEndofunctor95_trivial`), separating it from `ExactCertShape k` refuted under `hAbs`; #17 `ReciprocalSignAtHalf(k)` refused as undefined. Every row names its governing effect term. | Compliant |
| (iv) Pricing that is descriptive | Counts exact over the pinned 339-row snapshot / 18 T1 rows / 30 theorems / 30 `#print axioms` lines / 3 attempts × 180 s; currencies `[bits]`, `[actions]`, `[count]`, `[precision]` never summed (Fig 12 :125-126). | Compliant |
| (v) Repetition as traction | 14 `NonRelativizingSignPreservingUpperBond56` T1 rows and 3 `HalfCertShape` rows booked as TWO evidence pools, not 17 independent crossings; duplicate `ExactEqualityFromCode56` rows (Accounting / E-Business) proved equivalent by `Iff.rfl`. `CROSSES = 0`. | Compliant |

## Build receipt, axiom audit, surviving vs failing terms

Command (serialized slot, fixed 3 × 180 s declared before attempt 1, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner translate-95 -Command
  'cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierTranslation95.lean -o FrontierTranslation95.olean'
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 7 errors: `.of_enc_eq` equality direction in `codingTheoryHammingBound95_imp_exists_exactCertShape`; existential vs fixed-cost argument in `codingTheoryHammingBound95_iff_sharpPSubsetFP40`; implicit `{α}` instantiation in `combinatoricsEnumerative95_imp_PPEqP43`; four ledger theorem-name-as-Prop parses. |
| 2 | `EXIT=1` | 5 errors: residual implicit `{α}` instantiation in `combinatoricsEnumerative95_imp_PPEqP43`; four ledger conjuncts still passing `Iff` proof terms where `Prop` types were required. |
| 3 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierTranslation95.olean` = 108,896 bytes, `lean/FrontierTranslation95.lean` = 23,145 bytes. |

- **Kernel receipt:** `EXIT=0` on attempt 3; 30 theorems, 30 `#print axioms` lines, every one strictly `[propext, Classical.choice, Quot.sound]`, **0 `sorryAx`**, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide` in code (the only lexical hits for those words are in the header comment prohibiting them). No child-`lean` orphan, no timeout; 3/3 budget consumed, no fourth compile ([A]); `refusal_runtime_budget_95` NOT booked because attempt 3 passed.
- **Surviving candidates (kernel-certified translations, all uninhabited or conditional):** `MyBond92_Graph_theory_02` (#1 T1), `MyBond92_Decision_science_02` (#4 T1), `MyBond92_Accounting_02`, `MyBond92_E_Business_02`, `MyBond92_Coding_theory_02`, `MyBond92_Combinatorics__outline_01`, `MyBond92_Mathematical_statistics_01`, `MyBond92_Formal_methods__Formal_verification_01`, `MyBond92_Data_structures_01`, `MyBond92_Category_theory_01` (as inert-vocabulary proof). Every surviving translation is a proved equivalence, conditional implication, refutation under `hAbs`, or triviality over an already-named atom; **0 new atoms, 0 crossings**.
- **Exact failing terms (booked, never smuggled):** (a) `NonRelativizingSignPreservingUpperBond56 hD → PPEqP43` (`graphTheoryKirchhoff95_unpaid_bridge`, C2 SignExact + zero sign collisions at `2^(n−1)`); (b) `CountLevelNegation67 hD → PPEqP43` (`dataStructuresBagInsertion95_unpaid_bridge`, C3/C13 set/hash quotient); (c) `∃ k, ReciprocalSignAtHalf(k)` (`MyBond92_Transport_phenomena_02`, undefined custom atom, Lemma 56.3 TP unpaid); (d) `ExactEqualityFromCode56` and `thresholdComparisonEQ49` (C49 + C40 + C46, room 60 `2^n` EQ-query floor, Green–Rothe relativized separation); (e) `hAbs : ValiantReceiptAbsence36` refuting `CodingTheoryHammingBound95 k` and `ExactCertShape k` at every fixed cost `k`; (f) naive `CategoryTheoryEndofunctor95 hD` inhabited by identity, so it cannot substitute for `ExactCertShape k`.

## Verdict (from the figures and the kernel)

Ten distinct field effect terms were translated into explicit Lean-shape statements and kernel-tested in `lean/FrontierTranslation95.lean` with `EXIT=0`, trio-only axioms and 0 `sorryAx`. All 18 `T1-SHORTLIST` candidates map to already-named interface atoms (14 to `NonRelativizingSignPreservingUpperBond56`, 3 to `∃ k, HalfCertShape k`, 1 to an undefined custom atom refused), so no T1 candidate supplies a new atom or discharges `hAbs`, `hPP`, `ExactEqualityFromCode56` or `thresholdComparisonEQ49`. Two independent moves ([C]) were applied throughout: unbundle duplicate field vocabularies into one named kernel atom, and import-or-absence against `FrontierTierC45..49`. Fixed tolerance [A] held at 3 × 180 s with 0 re-widening; Monty-Hall fractional coverage [B] remained search-only; closure declared formally per room [D], with the outside universe unasserted. **No P=NP or P≠NP claim; `CROSSES = 0`.**
