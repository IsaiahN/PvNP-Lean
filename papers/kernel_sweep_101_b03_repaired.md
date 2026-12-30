# ROOM `tierc_106` — b03 REPAIR (FRESH BUDGET AFTER `refusal_runtime_budget_101_b03`)

```
DECIDES:     Does the recorded one-token repair at line 494 of
             lean/FrontierKernelSweep101_b03.lean — copied to disjoint
             lean/FrontierKernelSweep101_b03_repaired.lean, replacing
             (hDsign C q) with (hclosed C q) inside
             EchelonBaseStockFractile101_imp_hPP with no theorem statement,
             assumption or new atom changed — yield a kernel-grade receipt
             toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             YES — EXIT=0 on attempt 1/3 (12.9 s); 56/56 `#print axioms`
             lines strictly within [propext, Classical.choice, Quot.sound],
             0 `sorryAx`, 0 errors, 0 warnings. Verdicts unchanged from b03:
             7 REDUCED-TO-NAMED-ATOM (6/6 currency-preserving substantive),
             2 NEW-ATOM-CANDIDATE, 41 UNCONDITIONALLY-INHABITED;
             REACHABILITY(hAbs, hPP) = 0, CROSSES = 0. No 4th compile
             charged to the previous room's budget.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per repaired file under
             lean-build-slot.ps1 -Mode Run -Owner tierc-106; no re-widening
             of the previous room's budget
             [refusal_runtime_budget_101_b03]. Consumed 1/3 (12.9 s,
             EXIT=0); no refusal booked in this room.
PRIOR CASE:  papers/kernel_sweep_101_b03.md (b03 refusal booked on
             attempt 3/3 EXIT=1; exact one-token repair ledger at :74 and
             :140), papers/kernel_sweep_101_b01_repaired.md (fresh-room
             single mechanical repair, EXIT=0, 74/74 trio-only),
             papers/kernel_sweep_101_b02.md (b02 EXIT=0, shared helper
             library lean/FrontierKernelSweep101_b02.lean),
             papers/recheck_26_102.md (anti-alias rule),
             papers/translation_room_95.md :148 (known-good build command).
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = the 50
             field-native mechanisms of b03 (2PL conflict-equivalent serial
             rank; FPS squared-pendulum period threshold; retrograde
             win/draw/loss + proof-number surplus; DLX exact-cover 0/1
             matrix enumeration; Scott-domain least fixed point; Clark-Scarf
             critical fractile; Fitch intersection/union parsimony; DPLL
             split-trace code; conserved double-entry debit=credit ledger;
             closed-form rational scalars); currency = exact
             integer/rational/order; anchor = `#print axioms`. The single
             identifier repair selects the already-in-scope closed-interval
             hypothesis hclosed : ∀ C q, D (C,q)=true ↔ 0 ≤ stockSurplus
             (C,q) instead of the fractile identity hDsign : ∀ C,
             echelonFractile C = b/(b+h'). Effects travel, causes do not.
LIMIT:       ClosureGamma101b03 := FrontierTierC49.ClosureGamma49, witnessed
             by closureGamma101b03 (trio-only). Declared as a formal
             condition per room ([D]); the universe outside it is unclosed
             and a compound of ∞. `hAbs` and `hPP` are never inhabited and
             never used as hypotheses of a proved bridge; no unconditional
             P=NP or P≠NP claim.
```

**Verbatim between-room questions (include verbatim in your papers):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact repair ledger from `refusal_runtime_budget_101_b03`

Source `papers/kernel_sweep_101_b03.md` :74 and :140 record the sole remaining error of attempt 3/3 (`EXIT=1`) in room `tierc_102`:

```
FrontierKernelSweep101_b03.lean:494:57: Function expected at hDsign C
but this term has type echelonFractile C = b / (b + h')
```

The 8 destructured conjuncts of `EchelonBaseStockFractile101 (k)` bind `hDdeg` to `ComputableInPolyDeg k D …`, `hDsign` to `∀ C, echelonFractile C = b / (b + h')`, `hclosed` to `∀ C q, D (C,q) = true ↔ 0 ≤ stockSurplus (C,q)`, and `hsign` to `∀ C q, 0 ≤ stockSurplus (C,q) ↔ q ≤ SharpSAT C`. `thresholdDecider101_imp_hPP` (imported from `lean/FrontierKernelSweep101_b02.lean` :118–122) requires `∀ C q, D (C,q) = true ↔ q ≤ SharpSAT C`, hence `(hclosed C q).trans (hsign C q)`.

Copied verbatim `lean/FrontierKernelSweep101_b03.lean` (756 lines, 37,378 bytes) to disjoint `lean/FrontierKernelSweep101_b03_repaired.lean` (756 lines, 37,379 bytes). Full line-by-line comparison against the source finds **exactly one differing line, line 494**, and exactly one identifier token changed:

```lean
-  exact thresholdDecider101_imp_hPP D hDdeg (fun C q => (hDsign C q).trans (hsign C q))
+  exact thresholdDecider101_imp_hPP D hDdeg (fun C q => (hclosed C q).trans (hsign C q))
```

Equivalently, the recorded repair `(hDsign C q)` → `(hclosed C q)` (the closed-interval hypothesis already in scope). No theorem statement, no assumption, no candidate `def`, no helper, no new atom, no import, no `ClosureGamma101b03` change. Sole in-repo import remains `FrontierKernelSweep101_b02` (transitively `FrontierTranslation95`); namespace `FrontierKernelSweep101_b03` preserved so all 56 `#print axioms` names are unchanged. [C] unbundle-vs-import stay distinct moves: this room neither unbundles a compound residue nor imports an atom; it applies one recorded local name repair in a fresh budget.

## Exact compile receipt and axiom audit (fixed budget 3 × 180 s, `-Owner tierc-106`)

Command (workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-106 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b03_repaired.lean -o FrontierKernelSweep101_b03_repaired.olean"
```

| Attempt | Result | Wall clock | Notes |
|---|---|---:|---|
| 1 | **`EXIT=0`** | 12.9 s | 0 errors, 0 warnings, 0 `sorryAx`; `BUILD-END owner=tierc-106 EXIT=0`; slot released. Budget used 1/3 × 180 s; no tolerance widened ([A]); no refusal booked. |

Artifacts: `lean/FrontierKernelSweep101_b03_repaired.lean` = 37,379 bytes; `lean/FrontierKernelSweep101_b03_repaired.olean` = 375,784 bytes.

Axiom audit (attempt 1, **56/56** `#print axioms` lines): **56/56 strictly within `[propext, Classical.choice, Quot.sound]`** — **25/56** exactly `[propext, Classical.choice, Quot.sound]`, **2/56** `[propext]` (`BioecologicalNestingDepth101_inhabited`, `LerchsGrossmannClosureValue101_inhabited`), **29/56** "does not depend on any axioms" (empty set, strict subset of the approved trio). **0 `sorryAx`**, **0 `error:`**, **0 `warning:`**. In particular `EchelonBaseStockFractile101_imp_hPP` now prints `[propext, Classical.choice, Quot.sound]` instead of `[propext, sorryAx, Classical.choice, Quot.sound]`. Source scan: **0 `sorryAx` constants**, **0 `sorry`/`admit`/`axiom`/`native_decide` declarations or constants in code** (the only forbidden-word match in the file is the prose "admit a canonical" in a doc comment at line 86). **KERNEL GRADE MET.**

## Anti-alias compliance (`papers/recheck_26_102.md`)

All 50 candidate `def ...101` statements are field-native, authored from their real counterpart's own mechanism. **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, `AccountingAuditing95`, or `SAT in P`. Reduction theorems are separate. `hAbs` and `hPP` are never inhabited and never used as hypotheses of a proved bridge.

## Verdict counts and face ledger (50 candidates; 6 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 7 | 6 |
| `UNCONDITIONALLY-INHABITED` | 41 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 2 | 0 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 8, `both` = 0, `neither` = 41. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (¬hAbs) or Theorem 58.2 floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48` (conditional hPP-facing); `neither` = own-currency finite triviality. Every `hPP` reduction to `PPEqP43` also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here). **6/6 currency-preserving candidates are substantive** (5 reductions + 1 reduction with a second `EQMemP48` corollary); with the line-494 repair `EchelonBaseStockFractile101_imp_hPP` is now kernel-receipted trio-only. Per-row `currency`, `constraint_signature`, and `escape_circumstance` are recorded verbatim in `papers/kernel_sweep_101_b03.json` and reproduced below.

### Full 50-candidate verdict table (`papers/kernel_sweep_101_b03.json`, rows 1–50)

| # | Candidate | Field-native Lean statement | Verdict | faces_touched | currency_preserving | currency | constraint_signature | escape_circumstance | target_atom_or_failing_term |
|---:|---|---|---|---|---|---|---|---|---|
| 1 | MyBond92_Counter_offensive_02 | CounterOffensiveNarrativeIndex101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite case cardinality | C1,C2,C14 | Own-currency exact case count: no code-level transform from a CNF to a historical counterattack fiber; C14 unpaid, so it escapes needing either hAbs or hPP. | C14 CodeLevelNonBlackBox |
| 2 | MyBond92_Data_modeling_02 | EntityRelationshipSchemaMap101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite schema cardinality | C1,C3,C13,C14 | Own-currency diagrammatic cardinality: collapses assignment multiplicity (C3/C13), so it escapes needing the count-level sign of hAbs or the half-cert of hPP. | C1 SignExact; C3/C13 multiplicity collapse; C14 |
| 3 | MyBond92_Database_management_02 | TwoPhaseLockSerialRank101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact conflict-equivalent 2PL serial rank / uniform CNF | C1,C2,C3,C7,C9,C14 | The 2PL serializability hypothesis itself pays C14 on a uniform CNF domain and preserves exact order rather than recovering the #SAT count, so it escapes needing hAbs (no count recovery / no C58.2 floor violation) and escapes assuming hPP (hPP is the conclusion, not a hypothesis). | PPEqP43 -> hPP; EQMemP48; exact conflict-equivalent serial order (C1 SignExact, C14 paid by hypothesis) |
| 4 | MyBond92_Dissemination_02 | OneWayDisseminationReach101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite rational reach | C1,C2,C14 | One-way probabilistic reception framing explicitly excludes feedback and exact additive sign; C14 unpaid, escapes both faces. | C1 SignExact (probabilistic); C14 |
| 5 | MyBond92_Distance_education_02 | PacedCohortSchedule101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite schedule cardinality | C1,C2,C14 | Administrative pacing product on finite cohorts, no code-level CNF fiber; escapes both faces. | C14 CodeLevelNonBlackBox |
| 6 | MyBond92_Earthquake_engineering_02 | FrictionPendulumThreshold101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact rational pendulum-period threshold / uniform CNF | C1,C2,C3,C7,C9,C14 | The squared-period inequality is an exact rational threshold with preset fail-safe beta, so it pays C1 without additive <1 at 2^(n-1); it escapes hAbs because only the threshold order q <= SharpSAT C is used (no count recovery), and escapes assuming hPP because hPP is the proved conclusion. | PPEqP43 -> hPP via exact pendulum squared-period threshold decider; C1 SignExact paid by rational closed form |
| 7 | MyBond92_Ecological_systems_theory_02 | BioecologicalNestingDepth101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite nested-cardinality sum | C1,C2,C14 | Contextual taxonomy on nested finite lists; no CNF transform, escapes both faces. | C14 CodeLevelNonBlackBox |
| 8 | MyBond92_Engineering_geology_02 | GeohazardInventoryCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite inventory cardinality | C1,C2,C14 | Site-specific hazard checklist; C14 unpaid, escapes both faces. | C14 CodeLevelNonBlackBox |
| 9 | MyBond92_Entrepreneurship_02 | KnightUncertaintyGap101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational gap | C1,C2,C14 | Explicitly uninsurable non-quantifiable uncertainty; no exact code-level sign, escapes both faces. | C1 SignExact (unmeasurable uncertainty); C14 |
| 10 | MyBond92_Experimental_economics_02 | DoubleAuctionConvergenceSpread101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational price spread | C1,C2,C3,C14 | Empirical approximate convergence with induced values; C1/C3 fail, [B] search coverage is not a proof obligation, escapes both faces. | C1 SignExact (approximate empirical); C3; [B] search only |
| 11 | MyBond92_Family_systems_theory_02 | PartsUnblendingCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite part count | C1,C2,C14 | Clinical construct with no exact code-level sign, escapes both faces. | C14 CodeLevelNonBlackBox |
| 12 | MyBond92_Financial_econometrics_02 | VaRQuantileLoss101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational tail-quantile weight | C1,C2,C3,C5,C14 | Fixed confidence alpha on an estimated loss distribution; VaR fails subadditivity (C5), Monte-Carlo/probabilistic currency, escapes both faces. | C1 SignExact (estimated quantile); C5 subadditivity; C14 |
| 13 | MyBond92_Financial_economics_02 | BlackScholesHedgeResidual101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational residual under idealized model | C1,C4,C14 | Continuous-trading idealized lognormal model; C4 UniformCircuitDomain fails, escapes both faces. | C1 SignExact (continuous model); C4; C14 |
| 14 | MyBond92_General_systems_theory_02 | GeneralSystemBoundaryCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite boundary count | C1,C2,C14 | Cross-disciplinary vocabulary with no single constructive theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 15 | MyBond92_Geotechnical_engineering_02 | ObservationalTriggerTable101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite trigger-table cardinality | C1,C2,C14 | Empirical monitoring with pre-committed contingency triggers and declared tolerances; C14 unpaid, escapes both faces. | C1 SignExact (empirical triggers); C14 |
| 16 | MyBond92_Highway_engineering_02 | HighwaySightDistanceMargin101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational safety margin | C1,C2,C14 | Empirical accident-rate tolerances; no exact code-level sign, escapes both faces. | C1 SignExact (empirical tolerances); C14 |
| 17 | MyBond92_Indexer_02 | TrackerPeerSampleCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite peer-list cardinality | C1,C3,C13,C14 | Random peer sampling with OR/existence piece currency (C3/C13 collapse); escapes both faces. | C1 SignExact (random OR/existence); C3/C13; C14 |
| 18 | MyBond92_Industrial_and_labor_relations_02 | IndustrialRelationsFrameCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite frame count | C1,C2,C14 | Interpretive frameworks with no exact constructive theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 19 | MyBond92_Infrastructure_02 | SustainableInfrastructureCriteria101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite criteria cardinality | C1,C2,C14 | Multi-criteria policy impacts unpriced; no exact count/half sign, escapes both faces. | C1 SignExact (multi-criteria); C14 |
| 20 | MyBond92_Instructional_design_02 | BloomTaxonomyLevel101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite ordinal level | C1,C2,C14 | Ordinal qualitative rubric rather than a counting algorithm; escapes both faces. | C1 SignExact (ordinal rubric); C14 |
| 21 | MyBond92_Instructional_simulation_02 | VirtualWorldScenarioCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite scenario cardinality | C1,C2,C14 | Approximate pedagogical fidelity, no exact code-level sign; escapes both faces. | C1 SignExact (approximate fidelity); C14 |
| 22 | MyBond92_JEL_classification_codes_in_searching_fo_02 | JELCodeShelf101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite code cardinality | C1,C3,C13,C14 | Subject-code classification abstracts away paper content (C3/C13); escapes both faces. | C1 SignExact (subject code); C3/C13; C14 |
| 23 | MyBond92_Knowledge_engineering_02 | ClosedWorldAtomicQueryCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite atomic-query cardinality | C1,C5,C37,C14 | Nonmonotonic default / proof failure is not code(D) sign (C14), C5/C37 nonmonotonicity; escapes both faces. | C1 SignExact (nonmonotonic CWA); C5/C37; C14 |
| 24 | MyBond92_Logic_in_computer_science_01 | DpllCanonicalTrace101 (k : ℕ) | NEW-ATOM-CANDIDATE | hPP | false | exact canonical DPLL split-trace scalar / uniform CNF | C1,C2,C3,C7,C9,C14,C58.2 | DPLL split-trace injectivity is stated as a field-native canonical scalar invariant: it neither reduces to HalfCertShape/ExactEqualityDecider nor is provable/refutable in closure(Gamma101) (unpaid reverse). It escapes hAbs because injectivity on #SAT equality needs no count recovery, and escapes assuming hPP because only EQMemP48 is derived. | EQMemP48 (conditional hPP-facing); reverse DpllCanonicalTrace101_unpaid_reverse unpaid; not reducible to any named atom |
| 25 | MyBond92_Mathematical_biology_02 | TuringDiffusionGrowthRate101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational dispersion growth rate | C1,C4,C14 | Continuous PDE stability threshold with random symmetry-breaking trigger; C4 fails, escapes both faces. | C1 SignExact (continuous PDE); C4; C14 |
| 26 | MyBond92_Mathematical_game_02 | RetrogradeGameValueSign101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact ternary win/draw/loss sign plus integral proof-number surplus / uniform CNF | C1,C2,C3,C7,C9,C14 | The ternary game-value bound and exact proof-number surplus supply C1 SignExact on a uniform CNF domain while deciding only q <= SharpSAT C; it escapes hAbs (no count recovery) and escapes assuming hPP (hPP is the conclusion). | PPEqP43 -> hPP via ternary retrograde game-value / proof-number sign decider |
| 27 | MyBond92_Mathematical_puzzle_02 | AlgorithmXExactCoverCount101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hAbs | false | exact DLX exact-cover enumeration count / uniform CNF | C1,C2,C3,C14,C58.2 | DLX exact-cover enumeration on the encoded 0/1 matrix recovers the exact #SAT integer count, so it needs neither hAbs nor hPP as a hypothesis (it implies ¬hAbs outright). Escaping hPP requires no threshold/half-cert: exact count recovery is strictly stronger than order. | SharpPSubsetFP40 (¬hAbs) at every k; hAbs refutes AlgorithmXExactCoverCount101 k; C58.2 full-read floor |
| 28 | MyBond92_Microeconomics_02 | NashBestResponseSimplexMass101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite support cardinality | C1,C3,C13,C14 | Existence/OR currency via Kakutani/Brouwer collapses multiplicity (C3/C13); escapes both faces. | C1 SignExact (OR/existence); C3/C13; C14 |
| 29 | MyBond92_Mining_engineering_02 | LerchsGrossmannClosureValue101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite block-weight sum | C1,C3,C13,C14 | Optimization/OR currency collapses assignment multiplicity (C3/C13); C14 unpaid, escapes both faces. | C1 SignExact (optimization/OR); C3/C13; C14 |
| 30 | MyBond92_New_Cybernetics_02 | ParticipantObserverReflexivity101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite observer order | C1,C2,C14 | Reflexive epistemological stance with no exact constructive theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 31 | MyBond92_Program_semantics_01 | DenotationalLeastFixedPointRank101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact denotational lfp integer rank / uniform CNF | C1,C2,C3,C7,C9,C13,C14 | The Scott-domain least-fixed-point stabilization hypothesis pays C14 on uniform CNF and preserves exact integer order without recovering #SAT, so it escapes hAbs (no count recovery) and escapes assuming hPP (hPP is derived). | PPEqP43 -> hPP; EQMemP48; exact least-fixed-point denotation order |
| 32 | MyBond92_Public_policy_by_country_02 | NationalCompetitionPolicyCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite instrument count | C1,C2,C14 | Jurisdiction-specific policy portfolio, no exact count/half sign; escapes both faces. | C14 CodeLevelNonBlackBox |
| 33 | MyBond92_Quantum_information_01 | ShorSyndromeWeight101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite syndrome weight | C1,C4,C14 | Discretized syndrome under physical noise assumptions; C4 UniformCircuitDomain fails, escapes both faces. | C1 SignExact (physical noise); C4; C14 |
| 34 | MyBond92_Structural_engineering_02 | HasoferLindReliabilityIndex101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational standardized distance | C1,C2,C3,C14 | First-order linearization of a continuous failure surface with approximate P_f; escapes both faces. | C1 SignExact (FORM approximation); C3; C14 |
| 35 | MyBond92_Supply_chain_management_02 | EchelonBaseStockFractile101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact rational news-vendor critical fractile plus integral stock surplus / uniform CNF | C1,C2,C3,C7,C9,C14 | The exact rational critical fractile b/(b+h') supplies C1 SignExact without additive slack; it escapes hAbs because only the integral threshold sign q <= SharpSAT C is used (no count recovery), and escapes assuming hPP because hPP is the conclusion. | PPEqP43 -> hPP via exact echelon critical-fractile signed margin |
| 36 | MyBond92_Transport_economics_02 | DiscountedNPV101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational discounted net benefit | C1,C2,C14 | Estimated/projected monetary flows with chosen discount rate; C14 unpaid, escapes both faces. | C1 SignExact (estimated flows); C14 |
| 37 | MyBond92_Transport_geography_02 | SpatialScienceModelCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite model count | C1,C2,C14 | Empirical statistical paradigm shift, no exact theorem of our shapes; escapes both faces. | C1 SignExact (empirical statistics); C14 |
| 38 | MyBond92_Type_theory_01 | MartinLofUniverseLevel101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite universe index | C1,C4,C14 | Proof-theoretic equality rather than additive sign at 2^(n-1); C4 fails, escapes both faces. | C1 SignExact (proof-theoretic); C4; C14 |
| 39 | MyBond92_Vehicles_02 | RightOfWayEasementCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite easement count | C1,C2,C14 | Legal access regime with no exact count/half sign; escapes both faces. | C14 CodeLevelNonBlackBox |
| 40 | MyBond92_Accounting_02 | DoubleEntryLedgerInvariant101 (k : ℕ) | NEW-ATOM-CANDIDATE | hPP | false | exact conserved double-entry debit=credit ledger plus canonical audit margin / uniform CNF | C1,C2,C3,C14,C23,C32,C40,C46,C49,C58.2 | The conserved ledger balance plus canonical audit-margin injectivity is field-native and neither reduces to ExactEqualityFromCode56 nor is provable/refutable in closure(Gamma101) (unpaid reverse). It escapes hAbs (equality-only invariant, no count recovery) and escapes assuming hPP (only EQMemP48 derived). | EQMemP48 (conditional hPP-facing); reverse DoubleEntryLedgerInvariant101_unpaid_reverse unpaid; not reducible to any named atom |
| 41 | MyBond92_Apiology_02 | ApiologyColonyCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite colony count | C1,C2,C14 | Empirical observational biology, no exact code-level sign; escapes both faces. | C14 CodeLevelNonBlackBox |
| 42 | MyBond92_Applied_economics_02 | AppliedEconomicsCritiqueCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite critique count | C1,C2,C14 | Historiographical/methodological debate with no constructive theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 43 | MyBond92_Arachnology_02 | FitchParsimonyChangeCount101 (k : ℕ) | REDUCED-TO-NAMED-ATOM | hPP | true | exact Fitch intersection/union minimum-change count / uniform CNF | C1,C2,C3,C7,C9,C14 | The fixed-tree Fitch intersection/union recursion gives a poly-bounded exact integer minimum-change statistic whose order matches SharpSAT; it escapes hAbs (order-only, no count recovery) and escapes assuming hPP (hPP is derived). | PPEqP43 -> hPP; EQMemP48; exact Fitch minimum-change integer rank |
| 44 | MyBond92_Archival_science_02 | OAISPackageCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite package cardinality | C1,C13,C14 | Syntax/fixity equality with metadata abstraction collapsing semantic multiplicity (C13); escapes both faces. | C1 SignExact (syntax/fixity); C13; C14 |
| 45 | MyBond92_Archivist_02 | ISADGEssentialElementCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite essential-element count | C1,C13,C14 | Descriptive-schema equality with hierarchical abstraction (C13); escapes both faces. | C1 SignExact (descriptive schema); C13; C14 |
| 46 | MyBond92_Arms_control_02 | ArmsControlVerificationCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite provision count | C1,C2,C14 | Qualitative strategic theory, no exact computational theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 47 | MyBond92_Arthropodology_02 | ArthropodSubfieldCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite subfield count | C1,C2,C14 | Taxonomic discipline definition, no exact count/half sign; escapes both faces. | C14 CodeLevelNonBlackBox |
| 48 | MyBond92_Automotive_engineering_02 | AutomotiveVModelCycleCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite V-cycle count | C1,C2,C14 | Simulation-driven validation process with approximate fidelity; escapes both faces. | C1 SignExact (simulation-based); C14 |
| 49 | MyBond92_Batrachology_02 | BatrachologyTaxonCount101 | UNCONDITIONALLY-INHABITED | neither | false | exact finite taxon count | C1,C2,C14 | Descriptive taxonomic field, no exact constructive theorem; escapes both faces. | C14 CodeLevelNonBlackBox |
| 50 | MyBond92_Behavioural_economics_02 | QuantalResponseLogit101 | UNCONDITIONALLY-INHABITED | neither | false | exact rational stochastic response | C1,C2,C4,C14 | Logit-noise approximation with estimated lambda; C4 UniformCircuitDomain fails, escapes both faces. | C1 SignExact (logit approximation); C4; C14 |

### Every `NEW-ATOM-CANDIDATE` in b03 (kernel-receipted `→ EQMemP48`)

Both are field-native canonical integer invariants with `ComputableInPolyDeg k`, polynomial magnitude bound, and injectivity on `SharpSAT` equality. Each proves `EQMemP48` via `fingerprint101_imp_eqMemP48` (trio-only receipt) and **none** reduces to any named atom: `EQMemP48` supplies a pairwise equality decider but no canonical scalar invariant, and `SharpPSubsetFP40` is sufficient but not necessary (so `hAbs` does not refute them). Both `unpaid_reverse` definitions are never inhabited.

1. **`MyBond92_Logic_in_computer_science_01`** (`currency_preserving = false`) — `DpllCanonicalTrace101 (k)`, witness `traceCode`: canonical DPLL split-trace code with unit propagation and splitting rule. Missing obligation: `DpllCanonicalTrace101_unpaid_reverse : EQMemP48 → ∃ k, DpllCanonicalTrace101 k`.
2. **`MyBond92_Accounting_02`** (`currency_preserving = false`) — `DoubleEntryLedgerInvariant101 (k)`, witness `auditMargin` over a conserved double-entry posting (`debitSum = creditSum`). Not an alias of `AccountingAuditing95` or `ExactEqualityFromCode56`. Missing obligation: `DoubleEntryLedgerInvariant101_unpaid_reverse`.

### Every single-face reduction in b03

| Candidate | Face | Exact kernel target | Opposite face needed |
|---|---|---|---|
| `MyBond92_Mathematical_puzzle_02` (`AlgorithmXExactCoverCount101 (k)`) | **`hAbs`** | `SharpPSubsetFP40` at every `k`; `AlgorithmXExactCoverCount101_refuted_by_hAbs hAbs k : ¬ AlgorithmXExactCoverCount101 k` | To reach `hPP` from `SharpPSubsetFP40` one needs `PEqNP40` or an independent `PP = P` collapse; `#P = FP` alone does not yield `hPP` in this interface. |
| `MyBond92_Database_management_02` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | `PPEqP43` already refutes `hAbs` conditionally via Lemma 17.7; exact count recovery would additionally yield `SharpPSubsetFP40`. |
| `MyBond92_Earthquake_engineering_02` | `hPP` | `PPEqP43` ⇒ `hPP` | Same. |
| `MyBond92_Mathematical_game_02` | `hPP` | `PPEqP43` ⇒ `hPP` | Same. |
| `MyBond92_Program_semantics_01` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | Same. |
| `MyBond92_Supply_chain_management_02` | `hPP` | `PPEqP43` ⇒ `hPP` *(kernel-receipted trio-only by the line-494 repair)* | Same. |
| `MyBond92_Arachnology_02` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | Same. |
| `MyBond92_Logic_in_computer_science_01` | `hPP` (conditional) | `EQMemP48` | Under `thresholdComparisonEQ49`, canonical scalar equality yields `PPEqP43` via `exactEqualityDecider_imp_PPEqP43`; a monotone count-recovery inversion would be needed for `hAbs`. |
| `MyBond92_Accounting_02` | `hPP` (conditional) | `EQMemP48` | Same. |

## CROSS-COMPARISON (b03 vs the opposite face's pool)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both fail / oracle-separated). None is claimed inside `closure(Γ101b03)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (1 in b03: `AlgorithmXExactCoverCount101`; 1 in b02: `SpaceTimePrismPathCount101`; 3 in b01) | Exact finite enumeration count evaluator (`C1,C2,C3,C14,C58.2`); #SAT recovery, not merely order | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present (Lemma 17.7) | To reach `hPP` from `SharpPSubsetFP40`, add `PEqNP40` or independent `PP = P`. Shortlist counterpart in b03's `hPP` pool: `FitchParsimonyChangeCount101` / `TwoPhaseLockSerialRank101` — same finite exact combinatorial DP/lock-history mechanism (`C1,C3,C14`), but order preservation instead of exact count recovery. |
| `hPP` (8 in b03: 6 exact order/threshold reductions + 2 `NEW-ATOM-CANDIDATE` invariants; 12 in b02) | Exact rational/integer order or canonical scalar invariants (`C1,C2,C3,C7,C9,C14`); core `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1, W3 for `EQMemP48` invariants; W2 incompatible for the 6 `PPEqP43` reductions (Lemma 17.7 ⇒ ¬hAbs) | Opposite (`hAbs`) face shares `C14` and uniform CNF. For the 6 `PPEqP43` reductions, `hAbs` is already conditionally refuted by Lemma 17.7; upgrading to an unconditional `SharpPSubsetFP40` finding requires exact count recovery instead of order (contrast `AlgorithmXExactCoverCount101`). For the 2 invariants, add a monotone count-recovery inversion or `thresholdComparisonEQ49`. |
| `neither` (41 own-currency trivialities) | Closed-form exact finite/rational scalars, qualitative taxonomies, empirical/stochastic/continuous mechanisms | All four worlds (no kernel content) | Each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT`; exact failing term is recorded per row in `papers/kernel_sweep_101.json` and restated in `papers/kernel_sweep_101_b03.json`. |

**B03 ↔ b02 shortlist:** `FrictionPendulumThreshold101` (b03) shares the exact rational closed-form threshold mechanism with `TransitionMatrixRankTest101` (b02, `0 ≤ rankSurplus ↔ q ≤ SharpSAT C`); `FitchParsimonyChangeCount101` (b03) shares monotone integer order with `BranchAndCutRouting101` (b02); `DpllCanonicalTrace101` and `DoubleEntryLedgerInvariant101` (b03) join the b02 canonical-invariant pool (`LorentzPseudorangeInvariant101`, `LotkaVolterraConserved101`, `OptimumCycleLengthScalar101`, `ParetoOptimalityScalar101`), all with the same unpaid reverse obligation.

## Full 16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols)

| row | governing line (verbatim, `Fig N :line`) | independent application in `tierc_106` |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | All 50 candidates scored in their own rows with per-row `currency`, `constraint_signature`, `escape_circumstance`; the only metric is the kernel receipt (`EXIT=0`, trio-only `#print axioms`, `0 sorryAx`) and named `C_i`, never a room-level average. |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when" ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = `FrontierTierC45/46/48/49` file:line, `C1..C229`, Theorem 58.2, S1/S2 shadow worlds, and the serialized Lean build receipt; the 41 own-currency rows share no evidence pool with the 7 reductions. |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Dependency chain: b02 helper → b03 candidate statements → b03 reduction theorems → refusal at line 494 → fresh-room one-token repair → kernel receipt. Any step that assumed `hAbs` or `hPP` as an input would be a reading of nothing. |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Same granularity-1 existence-vs-exact-multiplicity shape across all 50 rows; actors/currency/anchor vary by field; the round trip is the compiled `#print axioms` receipt, not a hand-check. |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | Each candidate is an ordinary Lean `def ...101 : Prop` and each reduction an ordinary `theorem`; the two `NEW-ATOM-CANDIDATE` reverse obligations remain explicitly unpaid and unproved. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | GOVERNING SHAPE RULE: effects travel, causes do not; 50 field-native effect shapes translated into `hAbs`/`hPP`/`EQMemP48` shape, never local field causes. `CROSSES = 0`; this repair room imports 0 atoms and adds 0 atoms. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | `tierc_106` differs from `tierc_102` exactly as the surfaced residual demands: one disjoint repaired file, one identifier token at line 494, fresh 3 × 180 s budget, no re-run of the sweep. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | All 50 verdicts are formal conditions on `ClosureGamma101b03 := FrontierTierC49.ClosureGamma49` under [D]; 41 own-currency trivialities and 2 unpaid reverses are never read as a proof that no external frame holds a missing bond. |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :30 "your words are borrowed too, so describe the effect" ; :31 "rather than the cause" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] keeps `UNBUNDLE` and `IMPORT` independent and collapses neither; [B] Monty-Hall fractional coverage is a search/filter diagnostic only, never a witness; pinned `#print axioms` receipts and named `C_i` are the witnesses. |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | The fixed 3 × 180 s sliderule [A], the disjoint `_repaired` filename, and the closure declaration are authored conventions; no convention yields an unconditional P=NP or P≠NP verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = the 50 enumerated b03 rows from `papers/kernel_sweep_101.json` `batches[2]` plus `C1..C229`; the single compile proves wiring and kernel exactness of the 56 receipted constants, never a cross-face capability. |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Separate `[bits]`, `[actions]`, `[count]`, `[precision]` currencies: 1 `hAbs` row recovers exact count (¬hAbs), 6 `hPP` rows preserve order only, 2 rows give equality-only `EQMemP48`; `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`, no currency sum or conversion. |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | All six Figure-13 atoms recur in the 50 effect shapes while `REACHABILITY(hAbs, hPP) = 0`; reported explicitly as `CROSSES = 0` and per-row failing terms, not silence. |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Existence reading (`41 inhabited`), exact-count reading (`AlgorithmXExactCoverCount101`), threshold/majority reading (6 `PPEqP43` reductions), [B] fractional-coverage reading, integral-cover reading and code-level reading stay separate; the disjoint `_repaired` copy keeps its lineage to `FrontierKernelSweep101_b03.lean`. |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing ⇒ (what discharging an unpaid `C14` / `unpaid_reverse` obligation would produce into `hAbs`/`hPP`, never inhabited here), ⋛ (exact-half `2^(n-1)` threshold at additive `< 1/2`), ¬ (`AlgorithmXExactCoverCount101_refuted_by_hAbs`; `CROSSES = 0`); price of the missing bond = full-read / q-bar / sign-collision gap. |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ101b03)` declared under [D]; `R` = the single line-494 name mismatch, and the reach of the repaired file is its 56 trio-only `#print axioms` lines. |

**Triangulation / strain test:** Fig 1 :19/:23, Fig 2 :29-30/:40, Fig 6 :21-22/:30, Fig 7 :36, Fig 8 :32/:39, Fig 9 :5/:30-31/:54/:60, Fig 11 :70, Fig 12 :46/:117/:125-126, Fig 13 :113/:134 and Fig 14 :3/:58 converge on *field free, shape fixed, effects travel, causes do not, search filters are never witnesses*. Strain reported verbatim, never averaged: Fig 13 :35-36 ("adjacency is not duration, an ordering is not a pathway") vs Fig 14 :58 ("the projection is never the web") — two distinct blindness claims about different instruments. **Explicit figure silence / "no line governs this quantity":** no figure line governs whether any of the 50 field-native effect shapes supplies a complexity atom outside `closure(Γ101b03)`, the truth of `P = NP` or `#3SAT ∉ FP`, or the concrete degree `k` of a future kernel statement; these are gaps for the Ground Maintainer, not licences to assert existence or impossibility.

## Guard, shape rule and five-failures audit

- **Guard:** `SUPPORT × REACHABILITY × NOVELTY` applied per row before any verdict: each row has `SUPPORT = 1` (named live field counterpart) and `NOVELTY = 1` relative to `atoms(Γ101b03)`, while `REACHABILITY(hAbs, hPP) = 0` in this closure (0 inhabited bridges, `CROSSES = 0`). Fixed budget `3 × 180 s`, **1 Lean compile** (`EXIT=0`, 12.9 s), **0 git commands**, **0 edits to existing files**, **no `REMAINING_TASKS.md` touch**, disjoint deliverables only. [A] tolerance fixed before attempt 1 and `refusal_runtime_budget_101_b03` not re-widened; [B] Monty-Hall fractional coverage is a search/filter diagnostic only and never a proof obligation; [C] `UNBUNDLE` and `IMPORT` remain independent moves, neither collapsed into the other and neither used in this room; [D] every verdict is formal on `closure(Γ101b03)` only.
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field vocabulary is free across the 50 rows; the required **shape** is fixed: granularity 1, zero additive slack, half-width `< 1/2` at `2^(n-1)`, fixed degree `k`, separate currencies, `C1..C229`, Theorem 58.2 and S1/S2 shadow survival. **Room 66 bond separation (verbatim names):** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (`papers/watson_currency_exchange_bond_66.md` :110-160, :172); a field's effect-shape affinity to counting is not a typed priced bond, and `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415; Fig 2 :40):**

1. **Rooms that rename a closure.** No prior room or mechanism is re-run: `C1..C229`, P1–P10, Theorem 58.2/Cor 58.3, S1/S2 shadow worlds and the 16 verbatim rows are imported anchors. New work in `tierc_106` = a disjoint one-token repair and its kernel receipt; a second sweep of the same 50 rows without a compile result would be a rename (Fig 7 :36).
2. **The anchor read too narrowly.** Kernel receipts get `file:line` + `EXIT=0` / trio-only axioms / `0 sorryAx` grade (1 compile, 56/56 lines); library rows get records-only search grade; [A]–[D] and `REMAINING_TASKS.md` get verbatim user-word grade; C_i, S1/S2, Theorem 58.2 and figure rows get elementary/theorem grade; [B] fractional coverage gets filter/search grade only.
3. **Inert vocabulary.** Every operative term (`ClosureGamma101b03`, `EchelonBaseStockFractile101`, `hclosed`, `hDsign`, `thresholdDecider101_imp_hPP`, `faces_touched`, `currency_preserving`, `constraint_signature`, `escape_circumstance`, `CROSSES = 0`, `REACHABILITY = 0`) names a declared Lean constant, room condition, row field or constraint and decides a slot; free-floating field metaphors are confined to `escape_circumstance` and explicitly marked effect-term-only (Fig 6 :30).
4. **Pricing that is descriptive.** Separate `[bits]`, `[actions]`, `[count]`, `[precision]` against `q1(d)=8d+32` / `q2(d)=2d+8` with an explicit no-sum condition; no bits-actions sum, no Pareto trade-off passed off as a conversion rate (Fig 12 :125-126; room 66). HOURS is stated separately from what the receipt tells us.
5. **Repetition as traction.** One disjoint file, one identifier token changed on line 494, one compile, zero tolerance turns, zero imported atoms, `CROSSES = 0`; the 41 own-currency inhabited rows and 2 `NEW-ATOM-CANDIDATE` unpaid reverses are booked as such rather than counted as 50 independent crossings (Fig 2 :40; five named failures (i)/(v)).

## Ledger

`EchelonBaseStockFractile101_imp_hPP` is now kernel-receipted trio-only in `lean/FrontierKernelSweep101_b03_repaired.lean` (+ `.olean`), with `EXIT=0` on attempt 1/3 of this fresh room's fixed 3 × 180 s budget. All 50 field-native candidate definitions, `closureGamma101b03`, and all verdict theorems are preserved verbatim from `lean/FrontierKernelSweep101_b03.lean`; per-row metadata remains `papers/kernel_sweep_101_b03.json` (35,360 bytes, 50 rows). `REACHABILITY(hAbs, hPP) = 0`; `CROSSES = 0`. `refusal_runtime_budget_101_b03` from the previous room stands unchanged and no fourth compile was charged to it; this room books no new refusal. No unconditional P=NP or P≠NP claim.
