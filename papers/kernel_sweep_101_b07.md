# ROOM tierc_104 / B07 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 301–350)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 301..350 (17 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             YES — 50/50 field-native definitions, 17/17 substantive kernel-checked findings (5 count reductions to SharpPSubsetFP40 => hAbs, 8 order/threshold reductions to PPEqP43 => hPP, 4 NEW-ATOM-CANDIDATEs to EQMemP48), 32 own-currency UNCONDITIONALLY-INHABITED trivialities, 1 kernel-checked UNCONDITIONALLY-REFUTED finite impossibility (Condorcet/Arrow cycle), 0 OUT-OF-INTERFACE. EXIT=0 on attempt 2/3; 53/53 `#print axioms` lines strictly within [propext, Classical.choice, Quot.sound], 0 `sorryAx`, 0 warnings. Neither hAbs nor hPP is inhabited; REACHABILITY = 0, CROSSES = 0.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile attempts x 180 s wall-clock per batch file under `lean-build-slot.ps1 -Owner tierc-104`. b07 consumed 2/3 (attempt 1 EXIT=1 on one local `by decide` / Classical.propDecidable reduction error, attempt 2 EXIT=0, 0 timeouts); `refusal_runtime_budget_104_b07` NOT booked, no tolerance widened. b06 had its own declared 3 x 180 s budget and booked refusal at 3/3.
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/kernel_sweep_101_b01.md`, `papers/kernel_sweep_101_b02.md`
             (EXIT=0 kernel-grade predecessor whose helpers are imported),
             `lean/FrontierKernelSweep101_b02.lean`, `lean/FrontierTranslation95.lean`,
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`.
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (Gibbs free-energy margin, Dirichlet mode comb, CRN deficiency zero, Jacobi arc length, Bloch phase, DFT circular convolution, Bellman alignment, incidence double count, Nernst potential, Armstrong FD closure); currency = exact integer/rational/
             order granularity; anchor = `#print axioms` receipt. Effects travel,
             causes do not. [B] Monty-Hall fractional coverage is search only,
             never a proof obligation; [C] unbundle-vs-import stays two
             independent moves.
LIMIT:       `ClosureGamma104_b07 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma104_b07` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact compile receipts and axiom audit (fixed budget 3 × 180 s)

Command (serialized slot, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-104 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b07.lean -o FrontierKernelSweep101_b07.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 1 error: `FrontierKernelSweep101_b07.lean:668:2: error: Tactic 'decide' failed to reduce ... Classical.choice ...` in `ArrowCondorcetCycleTransitive101_refuted` (global `Classical.propDecidable` blocks kernel reduction). Repaired with an explicit finite Condorcet-cycle contradiction (`hmaj 0 1`, `hmaj 1 2`, `htrans 0 1 2`, contradiction at `maj 0 2`). |
| 2 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierKernelSweep101_b07.olean` emitted, `lean/FrontierKernelSweep101_b07.lean` = 48,559 bytes. |

Axiom audit (attempt 2, **53/53** `#print axioms` lines): **40/53 strictly `[propext, Classical.choice, Quot.sound]`**, **13/53 'does not depend on any axioms'** (empty axiom set, a strict subset of the approved trio), **0 `sorryAx`**, 0 `sorry`/`admit`/`axiom`/`native_decide` constants, sole import `FrontierKernelSweep101_b02` (prior receipted sweep file, EXIT=0, whose sole import is `FrontierTranslation95`). **KERNEL GRADE MET.**

## Anti-alias compliance (papers/recheck_26_102.md)

Every one of the 50 `def ...101` statements is authored from its real counterpart's own mechanism — explicit finite/rational closed forms, exact integer evaluators, signed threshold statistics, monotone scalar costs, canonical invariants and finite combinatorial identities. **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P`; no named interface atom is baked into any candidate definition. Reduction theorems (`*_imp_sharpPSubsetFP40`, `*_imp_hPP`, `*_imp_PPEqP43`, `*_imp_EQMemP48`) are proved separately, and the shared `countOracle101_imp_sharpPSubsetFP40` helper is a bridge, not a candidate definition. No `ExactEqualityFromCode56` or `thresholdComparisonEQ49` is used in any proof.

## Verdict counts and face ledger (50 candidates; 17 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 13 | 13 |
| `UNCONDITIONALLY-INHABITED` | 32 | 0 |
| `UNCONDITIONALLY-REFUTED` | 1 | 0 |
| `NEW-ATOM-CANDIDATE` | 4 | 4 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 5, `hPP` = 8, `neither` = 37, `both` = 0. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or a proved Theorem 58.2 floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48`-free order comparator; `neither` = own-currency inhabited/refuted triviality or NEW-ATOM-CANDIDATE without a proved face implication. Every `hPP` reduction to `PPEqP43` also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here).

## Every single-face reduction and NEW-ATOM-CANDIDATE in B07

| Row | Candidate | Field-native def | Named target / face | `faces_touched` | CP |
|---:|---|---|---|---|---|
| 301 | `MyBond92_Hydrogenation_02` | `GibbsEquilibriumThreshold101` | PPEqP43 -> hPP | hPP | True |
| 303 | `MyBond92_Laser_physics_02` | `DirichletModeCombCount101` | SharpPSubsetFP40 | hAbs | True |
| 304 | `MyBond92_Mathematical_chemistry_02` | `DeficiencyZeroThreshold101` | PPEqP43 -> hPP | hPP | True |
| 308 | `MyBond92_Newtonian_dynamics_02` | `JacobiMetricArcLength101` | EQMemP48 only | neither | True |
| 312 | `MyBond92_Solid_state_physics_02` | `BlochTranslationInvariant101` | EQMemP48 only | neither | True |
| 316 | `MyBond92_Acoustical_engineering_02` | `DFTCircularConvolutionCount101` | SharpPSubsetFP40 | hAbs | True |
| 317 | `MyBond92_Analytical_chemistry_02` | `NyquistNoiseThreshold101` | PPEqP43 -> hPP | hPP | True |
| 320 | `MyBond92_Bioinformatics_01` | `BellmanAlignmentOrder101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 321 | `MyBond92_Block_design_and_Analysis_of_variance_01` | `DesignDoubleCount101` | SharpPSubsetFP40 | hAbs | True |
| 324 | `MyBond92_Computational_geometry_01` | `EulerTriangulationCount101` | SharpPSubsetFP40 | hAbs | True |
| 325 | `MyBond92_Data_structures_01` | `UnionFindAmortizedOrder101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 326 | `MyBond92_Electrochemistry_02` | `NernstPotentialThreshold101` | PPEqP43 -> hPP | hPP | True |
| 327 | `MyBond92_Ergodic_theory_02` | `BirkhoffLimitInvariant101` | EQMemP48 only | neither | True |
| 329 | `MyBond92_Lagrangian_mechanics_02` | `NoetherDiscreteChargeThreshold101` | PPEqP43 -> hPP | hPP | True |
| 331 | `MyBond92_Non_standard_analysis_01` | `LosElementaryTransferInvariant101` | EQMemP48 only | neither | True |
| 336 | `MyBond92_Relational_databases_01` | `ArmstrongFDInference101` | PPEqP43 -> hPP | hPP | True |
| 338 | `MyBond92_Stochastic_processes_02` | `ChapmanKolmogorovCount101` | SharpPSubsetFP40 | hAbs | True |

### Every `NEW-ATOM-CANDIDATE` in B07

1. **`MyBond92_Newtonian_dynamics_02`** (`currency_preserving = True`) — `JacobiMetricArcLength101`: `canonical Jacobi-metric arc-length invariant / uniform CNF`. Kernel-checked forward implication `JacobiMetricArcLength101_imp_EQMemP48 : JacobiMetricArcLength101 k → EQMemP48`; booked `JacobiMetricArcLength101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b07). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked JacobiMetricArcLength101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
2. **`MyBond92_Solid_state_physics_02`** (`currency_preserving = True`) — `BlochTranslationInvariant101`: `canonical Bloch translation-eigenvalue invariant / uniform CNF`. Kernel-checked forward implication `BlochTranslationInvariant101_imp_EQMemP48 : BlochTranslationInvariant101 k → EQMemP48`; booked `BlochTranslationInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b07). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked BlochTranslationInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
3. **`MyBond92_Ergodic_theory_02`** (`currency_preserving = True`) — `BirkhoffLimitInvariant101`: `canonical Birkhoff time-average invariant / uniform CNF`. Kernel-checked forward implication `BirkhoffLimitInvariant101_imp_EQMemP48 : BirkhoffLimitInvariant101 k → EQMemP48`; booked `BirkhoffLimitInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b07). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked BirkhoffLimitInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
4. **`MyBond92_Non_standard_analysis_01`** (`currency_preserving = True`) — `LosElementaryTransferInvariant101`: `canonical Loś elementary-equivalence invariant / uniform CNF`. Kernel-checked forward implication `LosElementaryTransferInvariant101_imp_EQMemP48 : LosElementaryTransferInvariant101 k → EQMemP48`; booked `LosElementaryTransferInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b07). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked LosElementaryTransferInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.

### Booked `escape_circumstance` (per candidate, full text in `papers/kernel_sweep_101_b06_b07.json`)

Each of the 50 entries in `papers/kernel_sweep_101_b06_b07.json` records `faces_touched`, `currency`, `constraint_signature`, `escape_circumstance`, `receipt_status`, and a `cross_comparison` object. Summary by class:

- **5 `hAbs` single-face finds** escape needing `hPP` because `#P = FP` (`SharpPSubsetFP40`) does not yield `PP = P` in this interface; an inhabitant would conditionally refute `hAbs`, but no inhabitant is claimed (C14 code-level transform remains unproved, Theorem 58.2 floor).
- **8 `hPP` single-face finds** escape needing `hAbs` because `P = NP => PP = P` is a conditional implication; an inhabitant would force `PPEqP43` and (via Lemma 17.7) conditionally refute `hAbs`, but no inhabitant is claimed.
- **37 `neither` candidates** escape needing either face: 4 canonical-fingerprint NEW-ATOM-CANDIDATEs occupy the strict `EQMemP48` middle (reverse canonicalization booked, never inhabited), and 33 own-currency closed forms/impossibilities never instantiate the C14 code-level transform to `SharpSAT`.

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile (per room convention): W1 Beigel 1994 (hAbs and hPP both true => P encCNF != NP encCNF via p_vs_NP_conditional45); W2 PSPACE world (falsifies hAbs); W3 folklore oracle P^A = NP^A, PP^A != P^A (falsifies hPP); W4 Green/Rothe fourth world (both faces fail / oracle-separated). No world is claimed to hold in closure(Gamma104).

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (5): exact count-recovery evaluators (e.g. `DirichletModeCombCount101` , `DFTCircularConvolutionCount101` , `DesignDoubleCount101` , `EulerTriangulationCount101`...) | Exact computable integer count over uniform CNF; `C1,C2,C4,C14,C58.2`; core `exactCertShape_iff_sharpPSubsetFP40` | W2, W3, W4; excludes W1 only if an `hPP` inhabitant is simultaneously present | To reach `hPP` from `SharpPSubsetFP40`, need `PEqNP40` or an independent `PP = P` collapse. Shortlist in the opposite (`hPP`) pool: ``GibbsEquilibriumThreshold101` , `DeficiencyZeroThreshold101` , `NyquistNoiseThreshold101`` — same exact scalar-on-uniform-CNF mechanism (`C1,C3,C14`), but order preservation only instead of exact count recovery. |
| `hPP` (8): threshold deciders and monotone-order costs (e.g. `GibbsEquilibriumThreshold101` , `DeficiencyZeroThreshold101` , `NyquistNoiseThreshold101` , `BellmanAlignmentOrder101`...) | Exact integral comparator / monotone scalar preserving `#SAT` order; `C1,C2,C3,C7,C9,C14`; core `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1, W3; **incompatible with W2** via Lemma 17.7 (`PPEqP43` => `SharpPSubsetFP40` => ¬hAbs) | Opposite (`hAbs`) face shares `C14` and the uniform CNF domain; the missing ingredient for an `hPP` reduction to become an `hAbs` finding is the count-recovery witness (`lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`, available), or for a single strict-majority sign comparator the full integral threshold decider (`TieCert` at `2^(p-1)`). |
| `NEW-ATOM-CANDIDATE` (4) + `neither` (33) | Same exact integer/rational currency, no oracle or approximation; `C1,C3,C7,C9,C14` | W3 and W4; W1 constrains canonical fingerprints only through `hPP` | For fingerprints: a kernel-checked canonicalization `EQMemP48 → ∃ k, fingerprint k` (booked `unpaid_reverse`), which combined with `thresholdComparisonEQ49` (not used here, [C]) would yield `PPEqP43` ⇒ `hPP`; for `hAbs` additionally a monotone count-recovery inversion. For own-currency statements: the C14 code-level transform to `SharpSAT` itself. |

## Per-candidate ledger

| Row | Candidate | Field-native Lean statement | Verdict | `faces_touched` | CP | `constraint_signature` | Receipt theorem |
|---:|---|---|---|---|---|---|---|
| 301 | `MyBond92_Hydrogenation_02` | `GibbsEquilibriumThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `GibbsEquilibriumThreshold101_imp_hPP` |
| 302 | `MyBond92_Langevin_dynamics_02` | `EinsteinFluctuationDissipation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `EinsteinFluctuationDissipation101_inhabited` |
| 303 | `MyBond92_Laser_physics_02` | `DirichletModeCombCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `DirichletModeCombCount101_imp_sharpPSubsetFP40` |
| 304 | `MyBond92_Mathematical_chemistry_02` | `DeficiencyZeroThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `DeficiencyZeroThreshold101_imp_hPP` |
| 305 | `MyBond92_Mathematical_modelling_of_infectious_diseases_02` | `MeanFieldSISThreshold101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C3` | `MeanFieldSISThreshold101_inhabited` |
| 306 | `MyBond92_Medical_physics_02` | `BraggGrayDose101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `BraggGrayDose101_inhabited` |
| 307 | `MyBond92_Molecular_dynamics_02` | `CoarseGrainedStep101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C3` | `CoarseGrainedStep101_inhabited` |
| 308 | `MyBond92_Newtonian_dynamics_02` | `JacobiMetricArcLength101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C2,C4,C7,C9` | `JacobiMetricArcLength101_imp_EQMemP48` |
| 309 | `MyBond92_Physical_organic_chemistry_02` | `BigeleisenMayerRatio101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `BigeleisenMayerRatio101_inhabited` |
| 310 | `MyBond92_Plasma_physics_02` | `LarmorGyrationInvariant101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `LarmorGyrationInvariant101_inhabited` |
| 311 | `MyBond92_Recursion_theory_01` | `FiniteInjuryPriorityTable101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C7,C8,C9` | `FiniteInjuryPriorityTable101_inhabited` |
| 312 | `MyBond92_Solid_state_physics_02` | `BlochTranslationInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C2,C4,C7,C9` | `BlochTranslationInvariant101_imp_EQMemP48` |
| 313 | `MyBond92_Systems_chemistry_02` | `OregonatorRateEquations101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `OregonatorRateEquations101_inhabited` |
| 314 | `MyBond92_Theoretical_physics_02` | `MathematicalModelingReflection101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `MathematicalModelingReflection101_inhabited` |
| 315 | `MyBond92_Thermal_physics_02` | `CanonicalPartitionSum101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `CanonicalPartitionSum101_inhabited` |
| 316 | `MyBond92_Acoustical_engineering_02` | `DFTCircularConvolutionCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `DFTCircularConvolutionCount101_imp_sharpPSubsetFP40` |
| 317 | `MyBond92_Analytical_chemistry_02` | `NyquistNoiseThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `NyquistNoiseThreshold101_imp_hPP` |
| 318 | `MyBond92_Atomic_physics_02` | `PauliSubshellCapacity101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `PauliSubshellCapacity101_inhabited` |
| 319 | `MyBond92_Atomic_molecular_and_optical_physics_02` | `RydbergTransition101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `RydbergTransition101_inhabited` |
| 320 | `MyBond92_Bioinformatics_01` | `BellmanAlignmentOrder101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `BellmanAlignmentOrder101_imp_hPP` |
| 321 | `MyBond92_Block_design_and_Analysis_of_variance_01` | `DesignDoubleCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `DesignDoubleCount101_imp_sharpPSubsetFP40` |
| 322 | `MyBond92_Cheminformatics_01` | `VirtualLibraryScore101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `VirtualLibraryScore101_inhabited` |
| 323 | `MyBond92_Computability_theory_01` | `IncomparableDegreeStage101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C7,C8,C9` | `IncomparableDegreeStage101_inhabited` |
| 324 | `MyBond92_Computational_geometry_01` | `EulerTriangulationCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `EulerTriangulationCount101_imp_sharpPSubsetFP40` |
| 325 | `MyBond92_Data_structures_01` | `UnionFindAmortizedOrder101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `UnionFindAmortizedOrder101_imp_hPP` |
| 326 | `MyBond92_Electrochemistry_02` | `NernstPotentialThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `NernstPotentialThreshold101_imp_hPP` |
| 327 | `MyBond92_Ergodic_theory_02` | `BirkhoffLimitInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C2,C4,C7,C9` | `BirkhoffLimitInvariant101_imp_EQMemP48` |
| 328 | `MyBond92_Inorganic_chemistry_02` | `CrystalFieldSplitting101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `CrystalFieldSplitting101_inhabited` |
| 329 | `MyBond92_Lagrangian_mechanics_02` | `NoetherDiscreteChargeThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `NoetherDiscreteChargeThreshold101_imp_hPP` |
| 330 | `MyBond92_Molecular_physics_02` | `RigidRotorSpectrum101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `RigidRotorSpectrum101_inhabited` |
| 331 | `MyBond92_Non_standard_analysis_01` | `LosElementaryTransferInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C4,C7,C9` | `LosElementaryTransferInvariant101_imp_EQMemP48` |
| 332 | `MyBond92_Organometallic_chemistry_02` | `EighteenElectronRule101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `EighteenElectronRule101_inhabited` |
| 333 | `MyBond92_Paleontology_01` | `TaphonomicRecord101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `TaphonomicRecord101_inhabited` |
| 334 | `MyBond92_Photochemistry_02` | `QuantumYieldRatio101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `QuantumYieldRatio101_inhabited` |
| 335 | `MyBond92_Polymer_physics_01` | `IdealChainEndToEnd101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `IdealChainEndToEnd101_inhabited` |
| 336 | `MyBond92_Relational_databases_01` | `ArmstrongFDInference101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `ArmstrongFDInference101_imp_hPP` |
| 337 | `MyBond92_Stochastic_process_02` | `WienerQuadraticVariation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `WienerQuadraticVariation101_inhabited` |
| 338 | `MyBond92_Stochastic_processes_02` | `ChapmanKolmogorovCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `ChapmanKolmogorovCount101_imp_sharpPSubsetFP40` |
| 339 | `MyBond92_Supramolecular_chemistry_02` | `BindingIsotherm101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `BindingIsotherm101_inhabited` |
| 340 | `MyBond92_Aerial_02` | `AerobaticFigureCatalog101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `AerobaticFigureCatalog101_inhabited` |
| 341 | `MyBond92_Aerobiology_02` | `SamplerConcentration101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `SamplerConcentration101_inhabited` |
| 342 | `MyBond92_Aerospace_architecture_02` | `AnthropometricStandard101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `AnthropometricStandard101_inhabited` |
| 343 | `MyBond92_Agricultural_policy_02` | `PriceFloorSupport101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `PriceFloorSupport101_inhabited` |
| 344 | `MyBond92_Agroecology_02` | `CertificationChecklist101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `CertificationChecklist101_inhabited` |
| 345 | `MyBond92_Air_02` | `GaussianPlumeFormula101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `GaussianPlumeFormula101_inhabited` |
| 346 | `MyBond92_American_politics_02` | `ArrowCondorcetCycleTransitive101` | UNCONDITIONALLY-REFUTED | neither | False | `C1,C14,C2,C4` | `ArrowCondorcetCycleTransitive101_refuted` |
| 347 | `MyBond92_Amphibious_warfare_02` | `AmphibiousLiftSequence101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `AmphibiousLiftSequence101_inhabited` |
| 348 | `MyBond92_Anatomy_02` | `VertebrateHomologyRecord101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `VertebrateHomologyRecord101_inhabited` |
| 349 | `MyBond92_Ancient_02` | `DynastyChronologyRecord101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `DynastyChronologyRecord101_inhabited` |
| 350 | `MyBond92_Anthrozoology_02` | `DomesticationPathwayRecord101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `DomesticationPathwayRecord101_inhabited` |

## Booked refusal / Ledger

`refusal_runtime_budget_104_b07` NOT booked. `closureGamma104_b07`, all 2 batch-local kernel helpers, all 50 field-native candidate definitions, and all 50 verdict theorems are kernel-receipted (`EXIT=0`, trio-only / axiom-free, 0 `sorryAx`). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; no unconditional P=NP or P≠NP claim. Sibling batch `b06` (candidates 251–300) booked `refusal_runtime_budget_104_b06` on 3/3 `EXIT=1` (single local beta-redex rewrite error) and awaits a fresh-budget repair room.
