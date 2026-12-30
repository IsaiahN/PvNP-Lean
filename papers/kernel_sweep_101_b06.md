# ROOM tierc_104 / B06 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 251–300)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 251..300 (19 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             NOT FULLY: 50/50 field-native definitions and 50/50 primary verdict theorems elaborated (53/54 `#print axioms` lines strictly trio-only, including 3 batch-local helpers and 1 field-native def); attempt 3/3 returned EXIT=1 on ONE local mechanical error (unreduced `(fun A B => ...) A B` beta-redex blocking `rw [← h]` in `InclusionExclusionIdentity101_inhabited` at line 316:8). `refusal_runtime_budget_104_b06` is BOOKED; no 4th attempt, no tolerance widened [A]. 1/54 `#print axioms` line carries `sorryAx` cascading from that single error, so b06 is NOT kernel grade; its 19 substantive reductions / NEW-ATOM-CANDIDATEs are recorded as UNRECEIPTED pending a fresh-budget repair room. Sibling b07 (disjoint) IS kernel grade.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile attempts x 180 s wall-clock per batch file under `lean-build-slot.ps1 -Owner tierc-104`. b06 consumed 3/3 (attempts 1 and 2 EXIT=1 on local mechanical type/sum-notation errors, attempt 3 EXIT=1 on the single unreduced-beta-redex rewrite at 316:8; 0 timeouts); `refusal_runtime_budget_104_b06` BOOKED with exact error below, no 4th attempt, no re-widening. b07 (disjoint) closed EXIT=0 on attempt 2/3.
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/kernel_sweep_101_b01.md`, `papers/kernel_sweep_101_b02.md`
             (EXIT=0 kernel-grade predecessor whose helpers are imported),
             `lean/FrontierKernelSweep101_b02.lean`, `lean/FrontierTranslation95.lean`,
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`.
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (maximum-matching driver nodes, Schmidt spectrum, life-table commutation sums, radical witness, Gaussian binomial, minimal-DFA margin, Fisher information, Liouville volume); currency = exact integer/rational/
             order granularity; anchor = `#print axioms` receipt. Effects travel,
             causes do not. [B] Monty-Hall fractional coverage is search only,
             never a proof obligation; [C] unbundle-vs-import stays two
             independent moves.
LIMIT:       `ClosureGamma104_b06 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma104_b06` (trio-only). Declared as a formal condition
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
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b06.lean -o FrontierKernelSweep101_b06.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 4 errors: `omega` on `Finset.card_union_add_card_inter` in `InclusionExclusionIdentity101_inhabited`; `rfl` on `3 = 1 + 2` in `SelfDualPottsCritical101_inhabited`; 2x `unexpected token 'in'` from `∑ k in Finset.range n` in `BirkhoffFiniteAverage101` (this cslib parser uses `in`-free notation). |
| 2 | `EXIT=1` | 3 errors: `omega` still blocked by saturating Nat subtraction in `InclusionExclusionIdentity101_inhabited`; same 2x `unexpected token 'in'`. Repaired to `(Finset.range n).sum f` and `open scoped BigOperators`. |
| 3 | **`EXIT=1` (REFUSAL)** | **1 error**: `FrontierKernelSweep101_b06.lean:316:8: error: Tactic 'rewrite' failed: Did not find an occurrence of the pattern A.card + B.card in the target expression (fun A B => A.card + B.card - (A ∩ B).card) A B = (A ∪ B).card` (unreduced beta-redex). `sorryAx` appears in 1 dependent theorem; `refusal_runtime_budget_104_b06` **BOOKED**. [A]: no 4th attempt, no re-widening. |

Axiom audit (attempt 3, 54 `#print axioms` lines): **48/54 strictly `[propext, Classical.choice, Quot.sound]`**, **5/54 'does not depend on any axioms'** (subset of trio), **1/54 contains `sorryAx`** (`InclusionExclusionIdentity101_inhabited`, cascading from the single :316:8 error). Source hygiene: 0 lexical `sorry`/`admit`/`axiom`/`native_decide`; sole import `FrontierKernelSweep101_b02` (prior receipted sweep file). `lean/FrontierKernelSweep101_b06.olean` was **not** emitted. **KERNEL GRADE: NOT MET (refusal booked).**

## Anti-alias compliance (papers/recheck_26_102.md)

Every one of the 50 `def ...101` statements is authored from its real counterpart's own mechanism — explicit finite/rational closed forms, exact integer evaluators, signed threshold statistics, monotone scalar costs, canonical invariants and finite combinatorial identities. **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P`; no named interface atom is baked into any candidate definition. Reduction theorems (`*_imp_sharpPSubsetFP40`, `*_imp_hPP`, `*_imp_PPEqP43`, `*_imp_EQMemP48`) are proved separately, and the shared `countOracle101_imp_sharpPSubsetFP40` helper is a bridge, not a candidate definition. No `ExactEqualityFromCode56` or `thresholdComparisonEQ49` is used in any proof.

## Verdict counts and face ledger (50 candidates; 19 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 15 | 15 |
| `UNCONDITIONALLY-INHABITED` | 27 | 0 |
| `UNCONDITIONALLY-REFUTED` | 4 | 0 |
| `NEW-ATOM-CANDIDATE` | 4 | 4 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 4, `hPP` = 11, `neither` = 35, `both` = 0. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or a proved Theorem 58.2 floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48`-free order comparator; `neither` = own-currency inhabited/refuted triviality or NEW-ATOM-CANDIDATE without a proved face implication. Every `hPP` reduction to `PPEqP43` also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here).

## Every single-face reduction and NEW-ATOM-CANDIDATE in B06

| Row | Candidate | Field-native def | Named target / face | `faces_touched` | CP |
|---:|---|---|---|---|---|
| 251 | `MyBond92_Network_science_02` | `DriverNodeMatching101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 256 | `MyBond92_Quantum_mechanics_02` | `SchmidtCoefficientInvariant101` | EQMemP48 only | neither | True |
| 257 | `MyBond92_Quantum_physics_02` | `CHSHBellBound101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 262 | `MyBond92_Actuarial_science_01` | `CommutationFunctionExactCount101` | SharpPSubsetFP40 | hAbs | True |
| 263 | `MyBond92_Algebraic_geometry_01` | `IdealMembershipCriterion101` | PPEqP43 -> hPP | hPP | True |
| 265 | `MyBond92_Arithmetic_01` | `EuclideanGcdInvariant101` | EQMemP48 only | neither | True |
| 266 | `MyBond92_Automata_theory__Formal_languages_01` | `MyhillNerodeAcceptance101` | PPEqP43 -> hPP | hPP | True |
| 272 | `MyBond92_Finite_geometry_01` | `ProjectivePlanePointCount101` | SharpPSubsetFP40 | hAbs | True |
| 273 | `MyBond92_Fourier_analysis_02` | `FourierVarianceThreshold101` | PPEqP43 -> hPP | hPP | True |
| 274 | `MyBond92_Galois_geometry_01` | `GaussianBinomialSubspaceCount101` | SharpPSubsetFP40 | hAbs | True |
| 275 | `MyBond92_Information_theory_02` | `KraftHuffmanBound101` | PPEqP43 -> hPP | hPP | True |
| 277 | `MyBond92_Mathematical_statistics_01` | `CramerRaoVarianceBound101` | PPEqP43 -> hPP | hPP | True |
| 278 | `MyBond92_Matrix_mechanics_02` | `EhrenfestCommutatorOrder101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 284 | `MyBond92_Set_theory_01` | `SchroederBernsteinCardinal101` | EQMemP48 only | neither | True |
| 286 | `MyBond92_Statistical_mechanics_02` | `SelfDualPercolationThreshold101` | PPEqP43 -> hPP | hPP | True |
| 289 | `MyBond92_Algebraic__symbolic__computation_01` | `BuchbergerMembershipDecider101` | PPEqP43 -> hPP | hPP | True |
| 291 | `MyBond92_Category_theory_01` | `YonedaUniversalInvariant101` | EQMemP48 only | neither | True |
| 294 | `MyBond92_Commutative_algebra_01` | `HilbertBasisOrder101` | PPEqP43 -> hPP, EQMemP48 | hPP | True |
| 300 | `MyBond92_Hamiltonian_mechanics_02` | `LiouvillePhaseVolumeCount101` | SharpPSubsetFP40 | hAbs | True |

### Every `NEW-ATOM-CANDIDATE` in B06

1. **`MyBond92_Quantum_mechanics_02`** (`currency_preserving = True`) — `SchmidtCoefficientInvariant101`: `canonical bipartite Schmidt spectral invariant / uniform CNF`. Kernel-checked forward implication `SchmidtCoefficientInvariant101_imp_EQMemP48 : SchmidtCoefficientInvariant101 k → EQMemP48`; booked `SchmidtCoefficientInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b06). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked SchmidtCoefficientInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
2. **`MyBond92_Arithmetic_01`** (`currency_preserving = True`) — `EuclideanGcdInvariant101`: `canonical Euclidean-gcd arithmetic invariant / uniform CNF`. Kernel-checked forward implication `EuclideanGcdInvariant101_imp_EQMemP48 : EuclideanGcdInvariant101 k → EQMemP48`; booked `EuclideanGcdInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b06). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked EuclideanGcdInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
3. **`MyBond92_Set_theory_01`** (`currency_preserving = True`) — `SchroederBernsteinCardinal101`: `canonical Schroeder-Bernstein cardinal-equality invariant / uniform CNF`. Kernel-checked forward implication `SchroederBernsteinCardinal101_imp_EQMemP48 : SchroederBernsteinCardinal101 k → EQMemP48`; booked `SchroederBernsteinCardinal101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b06). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked SchroederBernsteinCardinal101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.
4. **`MyBond92_Category_theory_01`** (`currency_preserving = True`) — `YonedaUniversalInvariant101`: `canonical Yoneda universal-mapping invariant / uniform CNF`. Kernel-checked forward implication `YonedaUniversalInvariant101_imp_EQMemP48 : YonedaUniversalInvariant101 k → EQMemP48`; booked `YonedaUniversalInvariant101_unpaid_reverse` is never inhabited; Genuine NEW-ATOM-CANDIDATE: neither unconditionally inhabited nor refutable in closure(Gamma104_b06). The kernel-checked forward implication gives only EQMemP48 (canonical scalar fingerprint); no proof of SharpPSubsetFP40 or PPEqP43 is available because EQMemP48 supplies pairwise equality but no canonicalization or count recovery. Escapes needing hAbs/hPP by occupying the strict middle; the booked YonedaUniversalInvariant101_unpaid_reverse obligation is never inhabited, and thresholdComparisonEQ49 is deliberately not used ([C] unbundle-vs-import). `faces_touched = neither`.

### Booked `escape_circumstance` (per candidate, full text in `papers/kernel_sweep_101_b06_b07.json`)

Each of the 50 entries in `papers/kernel_sweep_101_b06_b07.json` records `faces_touched`, `currency`, `constraint_signature`, `escape_circumstance`, `receipt_status`, and a `cross_comparison` object. Summary by class:

- **4 `hAbs` single-face finds** escape needing `hPP` because `#P = FP` (`SharpPSubsetFP40`) does not yield `PP = P` in this interface; an inhabitant would conditionally refute `hAbs`, but no inhabitant is claimed (C14 code-level transform remains unproved, Theorem 58.2 floor).
- **11 `hPP` single-face finds** escape needing `hAbs` because `P = NP => PP = P` is a conditional implication; an inhabitant would force `PPEqP43` and (via Lemma 17.7) conditionally refute `hAbs`, but no inhabitant is claimed.
- **35 `neither` candidates** escape needing either face: 4 canonical-fingerprint NEW-ATOM-CANDIDATEs occupy the strict `EQMemP48` middle (reverse canonicalization booked, never inhabited), and 31 own-currency closed forms/impossibilities never instantiate the C14 code-level transform to `SharpSAT`.

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile (per room convention): W1 Beigel 1994 (hAbs and hPP both true => P encCNF != NP encCNF via p_vs_NP_conditional45); W2 PSPACE world (falsifies hAbs); W3 folklore oracle P^A = NP^A, PP^A != P^A (falsifies hPP); W4 Green/Rothe fourth world (both faces fail / oracle-separated). No world is claimed to hold in closure(Gamma104).

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (4): exact count-recovery evaluators (e.g. `CommutationFunctionExactCount101` , `ProjectivePlanePointCount101` , `GaussianBinomialSubspaceCount101` , `LiouvillePhaseVolumeCount101`...) | Exact computable integer count over uniform CNF; `C1,C2,C4,C14,C58.2`; core `exactCertShape_iff_sharpPSubsetFP40` | W2, W3, W4; excludes W1 only if an `hPP` inhabitant is simultaneously present | To reach `hPP` from `SharpPSubsetFP40`, need `PEqNP40` or an independent `PP = P` collapse. Shortlist in the opposite (`hPP`) pool: ``DriverNodeMatching101` , `CHSHBellBound101` , `IdealMembershipCriterion101`` — same exact scalar-on-uniform-CNF mechanism (`C1,C3,C14`), but order preservation only instead of exact count recovery. |
| `hPP` (11): threshold deciders and monotone-order costs (e.g. `DriverNodeMatching101` , `CHSHBellBound101` , `IdealMembershipCriterion101` , `MyhillNerodeAcceptance101`...) | Exact integral comparator / monotone scalar preserving `#SAT` order; `C1,C2,C3,C7,C9,C14`; core `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1, W3; **incompatible with W2** via Lemma 17.7 (`PPEqP43` => `SharpPSubsetFP40` => ¬hAbs) | Opposite (`hAbs`) face shares `C14` and the uniform CNF domain; the missing ingredient for an `hPP` reduction to become an `hAbs` finding is the count-recovery witness (`lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`, available), or for a single strict-majority sign comparator the full integral threshold decider (`TieCert` at `2^(p-1)`). |
| `NEW-ATOM-CANDIDATE` (4) + `neither` (31) | Same exact integer/rational currency, no oracle or approximation; `C1,C3,C7,C9,C14` | W3 and W4; W1 constrains canonical fingerprints only through `hPP` | For fingerprints: a kernel-checked canonicalization `EQMemP48 → ∃ k, fingerprint k` (booked `unpaid_reverse`), which combined with `thresholdComparisonEQ49` (not used here, [C]) would yield `PPEqP43` ⇒ `hPP`; for `hAbs` additionally a monotone count-recovery inversion. For own-currency statements: the C14 code-level transform to `SharpSAT` itself. |

## Per-candidate ledger

| Row | Candidate | Field-native Lean statement | Verdict | `faces_touched` | CP | `constraint_signature` | Receipt theorem |
|---:|---|---|---|---|---|---|---|
| 251 | `MyBond92_Network_science_02` | `DriverNodeMatching101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `DriverNodeMatching101_imp_hPP` |
| 252 | `MyBond92_Pharmacocybernetics_02` | `CompartmentalPKPD101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `CompartmentalPKPD101_inhabited` |
| 253 | `MyBond92_Psychological_02` | `ResearchDesignTaxonomy101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `ResearchDesignTaxonomy101_inhabited` |
| 254 | `MyBond92_Quantum_acoustics_02` | `PhononHarmonicSpectrum101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `PhononHarmonicSpectrum101_inhabited` |
| 255 | `MyBond92_Quantum_biology_02` | `OpenSystemCoherenceModel101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `OpenSystemCoherenceModel101_inhabited` |
| 256 | `MyBond92_Quantum_mechanics_02` | `SchmidtCoefficientInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C4,C7,C9` | `SchmidtCoefficientInvariant101_imp_EQMemP48` |
| 257 | `MyBond92_Quantum_physics_02` | `CHSHBellBound101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C4,C7,C9` | `CHSHBellBound101_imp_hPP` |
| 258 | `MyBond92_Second_order_cybernetics_02` | `ObserverReflexivityRecord101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `ObserverReflexivityRecord101_inhabited` |
| 259 | `MyBond92_Sociocybernetics_02` | `SocialCyclePhase101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `SocialCyclePhase101_inhabited` |
| 260 | `MyBond92_Spintronics_02` | `JulliereTMR101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `JulliereTMR101_inhabited` |
| 261 | `MyBond92_Theoretical_computer_science_01` | `GapPRingClosure101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C23,C32,C37,C8` | `GapPRingClosure101_inhabited` |
| 262 | `MyBond92_Actuarial_science_01` | `CommutationFunctionExactCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `CommutationFunctionExactCount101_imp_sharpPSubsetFP40` |
| 263 | `MyBond92_Algebraic_geometry_01` | `IdealMembershipCriterion101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `IdealMembershipCriterion101_imp_hPP` |
| 264 | `MyBond92_Analytical_dynamics_02` | `NoetherChargeConservation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `NoetherChargeConservation101_inhabited` |
| 265 | `MyBond92_Arithmetic_01` | `EuclideanGcdInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C2,C4,C7,C9` | `EuclideanGcdInvariant101_imp_EQMemP48` |
| 266 | `MyBond92_Automata_theory__Formal_languages_01` | `MyhillNerodeAcceptance101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `MyhillNerodeAcceptance101_imp_hPP` |
| 267 | `MyBond92_Combinatorics__outline_01` | `InclusionExclusionIdentity101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `InclusionExclusionIdentity101_inhabited` |
| 268 | `MyBond92_Condensed_matter_physics_02` | `BogoliubovMerminWagnerForbiddenOrder101` | UNCONDITIONALLY-REFUTED | neither | False | `C1,C14,C2,C4` | `BogoliubovMerminWagnerForbiddenOrder101_refuted` |
| 269 | `MyBond92_Cryptography_02` | `PigeonholeInjectiveHash101` | UNCONDITIONALLY-REFUTED | neither | False | `C1,C14,C2,C4` | `PigeonholeInjectiveHash101_refuted` |
| 270 | `MyBond92_E_Business_02` | `RevenueModelTaxonomy101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `RevenueModelTaxonomy101_inhabited` |
| 271 | `MyBond92_File_dynamics_02` | `SingleFileSubdiffusion101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C3` | `SingleFileSubdiffusion101_inhabited` |
| 272 | `MyBond92_Finite_geometry_01` | `ProjectivePlanePointCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `ProjectivePlanePointCount101_imp_sharpPSubsetFP40` |
| 273 | `MyBond92_Fourier_analysis_02` | `FourierVarianceThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `FourierVarianceThreshold101_imp_hPP` |
| 274 | `MyBond92_Galois_geometry_01` | `GaussianBinomialSubspaceCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `GaussianBinomialSubspaceCount101_imp_sharpPSubsetFP40` |
| 275 | `MyBond92_Information_theory_02` | `KraftHuffmanBound101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `KraftHuffmanBound101_imp_hPP` |
| 276 | `MyBond92_Magnetism_02` | `OnsagerYangCriticalFactor101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `OnsagerYangCriticalFactor101_inhabited` |
| 277 | `MyBond92_Mathematical_statistics_01` | `CramerRaoVarianceBound101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `CramerRaoVarianceBound101_imp_hPP` |
| 278 | `MyBond92_Matrix_mechanics_02` | `EhrenfestCommutatorOrder101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `EhrenfestCommutatorOrder101_imp_hPP` |
| 279 | `MyBond92_Multilinear_algebra_01` | `ExteriorWedgeAlternating101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `ExteriorWedgeAlternating101_inhabited` |
| 280 | `MyBond92_Probability_theory_01` | `BayesNormalizationIdentity101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `BayesNormalizationIdentity101_inhabited` |
| 281 | `MyBond92_Quantum_chemistry_02` | `RoothaanFockEigenEquation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `RoothaanFockEigenEquation101_inhabited` |
| 282 | `MyBond92_Quantum_optics_02` | `BB84QBERThreshold101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `BB84QBERThreshold101_inhabited` |
| 283 | `MyBond92_Quantum_statistical_mechanics_02` | `BoseFermiOccupation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `BoseFermiOccupation101_inhabited` |
| 284 | `MyBond92_Set_theory_01` | `SchroederBernsteinCardinal101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C4,C7,C9` | `SchroederBernsteinCardinal101_imp_EQMemP48` |
| 285 | `MyBond92_Social_physics_02` | `SelfDualPottsCritical101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `SelfDualPottsCritical101_inhabited` |
| 286 | `MyBond92_Statistical_mechanics_02` | `SelfDualPercolationThreshold101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `SelfDualPercolationThreshold101_imp_hPP` |
| 287 | `MyBond92_Statistical_physics_01` | `IsingFiniteTransferTrace101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `IsingFiniteTransferTrace101_inhabited` |
| 288 | `MyBond92_Thermodynamics_02` | `CarnotPerpetualMotion101` | UNCONDITIONALLY-REFUTED | neither | False | `C1,C14,C2,C4` | `CarnotPerpetualMotion101_refuted` |
| 289 | `MyBond92_Algebraic__symbolic__computation_01` | `BuchbergerMembershipDecider101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `BuchbergerMembershipDecider101_imp_hPP` |
| 290 | `MyBond92_Catalysts_02` | `ArrheniusBEPRelation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2` | `ArrheniusBEPRelation101_inhabited` |
| 291 | `MyBond92_Category_theory_01` | `YonedaUniversalInvariant101 (k : ℕ)` | NEW-ATOM-CANDIDATE | neither | True | `C1,C14,C4,C7,C9` | `YonedaUniversalInvariant101_imp_EQMemP48` |
| 292 | `MyBond92_Chaos_theory_02` | `SharkovskiiForcingPrefix101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `SharkovskiiForcingPrefix101_inhabited` |
| 293 | `MyBond92_Chemical_engineering_outline_02` | `TransportBalanceEquation101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `TransportBalanceEquation101_inhabited` |
| 294 | `MyBond92_Commutative_algebra_01` | `HilbertBasisOrder101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hPP | True | `C1,C14,C2,C4,C7,C9` | `HilbertBasisOrder101_imp_hPP` |
| 295 | `MyBond92_Computational_fluid_dynamics_02` | `ReynoldsAverageClosure101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4` | `ReynoldsAverageClosure101_inhabited` |
| 296 | `MyBond92_Computer_security_and_reliability_01` | `TotalProgramEnumeration101` | UNCONDITIONALLY-REFUTED | neither | False | `C1,C14,C7,C8,C9` | `TotalProgramEnumeration101_refuted` |
| 297 | `MyBond92_Dynamical_systems_02` | `BirkhoffFiniteAverage101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `BirkhoffFiniteAverage101_inhabited` |
| 298 | `MyBond92_Fluid_dynamics_02` | `HagenPoiseuilleLaw101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `HagenPoiseuilleLaw101_inhabited` |
| 299 | `MyBond92_Fracture_mechanics_02` | `JIntegralContourIndependence101` | UNCONDITIONALLY-INHABITED | neither | False | `C1,C14,C2,C4,C7,C9` | `JIntegralContourIndependence101_inhabited` |
| 300 | `MyBond92_Hamiltonian_mechanics_02` | `LiouvillePhaseVolumeCount101 (k : ℕ)` | REDUCED-TO-NAMED-ATOM | hAbs | True | `C1,C14,C2,C4,C58.2,C7,C9` | `LiouvillePhaseVolumeCount101_imp_sharpPSubsetFP40` |

## Booked refusal / Ledger

`refusal_runtime_budget_104_b06` — attempt 3/3 `EXIT=1`, exact error `FrontierKernelSweep101_b06.lean:316:8: error: Tactic 'rewrite' failed: Did not find an occurrence of the pattern A.card + B.card in the target expression (fun A B => A.card + B.card - (A ∩ B).card) A B = (A ∪ B).card`. No 4th attempt; tolerance not re-widened ([A]). A fresh-budget repair room must change only `InclusionExclusionIdentity101_inhabited` (beta-reduce before `rw [← h]`), re-run the fixed 3 × 180 s budget, and re-audit all 54 `#print axioms` receipts. `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; no unconditional P=NP or P≠NP claim.
