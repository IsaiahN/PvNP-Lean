/-
  Tier C (TRANSLATION ROOM 98 -- kernel tests of high-likelihood REAL-SOLUTION
  import candidates from `papers/real_solution_import_index_98.json`, ranked
  over the 180 `REAL-SOLUTION-FOUND` rows of the 475/475 check).
  MODE: grounded.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(I"98)` = in-repo TierC up to
  `FrontierTranslation95` (which imports `FrontierTierC49`, transitively
  `FrontierTierC48`, `FrontierTierC46`, `FrontierTierC45`, and pinned
  cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0`). Declared
  in-file as `ClosureGamma98`, witnessed by `closureGamma98`; the universe
  outside it is unclosed and a compound of infinity. `hAbs :
  ValiantReceiptAbsence36`, `PEqNP40 -> PPEqP43`, `ExactEqualityFromCode56`,
  `thresholdComparisonEQ49`, `NonRelativizingSignPreservingUpperBond56`,
  `CountLevelNegation67` and `ExactEqualityDecider k` are DECLARED FORMAL
  CONDITIONS PER ROOM, NEVER INHABITED, and are NEVER used as hypotheses of a
  proved bridge. No unconditional P=NP or P!=NP claim; no external
  cslib-frontier import beyond the pinned transitive cone.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s
  wall-clock under `lean-build-slot.ps1 -Owner translate-98`, declared before
  attempt 1; no re-widening, `refusal_runtime_budget_98` booked if all 3 fail.
  Monty-Hall fractional coverage ([B]) is search only, never a proof
  obligation. Two independent moves ([C]): UNBUNDLE compound field residues
  into their exact interface atom(s) and IMPORT-OR-ABSENCE against the pinned
  in-repo interface; every candidate is a proved equivalence/reduction, a
  proved refutation of a workaround currency, a proved inert-vocabulary
  triviality, or a booked False-free refusal of the exact failing obligation.

  VERDICT: 8 primary real-solution counterparts (dedup evidence pools per
  Fig 2 :40) + 3 prioritized-shape evidence-pool aliases. 0 new atoms,
  0 crossings, REACHABILITY(hAbs, hPP, ExactEqualityFromCode56,
  thresholdComparisonEQ49) = 0. Kernel-checked new results: the fixed-width
  hardware schedule workaround is unconditionally refuted against the uniform
  CNF domain via `exists_cnfOfCount49`; the von Neumann-Morgenstern expected
  utility sign is arithmetically identical to the strict-majority half
  comparator (reducing to `NonRelativizingSignPreservingUpperBond56`);
  restricted-domain exact counters (Kirchhoff/Hamming) are unconditionally
  inhabited and cannot lift to the uniform domain under `hAbs`;
  multiplicative-factor-1 loss tolerance (Gauss/Stockmeyer) is unconditionally
  inhabited; DPLL's costed OR-bit is exactly `P = NP`; Onsager's compound
  residue unbundles to two already-named errors; the Fenner-Fortnow-Kurtz
  polynomial `1 - f^2` identity is kernel-checked at exact granularity 1.
-/
import FrontierTranslation95

namespace FrontierRealImport98

open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTranslation95
open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTranslation95`, pinned cslib rev. Declared as a formal condition
    per room; the universe outside it is unclosed and a compound of infinity. -/
def ClosureGamma98 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF `ClosureGamma98`: no hypothesis, no added constant. -/
theorem closureGamma98 : ClosureGamma98 :=
  FrontierTierC49.closureGamma49

/-- BOOKED OPEN TARGET #1 (NEVER INHABITED): `hAbs : ValiantReceiptAbsence36`. -/
def refusalOpenTargetAbsence98 : Prop :=
  ValiantReceiptAbsence36

/-- BOOKED OPEN TARGET #2 (NEVER INHABITED): `PEqNP40 -> PPEqP43`. -/
def refusalOpenTargetLeg98 : Prop :=
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45

/-- BOOKED OPEN TARGET #3 (NEVER INHABITED): `ExactEqualityFromCode56`. -/
def refusalOpenTargetExactEquality98 : Prop :=
  FrontierTierC48.ExactEqualityFromCode56

/-- BOOKED OPEN TARGET #4 (NEVER INHABITED): `thresholdComparisonEQ49`. -/
def refusalOpenTargetThreshold98 : Prop :=
  FrontierTierC49.thresholdComparisonEQ49

end ClosureDeclaration

section SharedShapes

/-- FIXED-COST CONSTANT FUNCTIONS: used to exhibit unconditionally inhabited
    inert shapes at some fixed degree (never re-widened after the witness). -/
theorem exists_polyDeg_const_nat {I : Type} (encI : I ↪ List Bool) (c : ℕ) :
    ∃ k : ℕ, ComputableInPolyDeg k (fun _ : I => c) encI encNat :=
  (computableInPolyTime_iff_exists_polyDeg).1
    (ComputableInPolyTime.const c :
      ComputableInPolyTime (fun _ : I => c) encI encNat)

/-- SHARED EFFECT SHAPE: a uniform degree-`k` family map `F` plus a degree-`k`
    exact counter `countI` recovering `SharpSAT` on every CNF. This is the
    exact interface atom behind Kirchhoff determinants, Gauss normal equations,
    Knuth Algorithm X / DLX and Hamming ball packings once lifted to the
    uniform circuit domain. -/
def MultiplicityFaithfulBasis98 (k : ℕ) : Prop :=
  ∃ (I : Type) (encI : I ↪ List Bool) (F : CNF ℕ → I) (countI : I → ℕ),
    ComputableInPolyDeg k F encCNF encI ∧
    ComputableInPolyDeg k countI encI encNat ∧
    ∀ C, countI (F C) = SharpSAT C

/-- REDUCTION (not a crossing): the shared basis is definitionally room 95's
    `CodingTheoryHammingBound95`. -/
theorem multiplicityFaithfulBasis98_iff_codingTheoryHammingBound95 (k : ℕ) :
    MultiplicityFaithfulBasis98 k ↔ CodingTheoryHammingBound95 k :=
  Iff.rfl

/-- REDUCTION (not a crossing): the uncosted union of multiplicity-faithful
    bases is exactly `SharpPSubsetFP40` (`#P = FP` in cslib effect terms). -/
theorem multiplicityFaithfulBasis98_iff_sharpPSubsetFP40 :
    (∃ k : ℕ, MultiplicityFaithfulBasis98 k) ↔ SharpPSubsetFP40 :=
  codingTheoryHammingBound95_iff_sharpPSubsetFP40

/-- CONDITIONAL REFUTATION (conditional only; `hAbs` is never inhabited):
    no fixed-cost multiplicity-faithful basis exists under `hAbs`. -/
theorem multiplicityFaithfulBasis98_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ MultiplicityFaithfulBasis98 k :=
  codingTheoryHammingBound95_refuted_by_hAbs hAbs k

/-- INERT APPROXIMATION SHAPE: multiplicative-factor-1 count estimator over
    `ℤ` distance. The `2^n`-residual numerical tolerance of least squares and
    the `1 + 1/q(n)` multiplicative estimator currency both land here once
    slack is widened to factor 1 ([A]: refusal booked, tolerance not re-widened
    to prove a crossing). -/
def ApproxMultiplicativeOne98 : Prop :=
  ∃ (A : CNF ℕ → ℕ) (k : ℕ),
    ComputableInPolyDeg k A encCNF encNat ∧
    ∀ C, |(A C : ℤ) - (SharpSAT C : ℤ)| ≤ (SharpSAT C : ℤ)

/-- KERNEL-CHECKED INERTNESS: the multiplicative-factor-1 shape is
    unconditionally inhabited by the zero estimator, so it carries zero
    count-level or complexity-theoretic content. -/
theorem approxMultiplicativeOne98_trivial : ApproxMultiplicativeOne98 := by
  obtain ⟨k, hk⟩ := exists_polyDeg_const_nat encCNF 0
  refine ⟨fun _ => 0, k, hk, ?_⟩
  intro C
  simp

end SharedShapes

section KirchhoffMatrixTree

-- 1. Rank #1 (`MyBond92_Graph_theory_02`, likelihood 13): Kirchhoff's
--    matrix-tree theorem: exact spanning-tree count by a reduced-Laplacian
--    determinant, i.e. exact integer counting on the restricted family of
--    Kirchhoff incidence graphs, NOT on arbitrary circuit-to-#SAT fibers.

/-- RESTRICTED-DOMAIN EFFECT SHAPE for a determinant-style exact counter on a
    declared domain `S : Set (CNF ℕ)` at fixed degree `k`. -/
def KirchhoffMatrixTreeEffect98 (S : Set (CNF ℕ)) (k : ℕ) : Prop :=
  ∃ (I : Type) (encI : I ↪ List Bool) (F : CNF ℕ → I) (detI : I → ℕ),
    ComputableInPolyDeg k F encCNF encI ∧
    ComputableInPolyDeg k detI encI encNat ∧
    ∀ C ∈ S, detI (F C) = SharpSAT C

/-- DISCHARGED: lifting the determinant counter to the uniform domain `Set.univ`
    is EXACTLY `MultiplicityFaithfulBasis98 k` (a proved reduction, not a
    crossing). -/
theorem kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98 (k : ℕ) :
    KirchhoffMatrixTreeEffect98 Set.univ k ↔ MultiplicityFaithfulBasis98 k := by
  simp only [KirchhoffMatrixTreeEffect98, MultiplicityFaithfulBasis98,
    Set.mem_univ, forall_true_left]

/-- KERNEL-CHECKED RESTRICTED-DOMAIN TRIVIALITY: on the empty domain the
    determinant effect shape is unconditionally inhabited. Thus
    `C4 UniformCircuitDomain` is load-bearing: restricting the domain erases
    the kernel content of the exact counter. -/
theorem kirchhoffMatrixTreeEffect98_empty_inhabited :
    ∃ k : ℕ, KirchhoffMatrixTreeEffect98 ∅ k := by
  obtain ⟨kF, hkF⟩ := exists_polyDeg_const_nat encCNF 0
  obtain ⟨kD, hkD⟩ := exists_polyDeg_const_nat encNat 0
  refine ⟨max kF kD, ℕ, encNat, fun _ => 0, fun _ => 0,
    hkF.mono (Nat.le_max_left kF kD), hkD.mono (Nat.le_max_right kF kD), ?_⟩
  intro C hC
  simpa using hC

/-- CONDITIONAL REFUTATION OF THE DOMAIN-SHIFT WORKAROUND: under `hAbs`, no
    uniform lift of the restricted-domain exact counter exists, even though
    the restricted-domain shape is inhabited. -/
theorem kirchhoffMatrixTreeEffect98_restricted_does_not_lift
    (hAbs : ValiantReceiptAbsence36) :
    ¬ ∀ k : ℕ, KirchhoffMatrixTreeEffect98 ∅ k →
      KirchhoffMatrixTreeEffect98 Set.univ k := by
  intro hLift
  obtain ⟨k, hk⟩ := kirchhoffMatrixTreeEffect98_empty_inhabited
  exact multiplicityFaithfulBasis98_refuted_by_hAbs hAbs k
    ((kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98 k).1 (hLift k hk))

/-- CONDITIONAL REFUTATION (uniform Kirchhoff effect at every fixed degree). -/
theorem kirchhoffMatrixTreeEffect98_univ_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ KirchhoffMatrixTreeEffect98 Set.univ k := by
  intro h
  exact multiplicityFaithfulBasis98_refuted_by_hAbs hAbs k
    ((kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98 k).1 h)

/-- BOOKED FALSE-FREE REFUSAL: the exact failing obligation for a restricted
    determinant family to supply the code-level sign comparator. NEVER
    INHABITED; booked as a Prop-valued implication, not a theorem. -/
def kirchhoff98_unpaid_signBridge (hD : SAT ∈ P encCNF) : Prop :=
  (∃ k : ℕ, KirchhoffMatrixTreeEffect98 Set.univ k) →
    NonRelativizingSignPreservingUpperBond56 hD

end KirchhoffMatrixTree

section VNMExpectedUtility

-- 2. Rank #2 (`MyBond92_Decision_science_02`, likelihood 12; #6 Decision
--    theory is the same evidence pool, Fig 2 :40): von Neumann-Morgenstern
--    expected utility on a uniform rational lottery over 2^n assignments,
--    EU(C) = SharpSAT C / 2^n; the sign of EU(C) - 1/2.

/-- THE EXACT ARITHMETIC CORE OF THE vNM WORKAROUND: the rational expected
    utility sign is identical to the integer strict-majority comparison
    `2^n < 2 * SharpSAT C` (additive half-width `< 1`, zero slack). -/
theorem vnm_eu_sign_iff_strict_majority (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s := by
  rw [gt_iff_lt]
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)]
  constructor
  · intro h
    have h' : (2 : ℚ) ^ n < 2 * (s : ℚ) := by nlinarith
    exact_mod_cast h'
  · intro h
    have h' : (2 : ℚ) ^ n < 2 * (s : ℚ) := by exact_mod_cast h
    nlinarith

/-- TYPED vNM SHAPE: a degree-`k` Boolean sign decider for the exact rational
    lottery comparison, with the polynomial `p` bounding `SharpSAT` by `2^p`. -/
def VNMUniformLottery98 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (D : CNF ℕ → Bool),
    ComputableInPolyDeg k D encCNF encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C, D C = true ↔
      (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length) > (1 / 2 : ℚ)

/-- DISCHARGED REDUCTION (not a crossing): the vNM shape at cost `k` implies
    room 46's `NonRelativizingSignPreservingUpperBond56 hD` at the SAME cost;
    the arithmetic is free by `vnm_eu_sign_iff_strict_majority`, so the entire
    loss is the `2^n` uniform-lottery generation (C2 SignExact, C14). -/
theorem vnmUniformLottery98_imp_bond56 (hD : SAT ∈ P encCNF) {k : ℕ}
    (h : VNMUniformLottery98 k) :
    NonRelativizingSignPreservingUpperBond56 hD := by
  obtain ⟨p, D, hDdeg, hp, hDcorr⟩ := h
  refine ⟨p, D, k, hDdeg, hp, ?_⟩
  intro C
  exact (hDcorr C).trans (vnm_eu_sign_iff_strict_majority (SharpSAT C)
    (p.eval (encCNF C).length))

/-- DISCHARGED REDUCTION: conversely, the bond yields the vNM shape at some
    fixed cost, so the two named obligations are equivalent up to cost index. -/
theorem bond56_imp_exists_vnmUniformLottery98 (hD : SAT ∈ P encCNF)
    (h : NonRelativizingSignPreservingUpperBond56 hD) :
    ∃ k : ℕ, VNMUniformLottery98 k := by
  obtain ⟨p, D, k, hDdeg, hp, hDcorr⟩ := h
  refine ⟨k, p, D, hDdeg, hp, ?_⟩
  intro C
  exact (hDcorr C).trans (vnm_eu_sign_iff_strict_majority (SharpSAT C)
    (p.eval (encCNF C).length)).symm

/-- EXACT EQUIVALENCE OF THE TWO NAMED OBLIGATIONS (booked as a reduction,
    NOT a crossing; `NonRelativizingSignPreservingUpperBond56` is never
    inhabited). -/
theorem vnmUniformLottery98_iff_bond56 (hD : SAT ∈ P encCNF) :
    (∃ k : ℕ, VNMUniformLottery98 k) ↔
      NonRelativizingSignPreservingUpperBond56 hD :=
  ⟨fun ⟨k, hk⟩ => vnmUniformLottery98_imp_bond56 hD hk,
    bond56_imp_exists_vnmUniformLottery98 hD⟩

end VNMExpectedUtility

section GaussMarkov

-- 3. Rank #3 (`MyBond92_Surveying_02`, likelihood 12; #7 Econometrics /
--    Haavelmo-Gauss-Markov is the same Gaussian linear-solve evidence pool,
--    Fig 2 :40): exact rational normal equations over 2^n residuals and
--    quadratic-loss aggregation.
--    [C] UNBUNDLE: the compound residue is TWO already-named errors, not one
--    new atom: (i) exact rational solve = MultiplicityFaithfulBasis98 /
--    SharpPSubsetFP40 wall; (ii) quadratic-loss numerical tolerance =
--    ApproxMultiplicativeOne98, which is unconditionally inhabited (inert).

/-- EXACT RATIONAL NORMAL-EQUATIONS SHAPE: reduce to the shared
    multiplicity-faithful basis atom. -/
def GaussMarkovNormalEquations98 (k : ℕ) : Prop :=
  MultiplicityFaithfulBasis98 k

/-- DISCHARGED [C] UNBUNDLE: Gauss-Markov's exact linear solve is the SAME
    named atom as Kirchhoff's determinant. -/
theorem gaussMarkovNormalEquations98_iff_kirchhoff (k : ℕ) :
    GaussMarkovNormalEquations98 k ↔ KirchhoffMatrixTreeEffect98 Set.univ k :=
  (kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98 k).symm

/-- QUADRATIC-LOSS TOLERANCE SHAPE (second named error of the compound). -/
def GaussQuadraticLoss98 : Prop :=
  ApproxMultiplicativeOne98

/-- DISCHARGED [C] UNBUNDLE: the loss-tolerance half is unconditionally
    inhabited, hence contributes no new kernel atom. -/
theorem gaussQuadraticLoss98_trivial : GaussQuadraticLoss98 :=
  approxMultiplicativeOne98_trivial

/-- CONDITIONAL REFUTATION of the exact-solve half under `hAbs`. -/
theorem gaussMarkovNormalEquations98_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ GaussMarkovNormalEquations98 k :=
  multiplicityFaithfulBasis98_refuted_by_hAbs hAbs k

end GaussMarkov

section ShannonSwitching

-- 4. Rank #4 (`MyBond92_VLSI_design_02`, likelihood 12): Shannon's symbolic
--    analysis of relay and switching circuits (Boolean-algebra synthesis and
--    minimization); the canonical 2^n truth table violates q1/q2.

/-- TYPED SHANNON SHAPE: degree-`k` exact threshold enclosure at `#SAT`
    (definitionally room 95's `CombinatoricsEnumerative95`). -/
def ShannonSwitchingAlgebra98 (k : ℕ) : Prop :=
  CombinatoricsEnumerative95 k

/-- DISCHARGED REDUCTION (not a crossing): the costed union is exactly `PPEqP43`. -/
theorem shannonSwitchingAlgebra98_iff_PPEqP43 :
    (∃ k : ℕ, ShannonSwitchingAlgebra98 k) ↔ PPEqP43 :=
  combinatoricsEnumerative95_iff_PPEqP43

/-- DISCHARGED REDUCTION: at any fixed cost, Shannon's threshold decider
    discharges the unbundled deterministic threshold obligation
    `thresholdComparisonEQ49` via room 95's bridge. -/
theorem shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49 {k : ℕ}
    (h : ShannonSwitchingAlgebra98 k) : thresholdComparisonEQ49 :=
  combinatoricsEnumerative95_imp_thresholdComparisonEQ49 h

end ShannonSwitching

section TomasuloSchedule

-- 5. Rank #5 (`MyBond92_Computer_engineering_outline_02`, likelihood 11;
--    #16 CDC 6600 scoreboard is the same scheduling evidence pool, Fig 2 :40):
--    Tomasulo's dynamic scheduling with fixed hardware width w, reservation
--    stations, register renaming and common data bus.
--    The workaround is SIZE / fixed hardware width: at most w scheduled
--    entries, hence no count preservation beyond w.

/-- FIXED-WIDTH SCHEDULE SHAPE: a degree-`k` schedule emitting at most `w`
    entries and claiming one entry per satisfying assignment. -/
def TomasuloWidthBoundedSchedule98 (w k : ℕ) : Prop :=
  ∃ S : CNF ℕ → List (CNF ℕ),
    ComputableInPolyDeg k S encCNF (encList encCNF) ∧
    ∀ C, (S C).length ≤ w ∧ (S C).length = SharpSAT C

/-- THEOREM 58.2 FULL-READ FLOOR (`N = 2^n`), typed in our substrate: no fixed
    bound `w` caps `#SAT` on the uniform CNF domain, via the kernel-checked
    parsimonious constant-CNF producer `exists_cnfOfCount49`. -/
theorem tomasulo_unbounded_modelCount98 (w : ℕ) :
    ∃ C : CNF ℕ, w < SharpSAT C := by
  obtain ⟨r, _hr, hrcnt⟩ := exists_cnfOfCount49
  refine ⟨r (w + 1), ?_⟩
  rw [hrcnt (w + 1)]
  omega

/-- UNCONDITIONAL KERNEL REFUTATION OF THE FIXED-WIDTH WORKAROUND (no `hAbs`,
    no `hPP`, no named unpaid bond used): fixed hardware width cannot be
    multiplicity-faithful on arbitrary CNFs. This is the exact boundary any
    fix built on dynamic scheduling must cross. -/
theorem tomasuloWidthBoundedSchedule98_refuted (w k : ℕ) :
    ¬ TomasuloWidthBoundedSchedule98 w k := by
  rintro ⟨S, _hSdeg, hScorr⟩
  obtain ⟨C, hC⟩ := tomasulo_unbounded_modelCount98 w
  have hc := hScorr C
  omega

/-- BOOKED FALSE-FREE REFUSAL: the exact failed obligation for a count-faithful
    unbounded schedule (which must emit `SharpSAT C` entries, up to `2^n`).
    NEVER INHABITED. -/
def tomasulo98_unpaid_countFaithfulSchedule (k : ℕ) : Prop :=
  ∃ S : CNF ℕ → List (CNF ℕ),
    ComputableInPolyDeg k S encCNF (encList encCNF) ∧
    ∀ C, (S C).length = SharpSAT C

end TomasuloSchedule

section OnsagerReciprocity

-- 9. Rank #9 (`MyBond92_Transport_phenomena_02`, likelihood 11): Onsager
--    reciprocal relations L_ij = L_ji from microscopic reversibility.
--    [C] UNBUNDLE: translate_95 #17 booked `ReciprocalSignAtHalf(k)` as
--    REFUSED-UNTRANSLATABLE (undefined custom atom, no Lean type). Its
--    compound residue is TWO already-named errors:
--      (i) C1 SignExact at 2^(n-1) -> `∃ k, HalfCertShape k` <-> `PPEqP43`;
--      (ii) C3 MultiplicityFaithful (macroscopic linear response collapses
--           microscopic fibers) -> `∃ k, MultiplicityFaithfulBasis98 k`
--           <-> `SharpPSubsetFP40`.
--    No genuinely new atom; `ReciprocalSignAtHalf(k)` is NOT smuggled.

/-- THE UNBUNDLED ONSAGER RESIDUE: exactly the conjunction of the two named
    interface atoms. -/
def OnsagerUnbundled98 : Prop :=
  (∃ k : ℕ, HalfCertShape k) ∧ (∃ k : ℕ, MultiplicityFaithfulBasis98 k)

/-- DISCHARGED [C] UNBUNDLE: the two named errors map to `PPEqP43` and
    `SharpPSubsetFP40` respectively. -/
theorem onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40 :
    OnsagerUnbundled98 ↔ PPEqP43 ∧ SharpPSubsetFP40 :=
  and_congr halfCertShape_iff_PPEqP43
    multiplicityFaithfulBasis98_iff_sharpPSubsetFP40

/-- DISCHARGED: `SharpPSubsetFP40` already supplies both halves (via Lemma 17.7
    and Cook-Levin), so the compound residue collapses to the single named
    atom `SharpPSubsetFP40` -- no new atom is imported. -/
theorem sharpPSubsetFP40_imp_onsagerUnbundled98 (h : SharpPSubsetFP40) :
    OnsagerUnbundled98 := by
  obtain ⟨k, hk⟩ := exactCertShape_iff_sharpPSubsetFP40.mpr h
  exact ⟨pPEqP43_imp_exists_halfCertShape (exactCertShape_imp_PPEqP43 hk),
    exists_exactCertShape_imp_codingTheoryHammingBound95 ⟨k, hk⟩⟩

/-- DISCHARGED REDUCTION (not a crossing): `OnsagerUnbundled98` is exactly
    `SharpPSubsetFP40`. -/
theorem onsagerUnbundled98_iff_sharpPSubsetFP40 :
    OnsagerUnbundled98 ↔ SharpPSubsetFP40 :=
  ⟨fun h => (onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40.mp h).2,
    sharpPSubsetFP40_imp_onsagerUnbundled98⟩

-- REFUSED-UNTRANSLATABLE: the custom atom `ReciprocalSignAtHalf(k)` of
-- translation_room_95 #17 has NO Lean type in `closure(I"98)`. No definition,
-- no alias, no axiom is introduced for it here.

end OnsagerReciprocity

section DPLL

-- 50. Rank #50 (`MyBond92_Logic_in_computer_science_01`, likelihood 9):
--     Davis-Putnam / DPLL backtracking satisfiability procedure.
--     Workaround: backtracking/splitting + OR-only existence bit (C1
--     SignExact, C3/C13 multiplicity collapse, C14, Theorem 58.2,
--     Stockmeyer approximation only).

/-- COSTED DPLL OR-BIT: degree-`k` Boolean existence decider for `#SAT C > 0`. -/
def DPLLExistenceBit98 (k : ℕ) : Prop :=
  ∃ D : CNF ℕ → Bool,
    ComputableInPolyDeg k D encCNF encBool ∧
    ∀ C, D C = true ↔ 0 < SharpSAT C

/-- UNCOSTED DPLL OR-BIT (cost/uniformity erased). -/
def DPLLExistenceBitUncosted98 : Prop :=
  ∃ D : CNF ℕ → Bool, ∀ C, D C = true ↔ 0 < SharpSAT C

/-- KERNEL-CHECKED INERTNESS: erasing the cost makes the OR-only existence bit
    unconditionally inhabited by brute force. The cost index `k` is the only
    carrier of content ([A], Fig 10 :47). -/
theorem dpllExistenceBitUncosted98_trivial : DPLLExistenceBitUncosted98 :=
  ⟨fun C => decide (0 < SharpSAT C), fun C => by simp⟩

/-- DISCHARGED REDUCTION (not a crossing): the costed DPLL existence bit is
    EXACTLY `SAT ∈ P encCNF`. -/
theorem dpllExistenceBit98_iff_SAT_mem_P :
    (∃ k : ℕ, DPLLExistenceBit98 k) ↔ SAT ∈ P encCNF := by
  constructor
  · rintro ⟨k, D, hDdeg, hDcorr⟩
    refine mem_P.mpr ⟨D, computableInPolyDeg_imp_polyTime hDdeg, ?_⟩
    intro C
    exact SharpSAT.mem_SAT_iff.trans (hDcorr C).symm
  · intro hSAT
    obtain ⟨D, hDpoly, hDmem⟩ := mem_P.mp hSAT
    obtain ⟨k, hk⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hDpoly
    exact ⟨k, D, hk, fun C => (hDmem C).symm.trans SharpSAT.mem_SAT_iff⟩

/-- DISCHARGED REDUCTION (not a crossing): by Cook-Levin NP-completeness of
    SAT, the costed DPLL OR-bit is EXACTLY `PEqNP40` (`P = NP`), NOT the
    `#SAT` half comparator. -/
theorem dpllExistenceBit98_iff_PEqNP40 :
    (∃ k : ℕ, DPLLExistenceBit98 k) ↔ PEqNP40 := by
  rw [dpllExistenceBit98_iff_SAT_mem_P]
  constructor
  · exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
  · intro hN
    exact (hN encCNF).symm ▸ CookLevin.SAT_npComplete.1

/-- BOOKED FALSE-FREE REFUSALS: (i) DPLL's `P = NP` content still owes the
    named open leg `PEqNP_imp_PPEqP45`; (ii) the OR-to-half sign lift owes a
    count-preserving construction (C1/C3/C14, Theorem 58.2). NEVER INHABITED. -/
def dpll98_unpaid_openLeg : Prop :=
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45

def dpll98_unpaid_orToHalfBridge (k k' : ℕ) : Prop :=
  DPLLExistenceBit98 k → HalfCertShape k'

end DPLL

section FFKGapP

-- 70 / 98 (same evidence pool, Fig 2 :40): Fenner-Fortnow-Kurtz 1994 GapP
-- identity `C_=P ⊆ PP` via `g(x) = 1 - f(x)^2` (seed `S13` in
-- `papers/solved_problems_matching_shapes_96.md`). The arithmetic is exact
-- and kernel-checked below; the unpaid part is building the GapP machine with
-- gap `2*SharpSAT C - 2^n` from `code(D)` (C23/C32/C14, Theorem 58.2 `N =
-- 2^n` full-read floor, S1/S2/Green-Rothe).

/-- KERNEL-CHECKED FFK POLYNOMIAL IDENTITY over the integers: `1 - f^2 > 0`
    iff `f = 0`, with granularity 1 and zero additive slack. -/
theorem ffk_gap_identity_int (f : ℤ) :
    (0 : ℤ) < 1 - f * f ↔ f = 0 := by
  constructor
  · intro h
    have hlt : f * f < 1 := by linarith
    have hle : f * f ≤ 0 := by
      have : f * f < (0 : ℤ) + 1 := by simpa using hlt
      exact Int.lt_add_one_iff.mp this
    have hge : (0 : ℤ) ≤ f * f := mul_self_nonneg f
    exact mul_self_eq_zero.mp (le_antisymm hle hge)
  · rintro rfl
    norm_num

/-- THE EXACT HALF GAP `2 * #SAT C - 2^K`, typed as an integer over the
    canonical binary power so no cast mismatch is smuggled. -/
def ffkHalfGap98 (C : CNF ℕ) (K : ℕ) : ℤ :=
  2 * (SharpSAT C : ℤ) - (((2 : ℕ) ^ K : ℕ) : ℤ)

/-- KERNEL-CHECKED INSTANTIATION at the half `2^K`: the FFK gap is positive
    exactly on the exact tie `2 * SharpSAT C = 2^K` (zero slack). -/
theorem ffk_gap_identity_sat (C : CNF ℕ) (K : ℕ) :
    (0 : ℤ) < 1 - ffkHalfGap98 C K * ffkHalfGap98 C K ↔
      2 * SharpSAT C = (2 : ℕ) ^ K := by
  unfold ffkHalfGap98
  rw [ffk_gap_identity_int]
  constructor
  · intro h
    have h' : 2 * (SharpSAT C : ℤ) = (((2 : ℕ) ^ K : ℕ) : ℤ) :=
      sub_eq_zero.mp h
    exact_mod_cast h'
  · intro h
    apply sub_eq_zero.mpr
    exact_mod_cast h

/-- TYPED UNPAID GAPP MACHINE OBLIGATION: a degree-`k` integer-valued
    polynomial-time construction of the FFK gap at the exact half. NEVER
    INHABITED; the arithmetic above does NOT construct it from `code(D)`. -/
def FFKUnpaidGapPMachine98 (hD : SAT ∈ P encCNF) : Prop :=
  ∃ (g : CNF ℕ → ℤ) (k : ℕ),
    ComputableInPolyDeg k g encCNF encIntBin ∧
    ∀ C, g C = 1 - ffkHalfGap98 C C.numVars * ffkHalfGap98 C C.numVars

/-- BOOKED FALSE-FREE REFUSAL: the bridge from the GapP gap machine to the
    half-certificate shape is NOT supplied by the FFK arithmetic identity.
    NEVER INHABITED; booked as the exact failing obligation (C23/C32/C14,
    Theorem 58.2, Green-Rothe). -/
def ffk98_unpaid_bridge (hD : SAT ∈ P encCNF) : Prop :=
  FFKUnpaidGapPMachine98 hD → ∃ k : ℕ, HalfCertShape k

end FFKGapP

section EvidencePoolDedup

-- Prioritized shortlist rows whose workaround currency has already been
-- kernel-typed above, recorded as explicit reductions (Fig 2 :40, no new
-- independent kernel witness).

/-- Knuth Algorithm X / DLX exact-cover enumeration (#53): exact multiplicity-
-- faithful enumeration, O*(2^n) worst case; SAME atom as Kirchhoff / Gauss. -/
def AlgorithmXDLX98 (k : ℕ) : Prop :=
  MultiplicityFaithfulBasis98 k

theorem algorithmXDLX98_iff_multiplicityFaithfulBasis98 (k : ℕ) :
    AlgorithmXDLX98 k ↔ MultiplicityFaithfulBasis98 k := Iff.rfl

/-- Hamming sphere-packing bound (#69): exact radius-bounded ball packing on
-- fixed code parameters n,k,t,q; restricted domain `S`, SAME shape as
-- Kirchhoff's restricted determinant family. -/
def HammingSpherePacking98 (S : Set (CNF ℕ)) (k : ℕ) : Prop :=
  KirchhoffMatrixTreeEffect98 S k

theorem hammingSpherePacking98_iff_kirchhoff (S : Set (CNF ℕ)) (k : ℕ) :
    HammingSpherePacking98 S k ↔ KirchhoffMatrixTreeEffect98 S k := Iff.rfl

/-- Hoare / Floyd axiomatic logic (#22) and Martin-Lof / Godel completeness
-- (#59, #92): proof-theoretic or spec-level equality at fixed cost; SAME
-- threshold shape as Shannon's switching algebra. -/
def HoareFloydLogic98 (k : ℕ) : Prop :=
  ShannonSwitchingAlgebra98 k

theorem hoareFloydLogic98_iff_shannon (k : ℕ) :
    HoareFloydLogic98 k ↔ ShannonSwitchingAlgebra98 k := Iff.rfl

end EvidencePoolDedup

section Ledger

/-- **KERNEL LEDGER OF TRANSLATION ROOM 98.** Conjoins the discharged
    reductions, refutations, trivialities and arithmetic identities. No open
    target is inhabited; no new atom is added to `closure(I"98)`. -/
theorem translation_room_98_ledger (hAbs : ValiantReceiptAbsence36) :
    ClosureGamma98 ∧
    (∀ k : ℕ, KirchhoffMatrixTreeEffect98 Set.univ k ↔
      MultiplicityFaithfulBasis98 k) ∧
    (∀ k : ℕ, GaussMarkovNormalEquations98 k ↔
      KirchhoffMatrixTreeEffect98 Set.univ k) ∧
    (∀ k : ℕ, ShannonSwitchingAlgebra98 k ↔ CombinatoricsEnumerative95 k) ∧
    (∀ k : ℕ, ¬ TomasuloWidthBoundedSchedule98 8 k) ∧
    (OnsagerUnbundled98 ↔ SharpPSubsetFP40) ∧
    ((∃ k : ℕ, DPLLExistenceBit98 k) ↔ PEqNP40) ∧
    ApproxMultiplicativeOne98 ∧
    DPLLExistenceBitUncosted98 ∧
    (∀ f : ℤ, (0 : ℤ) < 1 - f * f ↔ f = 0) ∧
    (¬ MultiplicityFaithfulBasis98 0) := by
  refine ⟨closureGamma98,
    fun k => kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98 k,
    fun k => gaussMarkovNormalEquations98_iff_kirchhoff k,
    fun k => Iff.rfl,
    fun k => tomasuloWidthBoundedSchedule98_refuted 8 k,
    onsagerUnbundled98_iff_sharpPSubsetFP40,
    dpllExistenceBit98_iff_PEqNP40,
    approxMultiplicativeOne98_trivial,
    dpllExistenceBitUncosted98_trivial,
    fun f => ffk_gap_identity_int f,
    multiplicityFaithfulBasis98_refuted_by_hAbs hAbs 0⟩

end Ledger

section Calibration

#print axioms closureGamma98
#print axioms exists_polyDeg_const_nat
#print axioms multiplicityFaithfulBasis98_iff_codingTheoryHammingBound95
#print axioms multiplicityFaithfulBasis98_iff_sharpPSubsetFP40
#print axioms multiplicityFaithfulBasis98_refuted_by_hAbs
#print axioms approxMultiplicativeOne98_trivial
#print axioms kirchhoffMatrixTreeEffect98_univ_iff_multiplicityFaithfulBasis98
#print axioms kirchhoffMatrixTreeEffect98_empty_inhabited
#print axioms kirchhoffMatrixTreeEffect98_restricted_does_not_lift
#print axioms kirchhoffMatrixTreeEffect98_univ_refuted_by_hAbs
#print axioms vnm_eu_sign_iff_strict_majority
#print axioms vnmUniformLottery98_imp_bond56
#print axioms bond56_imp_exists_vnmUniformLottery98
#print axioms vnmUniformLottery98_iff_bond56
#print axioms gaussMarkovNormalEquations98_iff_kirchhoff
#print axioms gaussQuadraticLoss98_trivial
#print axioms gaussMarkovNormalEquations98_refuted_by_hAbs
#print axioms shannonSwitchingAlgebra98_iff_PPEqP43
#print axioms shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49
#print axioms tomasulo_unbounded_modelCount98
#print axioms tomasuloWidthBoundedSchedule98_refuted
#print axioms onsagerUnbundled98_iff_PPEqP43_and_SharpPSubsetFP40
#print axioms sharpPSubsetFP40_imp_onsagerUnbundled98
#print axioms onsagerUnbundled98_iff_sharpPSubsetFP40
#print axioms dpllExistenceBitUncosted98_trivial
#print axioms dpllExistenceBit98_iff_SAT_mem_P
#print axioms dpllExistenceBit98_iff_PEqNP40
#print axioms ffk_gap_identity_int
#print axioms ffk_gap_identity_sat
#print axioms algorithmXDLX98_iff_multiplicityFaithfulBasis98
#print axioms hammingSpherePacking98_iff_kirchhoff
#print axioms hoareFloydLogic98_iff_shannon
#print axioms translation_room_98_ledger

end Calibration

end FrontierRealImport98
