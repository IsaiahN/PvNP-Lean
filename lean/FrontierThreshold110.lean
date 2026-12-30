/-
  ROOM threshold_110 -- EXACT IMPLICATION LATTICE, EQUALITY-VS-ORDER GAP,
  PINNED vs UNPINNED EPSILON-NET, AND CORPUS CROSS-CHECK (grounded Lean room).

  SOLE IN-REPO IMPORT: FrontierUnlimited108 (EXIT=0 receipt `227e6531`,
  78/78 trio-only). Fixed sliderule [A]: 3 x 180 s per batch, 2 batches if
  needed, declared before first compile; on overrun book
  `refusal_runtime_budget_110` with exact errors and NO 4th compile.
  Serialized slot -Owner threshold-110. Kernel grade EXIT=0, every
  `#print axioms` strictly within [propext, Classical.choice, Quot.sound],
  0 sorryAx, 0 sorry/admit/axiom/native_decide constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma110 :=
  FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma110 with no added constant. The universe outside
  closure(Gamma110) is unclosed, a compound of infinity; no statement about
  it is asserted.

  NO unconditional P=NP or P!=NP claim. No smuggled hAbs/hPP/
  PPSubsetPCeqP48/thresholdComparisonEQ49 as hypothesis of a claimed
  unconditional bridge. OrderPredicate110 is an ordinary-term Prop with no
  named atom in its body.
-/
import FrontierUnlimited108

namespace FrontierThreshold110

open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC42
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open FrontierNewAtom103
open FrontierUnlimited108
open FrontierKernelSweep101_b01
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for room threshold_110. -/
def ClosureGamma110 : Prop :=
  FrontierUnlimited108.ClosureGamma108

/-- WITNESS OF `ClosureGamma110`: no hypothesis, no added constant. -/
theorem closureGamma110 : ClosureGamma110 :=
  FrontierUnlimited108.closureGamma108

/-- Room spelling of the named atom `hPP` (`PEqNP40 → PPEqP43`), which is
    definitionally `FrontierTierC43.PEqNP_imp_PPEqP45`. -/
def hPP110 : Prop := PEqNP40 → PPEqP43

/-- THE EXPLICIT MINIMAL ORDER / THRESHOLD PREDICATE, in ordinary terms with
    NO named atom in its body: a degree-`k` deterministic Boolean decider for
    `q ≤ SharpSAT C` at arbitrary binary-encoded `q`. This is the exact
    effect that an equality oracle does NOT supply (compile 1's gap). -/
def OrderPredicate110 : Prop :=
  ∃ k : ℕ, ∃ D : CNF ℕ × ℕ → Bool,
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C

/-- A LOOSE `#SAT` count bound: slack ≥ factor 2, i.e. the unpinned
    `p := q + 1, D := false` degenerate witness applies. -/
def LooseSatBound110 (p : Polynomial ℕ) : Prop :=
  ∀ C : CNF ℕ, 2 * SharpSAT C ≤ 2 ^ p.eval (encCNF C).length

/-- A TIGHT (non-vacuous) `#SAT` count bound: `p` bounds the count AND
    some CNF lies in the strict-majority upper half, so `D := false` fails. -/
def TightSatBound110 (p : Polynomial ℕ) : Prop :=
  (∀ C : CNF ℕ, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
  ∃ C : CNF ℕ, 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C

end ClosureDeclaration

section BaseLinks

/-- `PPEqP43 → SharpPSubsetFP40` (Arora–Barak Lemma 17.7, tierc-45). -/
theorem b_PP_sharpPSubset_110 (hQ : PPEqP43) : SharpPSubsetFP40 :=
  (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).1 hQ

/-- `SharpPSubsetFP40 → PPEqP43` (Arora–Barak Lemma 17.7, tierc-45). -/
theorem b_sharpPSubset_PP_110 (h : SharpPSubsetFP40) : PPEqP43 :=
  (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).2 h

/-- `SharpPSubsetFP40 ↔ SharpPEqFP43` (definitionally equal, tierc-43). -/
theorem sharpPSubsetFP40_iff_sharpPEqFP43_110 : SharpPSubsetFP40 ↔ SharpPEqFP43 :=
  Iff.rfl

/-- `PPEqP43 ↔ SharpPEqFP43`. -/
theorem pPEqP43_iff_sharpPEqFP43_110 : PPEqP43 ↔ SharpPEqFP43 :=
  FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45

/-- `PPEqP43 → EQMemP48` (exact count at some cost gives exact equality). -/
theorem b_PP_EQMemP48_110 (hQ : PPEqP43) : EQMemP48 := by
  obtain ⟨k, hk⟩ := FrontierTierC46.sharpPEqFP43_imp_exists_exactCertShape
    (b_PP_sharpPSubset_110 hQ)
  have hSAT : ComputableInPolyTime SharpSAT encCNF encNat :=
    computableInPolyDeg_imp_polyTime hk
  have hfst : ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => SharpSAT x.1)
      (encProd encCNF encCNF) encNat :=
    hSAT.comp (ComputableInPolyTime.fst encCNF encCNF)
  have hsnd : ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => SharpSAT x.2)
      (encProd encCNF encCNF) encNat :=
    hSAT.comp (ComputableInPolyTime.snd encCNF encCNF)
  have hEpt : ComputableInPolyTime
      (fun x : CNF ℕ × CNF ℕ => decide (SharpSAT x.1 = SharpSAT x.2))
      (encProd encCNF encCNF) encBool := by fun_prop
  obtain ⟨k', hk'⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hEpt
  exact ⟨k', (fun x : CNF ℕ × CNF ℕ => decide (SharpSAT x.1 = SharpSAT x.2)),
    hk', fun C C' => by simp [decide_eq_true_eq]⟩

/-- `PPEqP43 → PPSubsetPCeqP48` (frontier-unlimited-108:122). -/
theorem b_PP_bridge_110 (hQ : PPEqP43) : PPSubsetPCeqP48 :=
  pPSubsetPCeqP48_of_pPEqP43 hQ

/-- `PPSubsetPCeqP48 ↔ thresholdComparisonEQ49` (tierc-49:232). -/
theorem pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110 :
    PPSubsetPCeqP48 ↔ thresholdComparisonEQ49 :=
  FrontierTierC49.PPSubsetPCeqP48_iff_thresholdComparisonEQ49

/-- `EQMemP48 → PPSubsetPCeqP48 → PPEqP43` (tierc-48:229). -/
theorem b_EQMemP48_bridge_PP_110 (hEQ : EQMemP48) (hB : PPSubsetPCeqP48) : PPEqP43 :=
  (pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48 hEQ).2 hB

/-- `PPEqP43 → FingerprintBridge108` (frontier-unlimited-108:140). -/
theorem b_PP_FingerprintBridge108_110 (hQ : PPEqP43) : FingerprintBridge108 :=
  fingerprintBridge108_of_pPEqP43 hQ

/-- `PPEqP43 → PEqNP40` (Toda, tierc-40:180). -/
theorem b_PP_PEqNP40_110 (hQ : PPEqP43) : PEqNP40 :=
  sharpPSubsetFP40_imp_pEqNP40 (b_PP_sharpPSubset_110 hQ)

/-- `PPEqP43 → hPP110`. -/
theorem b_PP_hPP_110 (hQ : PPEqP43) : hPP110 := fun _ => hQ

/-- `OrderPredicate110 ↔ ∃ k, HalfCertShape k`: the plain threshold decider
    plus `tieCert_of_threshold_decider` is exactly the half-certificate. -/
theorem orderPredicate110_iff_exists_halfCertShape :
    OrderPredicate110 ↔ ∃ k : ℕ, HalfCertShape k := by
  constructor
  · rintro ⟨k, D, hDdeg, hDcorr⟩
    refine ⟨k, D, hDdeg, hDcorr, ?_⟩
    exact ⟨tieCert_of_threshold_decider encCNF CookLevin.SharpSAT_sharpPComplete.1
      D (computableInPolyDeg_imp_polyTime hDdeg)
      (fun x => (hDcorr x.1 x.2).symm)⟩
  · rintro ⟨k, D, hDdeg, hDcorr, _⟩
    exact ⟨k, D, hDdeg, hDcorr⟩

/-- `OrderPredicate110 ↔ PPEqP43` (exact equivalence; no named atom in
    `OrderPredicate110`). -/
theorem orderPredicate110_iff_pPEqP43 : OrderPredicate110 ↔ PPEqP43 :=
  orderPredicate110_iff_exists_halfCertShape.trans halfCertShape_iff_PPEqP43

/-- `HalfCertShape k → PPEqP43` (tierc-46:369). -/
theorem b_HalfCertShape_PP_110 {k : ℕ} (h : HalfCertShape k) : PPEqP43 :=
  halfCertShape_imp_PPEqP43 h

/-- `ExactCertShape k → PPEqP43` (tierc-46:246). -/
theorem b_ExactCertShape_PP_110 {k : ℕ} (h : ExactCertShape k) : PPEqP43 :=
  exactCertShape_imp_PPEqP43 h

/-- `FingerprintBridge108 → EQMemP48` (frontier-unlimited-108:110). -/
theorem b_FingerprintBridge108_EQMemP48_110 (h : FingerprintBridge108) : EQMemP48 :=
  fingerprintBridge108_imp_EQMemP48 h

/-- `hPP110 ↔ FrontierTierC43.PEqNP_imp_PPEqP43` (definitionally equal). -/
theorem hPP110_iff_PEqNP_imp_PPEqP43 : hPP110 ↔ FrontierTierC.TierC43.PEqNP_imp_PPEqP43 :=
  Iff.rfl

end BaseLinks

section ImplicationLattice110

-- EVERY kernel-receiptable pairwise implication in `closure(Γ110)` among
-- the 13 named atoms is proved below. The lattice has 45 off-diagonal
-- directed edges (plus 13 reflexive `Iff.rfl`); all other 111 off-diagonal
-- pairs are NOT derivable and are recorded in `papers/threshold_110.json` with their
-- exact failing terms or published oracle separations.
/-- LATTICE EDGE: `PPEqP43 → EQMemP48`. -/
theorem imp_PPEqP43_EQMemP48_110  (h : PPEqP43) : EQMemP48 :=
  b_PP_EQMemP48_110 (h)

/-- LATTICE EDGE: `PPEqP43 → PPSubsetPCeqP48`. -/
theorem imp_PPEqP43_PPSubsetPCeqP48_110  (h : PPEqP43) : PPSubsetPCeqP48 :=
  b_PP_bridge_110 (h)

/-- LATTICE EDGE: `PPEqP43 → thresholdComparisonEQ49`. -/
theorem imp_PPEqP43_thresholdComparisonEQ49_110  (h : PPEqP43) : thresholdComparisonEQ49 :=
  (pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp (b_PP_bridge_110 (h)))

/-- LATTICE EDGE: `PPEqP43 → FingerprintBridge108`. -/
theorem imp_PPEqP43_FingerprintBridge108_110  (h : PPEqP43) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (h)

/-- LATTICE EDGE: `PPEqP43 → PEqNP40`. -/
theorem imp_PPEqP43_PEqNP40_110  (h : PPEqP43) : PEqNP40 :=
  b_PP_PEqNP40_110 (h)

/-- LATTICE EDGE: `PPEqP43 → hPP110`. -/
theorem imp_PPEqP43_hPP_110  (h : PPEqP43) : hPP110 :=
  b_PP_hPP_110 (h)

/-- LATTICE EDGE: `PPEqP43 → SharpPSubsetFP40`. -/
theorem imp_PPEqP43_SharpPSubsetFP40_110  (h : PPEqP43) : SharpPSubsetFP40 :=
  b_PP_sharpPSubset_110 h

/-- LATTICE EDGE: `PPEqP43 → SharpPEqFP43`. -/
theorem imp_PPEqP43_SharpPEqFP43_110  (h : PPEqP43) : SharpPEqFP43 :=
  b_PP_sharpPSubset_110 h

/-- LATTICE EDGE: `SharpPSubsetFP40 → EQMemP48`. -/
theorem imp_SharpPSubsetFP40_EQMemP48_110  (h : SharpPSubsetFP40) : EQMemP48 :=
  b_PP_EQMemP48_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPSubsetFP40 → PPSubsetPCeqP48`. -/
theorem imp_SharpPSubsetFP40_PPSubsetPCeqP48_110  (h : SharpPSubsetFP40) : PPSubsetPCeqP48 :=
  b_PP_bridge_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPSubsetFP40 → thresholdComparisonEQ49`. -/
theorem imp_SharpPSubsetFP40_thresholdComparisonEQ49_110  (h : SharpPSubsetFP40) : thresholdComparisonEQ49 :=
  (pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp (b_PP_bridge_110 (b_sharpPSubset_PP_110 h)))

/-- LATTICE EDGE: `SharpPSubsetFP40 → FingerprintBridge108`. -/
theorem imp_SharpPSubsetFP40_FingerprintBridge108_110  (h : SharpPSubsetFP40) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPSubsetFP40 → PEqNP40`. -/
theorem imp_SharpPSubsetFP40_PEqNP40_110  (h : SharpPSubsetFP40) : PEqNP40 :=
  b_PP_PEqNP40_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPSubsetFP40 → hPP110`. -/
theorem imp_SharpPSubsetFP40_hPP_110  (h : SharpPSubsetFP40) : hPP110 :=
  b_PP_hPP_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPSubsetFP40 → PPEqP43`. -/
theorem imp_SharpPSubsetFP40_PPEqP43_110  (h : SharpPSubsetFP40) : PPEqP43 :=
  b_sharpPSubset_PP_110 h

/-- LATTICE EDGE: `SharpPSubsetFP40 → SharpPEqFP43`. -/
theorem imp_SharpPSubsetFP40_SharpPEqFP43_110  (h : SharpPSubsetFP40) : SharpPEqFP43 :=
  h

/-- LATTICE EDGE: `SharpPEqFP43 → EQMemP48`. -/
theorem imp_SharpPEqFP43_EQMemP48_110  (h : SharpPEqFP43) : EQMemP48 :=
  b_PP_EQMemP48_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPEqFP43 → PPSubsetPCeqP48`. -/
theorem imp_SharpPEqFP43_PPSubsetPCeqP48_110  (h : SharpPEqFP43) : PPSubsetPCeqP48 :=
  b_PP_bridge_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPEqFP43 → thresholdComparisonEQ49`. -/
theorem imp_SharpPEqFP43_thresholdComparisonEQ49_110  (h : SharpPEqFP43) : thresholdComparisonEQ49 :=
  (pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp (b_PP_bridge_110 (b_sharpPSubset_PP_110 h)))

/-- LATTICE EDGE: `SharpPEqFP43 → FingerprintBridge108`. -/
theorem imp_SharpPEqFP43_FingerprintBridge108_110  (h : SharpPEqFP43) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPEqFP43 → PEqNP40`. -/
theorem imp_SharpPEqFP43_PEqNP40_110  (h : SharpPEqFP43) : PEqNP40 :=
  b_PP_PEqNP40_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPEqFP43 → hPP110`. -/
theorem imp_SharpPEqFP43_hPP_110  (h : SharpPEqFP43) : hPP110 :=
  b_PP_hPP_110 (b_sharpPSubset_PP_110 h)

/-- LATTICE EDGE: `SharpPEqFP43 → PPEqP43`. -/
theorem imp_SharpPEqFP43_PPEqP43_110  (h : SharpPEqFP43) : PPEqP43 :=
  b_sharpPSubset_PP_110 h

/-- LATTICE EDGE: `SharpPEqFP43 → SharpPSubsetFP40`. -/
theorem imp_SharpPEqFP43_SharpPSubsetFP40_110  (h : SharpPEqFP43) : SharpPSubsetFP40 :=
  h

/-- LATTICE EDGE: `HalfCertShape k → EQMemP48`. -/
theorem imp_HalfCertShape_EQMemP48_110 {k : ℕ} (h : HalfCertShape k) : EQMemP48 :=
  b_PP_EQMemP48_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → PPSubsetPCeqP48`. -/
theorem imp_HalfCertShape_PPSubsetPCeqP48_110 {k : ℕ} (h : HalfCertShape k) : PPSubsetPCeqP48 :=
  b_PP_bridge_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → thresholdComparisonEQ49`. -/
theorem imp_HalfCertShape_thresholdComparisonEQ49_110 {k : ℕ} (h : HalfCertShape k) : thresholdComparisonEQ49 :=
  (pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp (b_PP_bridge_110 (b_HalfCertShape_PP_110 h)))

/-- LATTICE EDGE: `HalfCertShape k → FingerprintBridge108`. -/
theorem imp_HalfCertShape_FingerprintBridge108_110 {k : ℕ} (h : HalfCertShape k) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → PEqNP40`. -/
theorem imp_HalfCertShape_PEqNP40_110 {k : ℕ} (h : HalfCertShape k) : PEqNP40 :=
  b_PP_PEqNP40_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → hPP110`. -/
theorem imp_HalfCertShape_hPP_110 {k : ℕ} (h : HalfCertShape k) : hPP110 :=
  b_PP_hPP_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → PPEqP43`. -/
theorem imp_HalfCertShape_PPEqP43_110 {k : ℕ} (h : HalfCertShape k) : PPEqP43 :=
  b_HalfCertShape_PP_110 h

/-- LATTICE EDGE: `HalfCertShape k → SharpPSubsetFP40`. -/
theorem imp_HalfCertShape_SharpPSubsetFP40_110 {k : ℕ} (h : HalfCertShape k) : SharpPSubsetFP40 :=
  b_PP_sharpPSubset_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `HalfCertShape k → SharpPEqFP43`. -/
theorem imp_HalfCertShape_SharpPEqFP43_110 {k : ℕ} (h : HalfCertShape k) : SharpPEqFP43 :=
  b_PP_sharpPSubset_110 (b_HalfCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → EQMemP48`. -/
theorem imp_ExactCertShape_EQMemP48_110 {k : ℕ} (h : ExactCertShape k) : EQMemP48 :=
  b_PP_EQMemP48_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → PPSubsetPCeqP48`. -/
theorem imp_ExactCertShape_PPSubsetPCeqP48_110 {k : ℕ} (h : ExactCertShape k) : PPSubsetPCeqP48 :=
  b_PP_bridge_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → thresholdComparisonEQ49`. -/
theorem imp_ExactCertShape_thresholdComparisonEQ49_110 {k : ℕ} (h : ExactCertShape k) : thresholdComparisonEQ49 :=
  (pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp (b_PP_bridge_110 (b_ExactCertShape_PP_110 h)))

/-- LATTICE EDGE: `ExactCertShape k → FingerprintBridge108`. -/
theorem imp_ExactCertShape_FingerprintBridge108_110 {k : ℕ} (h : ExactCertShape k) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → PEqNP40`. -/
theorem imp_ExactCertShape_PEqNP40_110 {k : ℕ} (h : ExactCertShape k) : PEqNP40 :=
  b_PP_PEqNP40_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → hPP110`. -/
theorem imp_ExactCertShape_hPP_110 {k : ℕ} (h : ExactCertShape k) : hPP110 :=
  b_PP_hPP_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → PPEqP43`. -/
theorem imp_ExactCertShape_PPEqP43_110 {k : ℕ} (h : ExactCertShape k) : PPEqP43 :=
  b_ExactCertShape_PP_110 h

/-- LATTICE EDGE: `ExactCertShape k → SharpPSubsetFP40`. -/
theorem imp_ExactCertShape_SharpPSubsetFP40_110 {k : ℕ} (h : ExactCertShape k) : SharpPSubsetFP40 :=
  b_PP_sharpPSubset_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `ExactCertShape k → SharpPEqFP43`. -/
theorem imp_ExactCertShape_SharpPEqFP43_110 {k : ℕ} (h : ExactCertShape k) : SharpPEqFP43 :=
  b_PP_sharpPSubset_110 (b_ExactCertShape_PP_110 h)

/-- LATTICE EDGE: `PPSubsetPCeqP48 → thresholdComparisonEQ49`. -/
theorem imp_PPSubsetPCeqP48_thresholdComparisonEQ49_110  (h : PPSubsetPCeqP48) : thresholdComparisonEQ49 :=
  pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp h

/-- LATTICE EDGE: `thresholdComparisonEQ49 → PPSubsetPCeqP48`. -/
theorem imp_thresholdComparisonEQ49_PPSubsetPCeqP48_110  (h : thresholdComparisonEQ49) : PPSubsetPCeqP48 :=
  pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mpr h

/-- LATTICE EDGE: `FingerprintBridge108 → EQMemP48`. -/
theorem imp_FingerprintBridge108_EQMemP48_110  (h : FingerprintBridge108) : EQMemP48 :=
  b_FingerprintBridge108_EQMemP48_110 h


/-- CONDITIONAL EQUIVALENCE (not an unconditional edge): under `EQMemP48`,
    `PPEqP43 ↔ PPSubsetPCeqP48`. -/
theorem eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110 (hEQ : EQMemP48) :
    PPEqP43 ↔ PPSubsetPCeqP48 :=
  pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48 hEQ

/-- CONDITIONAL EQUIVALENCE inherited by `FingerprintBridge108`. -/
theorem fingerprintBridge108_imp_pPEqP43_iff_pPSubsetPCeqP48_110
    (h : FingerprintBridge108) : PPEqP43 ↔ PPSubsetPCeqP48 :=
  eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110 (b_FingerprintBridge108_EQMemP48_110 h)

/-- THE EXACT SANDWICH of `FingerprintBridge108`: it is `EQMemP48` plus the
    conditional equivalence, NOT `EQMemP48 ∧ PPSubsetPCeqP48`. -/
theorem fingerprintBridge108_sandwich_110 (h : FingerprintBridge108) :
    EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48) :=
  ⟨b_FingerprintBridge108_EQMemP48_110 h,
    fingerprintBridge108_imp_pPEqP43_iff_pPSubsetPCeqP48_110 h⟩

/-- `ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40` (tierc-40:149). -/
theorem hAbs_iff_not_sharpPSubsetFP40_110 :
    ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40 :=
  valiantReceiptAbsence36_iff_not_sharpPSubsetFP40

/-- `hAbs → ¬ PPEqP43` (compound negation, not a positive edge). -/
theorem hAbs_imp_not_pPEqP43_110 (hAbs : ValiantReceiptAbsence36) : ¬ PPEqP43 :=
  fun hQ => hAbs_iff_not_sharpPSubsetFP40_110.mp hAbs (b_PP_sharpPSubset_110 hQ)

/-- `EQMemP48 → hAbs → ¬ PPSubsetPCeqP48`: the named bridge is incompatible
    with `hAbs` once exact equality is available (frontier-unlimited-108's
    conditional hAbs refutation, unbundled). -/
theorem eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110 (hEQ : EQMemP48)
    (hAbs : ValiantReceiptAbsence36) : ¬ PPSubsetPCeqP48 :=
  fun hB => hAbs_imp_not_pPEqP43_110 hAbs (b_EQMemP48_bridge_PP_110 hEQ hB)

/-- `hPP110 → ¬ (PEqNP40 ∧ ValiantReceiptAbsence36)` (compound negation). -/
theorem hPP110_imp_not_PEqNP40_and_hAbs_110 (hPP : hPP110) :
    ¬ (PEqNP40 ∧ ValiantReceiptAbsence36) := by
  rintro ⟨hP, hAbs⟩
  exact hAbs_imp_not_pPEqP43_110 hAbs (hPP hP)

/-- COMPOUND EXPLOSION (not a pairwise edge): `hAbs ∧ PPEqP43 → False`. -/
theorem hAbs_and_pPEqP43_explosion_110 (hAbs : ValiantReceiptAbsence36)
    (hQ : PPEqP43) : False :=
  hAbs_imp_not_pPEqP43_110 hAbs hQ

end ImplicationLattice110

section EqualityVsOrderGap

/-- EXACT MINIMAL RELATION of the plain order predicate: `EQMemP48 ∧
    OrderPredicate110 ↔ PPEqP43`, with `PPEqP43 → FingerprintBridge108`
    and `FingerprintBridge108 → EQMemP48`. The reverse
    `FingerprintBridge108 → OrderPredicate110` is NOT derivable: the
    canonical fingerprint is an injective equality-only scalar with no
    monotonicity requirement. -/
theorem eqMemP48_and_orderPredicate110_iff_pPEqP43 :
    EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43 := by
  constructor
  · rintro ⟨_, hOrd⟩
    exact orderPredicate110_iff_pPEqP43.mp hOrd
  · intro hQ
    exact ⟨b_PP_EQMemP48_110 hQ, orderPredicate110_iff_pPEqP43.mpr hQ⟩

/-- `EQMemP48 ∧ OrderPredicate110 → FingerprintBridge108` (kernel-receipted
    sufficient link, no tolerance widening [A]). -/
theorem eqMemP48_and_orderPredicate110_imp_fingerprintBridge108
    (h : EQMemP48 ∧ OrderPredicate110) : FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 ((eqMemP48_and_orderPredicate110_iff_pPEqP43).1 h)

/-- `OrderPredicate110 → FingerprintBridge108` (order alone already implies
    `PPEqP43`, hence equality and the canonical fingerprint). -/
theorem orderPredicate110_imp_fingerprintBridge108 (hOrd : OrderPredicate110) :
    FingerprintBridge108 :=
  b_PP_FingerprintBridge108_110 (orderPredicate110_iff_pPEqP43.mp hOrd)

/-- ARITHMETIC FAILING TERM reproducing unlimited_108 compile 1's `omega`
    counterexamples: from `lo + 2^(j-1) ≤ s < lo + 2^j`, equality to the
    lower endpoint `s = lo + 2^(j-1)` is NOT forced for any `j ≥ 2`. -/
theorem eqOnly_halving_failing_term {lo j : ℕ} (hj : 2 ≤ j) :
    ∃ s : ℕ, lo + 2 ^ (j - 1) ≤ s ∧ s < lo + 2 ^ j ∧ s ≠ lo + 2 ^ (j - 1) := by
  refine ⟨lo + 2 ^ (j - 1) + 1, by omega, ?_, by omega⟩
  have hj' : j = (j - 1) + 1 := by omega
  have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by
    conv_lhs => rw [hj', pow_succ]
  have htwo : 2 ≤ 2 ^ (j - 1) := by
    have hmono : 2 ^ 1 ≤ 2 ^ (j - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using hmono
  rw [hpow]
  omega

/-- CONCRETE INSTANCE of the compile-1 `omega` counterexample (`lo = 0`,
    `j = 2`, `s = 3`): `2 ≤ 3 < 4` and `3 ≠ 2`. -/
theorem eqOnly_halving_omega_counterexample :
    0 + 2 ^ (2 - 1) ≤ 3 ∧ 3 < 0 + 2 ^ 2 ∧ 3 ≠ 0 + 2 ^ (2 - 1) := by
  norm_num

/-- `2^(j-1) < 2^j` for `j ≥ 2`. -/
theorem two_pow_pred_lt_two_pow_110 {j : ℕ} (hj : 2 ≤ j) :
    2 ^ (j - 1) < 2 ^ j := by
  have hj' : j = (j - 1) + 1 := by omega
  have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by
    conv_lhs => rw [hj', pow_succ]
  have hpos : 0 < 2 ^ (j - 1) := pow_pos (by norm_num) _
  rw [hpow]
  omega

/-- GENERAL ADVERSARY LEMMA (pure finite arithmetic, no named atom): any
    Boolean `D` whose value is determined by `< 2^(j-1) - 1` exact equality
    queries `s = K` cannot decide the halving predicate
    `lo + 2^(j-1) ≤ s` on `[lo, lo + 2^j)`. This is the exact information
    content of an equality-only `#SAT` oracle [A]: it supplies the tie
    `SharpSAT C = K`, but NO deterministic choice of half. -/
theorem eqOnly_adversary_no_halving {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ)
    (hcard : Q.length + 2 ≤ 2 ^ (j - 1)) (D : ℕ → Bool)
    (hD : ∀ s t : ℕ, (∀ K ∈ Q, (s = K ↔ t = K)) → D s = D t) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x)) := by
  intro hdec
  let U := Finset.Ico (lo + 2 ^ (j - 1)) (lo + 2 ^ j)
  let L := Finset.Ico lo (lo + 2 ^ (j - 1))
  let F := Q.toFinset
  have hj' : j = (j - 1) + 1 := by omega
  have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by
    conv_lhs => rw [hj', pow_succ]
  have hUcard : U.card = 2 ^ (j - 1) := by
    simp only [U, Nat.card_Ico]
    omega
  have hLcard : L.card = 2 ^ (j - 1) := by
    simp only [L, Nat.card_Ico]
    omega
  have hFcard : F.card ≤ Q.length := List.toFinset_card_le Q
  have hUdiff : 0 < (U \ F).card := by
    rw [Finset.card_sdiff]
    have hint₁ : (F ∩ U).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
    have hint₂ : (U ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hLdiff : 0 < (L \ F).card := by
    rw [Finset.card_sdiff]
    have hint₁ : (F ∩ L).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
    have hint₂ : (L ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨s, hsUdiff⟩ := Finset.card_pos.mp hUdiff
  obtain ⟨t, htLdiff⟩ := Finset.card_pos.mp hLdiff
  have hsU : s ∈ U := (Finset.mem_sdiff.mp hsUdiff).1
  have hsF : s ∉ F := (Finset.mem_sdiff.mp hsUdiff).2
  have htL : t ∈ L := (Finset.mem_sdiff.mp htLdiff).1
  have htF : t ∉ F := (Finset.mem_sdiff.mp htLdiff).2
  have hs_bounds : lo ≤ s ∧ s < lo + 2 ^ j := by
    have hs' := Finset.mem_Ico.mp hsU
    exact ⟨by omega, hs'.2⟩
  have ht_bounds : lo ≤ t ∧ t < lo + 2 ^ j := by
    have ht' := Finset.mem_Ico.mp htL
    have hlt := two_pow_pred_lt_two_pow_110 hj
    exact ⟨ht'.1, by omega⟩
  have hst : D s = D t := hD s t (by
    intro K hK
    have hsK : s ≠ K := by
      intro heq
      exact hsF (by simpa [F, heq] using (List.mem_toFinset.mpr hK))
    have htK : t ≠ K := by
      intro heq
      exact htF (by simpa [F, heq] using (List.mem_toFinset.mpr hK))
    simp [hsK, htK])
  have hsTrue : D s = true :=
    (hdec s hs_bounds.1 hs_bounds.2).2 (Finset.mem_Ico.mp hsU).1
  have htFalse : D t = false := by
    apply Bool.eq_false_iff.mpr
    intro htTrue
    have htge := (hdec t ht_bounds.1 ht_bounds.2).1 htTrue
    have htlt := (Finset.mem_Ico.mp htL).2
    omega
  rw [hsTrue, htFalse] at hst
  contradiction

/-- EXACT MINIMAL-RELATION SUMMARY: `EQMemP48` supplies a tie predicate
    (`sharpSATExact_mem_PWithOracle_EQOracle48`) but no order; adding
    `OrderPredicate110` yields `PPEqP43` and `FingerprintBridge108`;
    `FingerprintBridge108` returns only `EQMemP48` plus the conditional
    equivalence `PPEqP43 ↔ PPSubsetPCeqP48`. -/
theorem minimal_order_relation_summary_110 :
    (EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43) ∧
    (EQMemP48 ∧ OrderPredicate110 → FingerprintBridge108) ∧
    (FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)) :=
  ⟨eqMemP48_and_orderPredicate110_iff_pPEqP43,
    eqMemP48_and_orderPredicate110_imp_fingerprintBridge108,
    fingerprintBridge108_sandwich_110⟩

end EqualityVsOrderGap

section PinnedVsUnpinnedEpsilonNet

/-- `StrictMajorityAtPolynomial108 p k` entails the count bound at `p`
    (its first conjunct). -/
theorem strictMajorityAtPolynomial108_imp_countBound_110 {p : Polynomial ℕ} {k : ℕ}
    (h : StrictMajorityAtPolynomial108 p k) :
    ∀ C : CNF ℕ, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length := h.1

/-- FROM `PPEqP43` (equivalently `OrderPredicate110`), a pinned strict-majority
    comparator exists at SOME degree and SOME polynomial: degree-indexed
    `HalfCertShape` gives `StrictMajorityAtDeg108`, which is definitionally
    `∃ p k, StrictMajorityAtPolynomial108 p k` once the count bound is
    included. -/
theorem exists_strictMajorityAtPolynomial108_of_pPEqP43_110 (hQ : PPEqP43) :
    ∃ (p : Polynomial ℕ) (k : ℕ), StrictMajorityAtPolynomial108 p k := by
  obtain ⟨k', hH⟩ := pPEqP43_imp_exists_halfCertShape hQ
  obtain ⟨k'', p, D, hDdeg, hp, hDcorr⟩ := strictMajorityAtDeg108_of_halfCertShape hH
  exact ⟨p, k'', hp, D, hDdeg, hDcorr⟩

/-- PINNED AT ANY COUNT BOUND `p`: `HalfCertShape k'` yields a comparator at
    `p + 1` (no subtraction in the threshold: `2^(p+1) < 2*s ↔ 2^p + 1 ≤ s`).
    This is the exact non-degenerate bridge from the named half-certificate
    to `StrictMajorityAtPolynomial108`. -/
theorem strictMajorityAtPolynomial108_succ_of_halfCertShape_110
    {p : Polynomial ℕ} {k' : ℕ} (hp : ∀ C : CNF ℕ, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length)
    (h : HalfCertShape k') :
    ∃ k : ℕ, StrictMajorityAtPolynomial108 (p + 1) k := by
  obtain ⟨D, hDdeg, hDcorr, _⟩ := h
  let qOf : CNF ℕ → ℕ := fun C => 2 ^ p.eval (encCNF C).length + 1
  have hpEval : ComputableInPolyTime (fun C : CNF ℕ => p.eval (encCNF C).length)
      encCNF encUnary := by fun_prop
  have hqpt : ComputableInPolyTime qOf encCNF encNat := by
    dsimp only [qOf]
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_two_pow.comp hpEval) (ComputableInPolyTime.const 1)
  have hpair : ComputableInPolyTime (fun C : CNF ℕ => (C, qOf C))
      encCNF (encProd encCNF encNat) :=
    (ComputableInPolyTime.id' : ComputableInPolyTime (fun C : CNF ℕ => C) encCNF encCNF).prod hqpt
  have hmaj : ComputableInPolyTime (fun C : CNF ℕ => D (C, qOf C)) encCNF encBool :=
    (computableInPolyDeg_imp_polyTime hDdeg).comp hpair
  obtain ⟨k, hk⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hmaj
  refine ⟨k, ?_, (fun C => D (C, qOf C)), hk, ?_⟩
  · intro C
    simp only [Polynomial.eval_add, Polynomial.eval_one, pow_succ]
    calc
      SharpSAT C ≤ 2 ^ p.eval (encCNF C).length := hp C
      _ ≤ 2 ^ p.eval (encCNF C).length * 2 :=
        Nat.le_mul_of_pos_right _ (by norm_num)
  · intro C
    rw [Polynomial.eval_add, Polynomial.eval_one]
    change D (C, qOf C) = true ↔ 2 ^ (p.eval (encCNF C).length + 1) < 2 * SharpSAT C
    rw [hDcorr C (qOf C)]
    dsimp only [qOf]
    rw [pow_succ]
    constructor
    · intro hle
      nlinarith [Nat.mul_le_mul_left 2 hle]
    · intro hlt
      omega

/-- THE PINNED BRIDGE: `PPSubsetPCeqP48` together with `EQMemP48` (equivalently
    `FingerprintBridge108` together with `PPSubsetPCeqP48`) yields a pinned
    strict-majority comparator; neither ingredient alone does. -/
theorem fingerprintBridge108_and_pPSubsetPCeqP48_imp_exists_strictMajority_110
    (hFP : FingerprintBridge108) (hB : PPSubsetPCeqP48) :
    ∃ (p : Polynomial ℕ) (k : ℕ), StrictMajorityAtPolynomial108 p k :=
  exists_strictMajorityAtPolynomial108_of_pPEqP43_110
    (b_EQMemP48_bridge_PP_110 (b_FingerprintBridge108_EQMemP48_110 hFP) hB)

/-- `LooseSatBound110 (q + 1)` for the `SharpP.exists_le_two_pow` bound `q`:
    this is exactly why the unpinned witness `p := q + 1, D := false` works
    vacuously (slack factor ≥ 2 for every CNF). -/
theorem looseSatBound110_of_q_plus_one {q : Polynomial ℕ}
    (hq : ∀ C : CNF ℕ, SharpSAT C ≤ 2 ^ q.eval (encCNF C).length) :
    LooseSatBound110 (q + 1) := by
  intro C
  have hpe : (q + 1).eval (encCNF C).length = q.eval (encCNF C).length + 1 := by simp
  rw [hpe, pow_succ]
  nlinarith [Nat.mul_le_mul_left 2 (hq C)]

/-- `D := false` satisfies the strict-majority equivalence iff `p` is a
    LOOSE bound (`LooseSatBound110 p`), i.e. slack ≥ factor 2 everywhere. -/
theorem const_false_comparator_iff_looseSatBound110 (p : Polynomial ℕ) :
    (∀ C : CNF ℕ, ((fun _ : CNF ℕ => false) C = true ↔
      2 ^ p.eval (encCNF C).length < 2 * SharpSAT C)) ↔ LooseSatBound110 p := by
  constructor
  · intro h C
    have hn : ¬ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C := by
      intro hp
      have hf : (false : Bool) = true := (h C).2 hp
      cases hf
    omega
  · intro hl C
    constructor
    · intro hfalse
      cases hfalse
    · intro hp
      have := hl C
      omega

/-- UNPINNED DEGENERATE WITNESS: at a loose bound `p`, the constant-false
    comparator has degree 0 (hence any degree `k`) and satisfies
    `StrictMajorityAtPolynomial108 p k` with zero `#SAT` content. -/
theorem strictMajorityAtPolynomial108_const_false_of_loose
    (p : Polynomial ℕ) (k : ℕ) (hl : LooseSatBound110 p) :
    StrictMajorityAtPolynomial108 p k := by
  refine ⟨?_, (fun _ : CNF ℕ => false),
    (computableInPolyDeg_zero_of_const encCNF encBool false).mono (Nat.zero_le k), ?_⟩
  · intro C
    have := hl C
    omega
  · exact (const_false_comparator_iff_looseSatBound110 p).2 hl

/-- PINNED TIGHT-BOUND IMPOSSIBILITY (deliverable 3): once `p` is pinned to a
    TIGHT `#SAT` bound (`TightSatBound110 p`, i.e. a count bound with some CNF
    in the upper half `2^p.eval < 2*#SAT`), NO valid comparator can be
    constantly false. In particular the degenerate `p := q + 1, D := false`
    witness is impossible at a tight pinned `p`. -/
theorem pinned_tightSatBound110_excludes_const_false {p : Polynomial ℕ}
    (hT : TightSatBound110 p) :
    ∀ D : CNF ℕ → Bool,
      (∀ C : CNF ℕ, D C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C) →
      ∃ C : CNF ℕ, D C = true := by
  obtain ⟨_, C, hC⟩ := hT
  intro D hD
  exact ⟨C, (hD C).2 hC⟩

/-- COROLLARY: at a tight pinned `p`, `D := false` does NOT satisfy the
    strict-majority equivalence, i.e. `¬ LooseSatBound110 p`. -/
theorem tightSatBound110_imp_not_looseSatBound110 {p : Polynomial ℕ}
    (hT : TightSatBound110 p) : ¬ LooseSatBound110 p := by
  intro hl
  obtain ⟨_, C, hC⟩ := hT
  have := hl C
  omega

/-- ZERO-TOLERANCE ESTIMATOR AT A TIGHT PINNED `p` HAS A POSITIVE SIGN:
    with fixed tolerance `E = 0` ([A], no re-widening), any estimator of
    `2*#SAT C - 2^p.eval` is strictly positive at the tight witness, so a
    sign-exact `D` must output `true` there and cannot be `false`. -/
theorem pinned_zero_tolerance_estimator_positive {p : Polynomial ℕ}
    (hT : TightSatBound110 p) (A : CNF ℕ → ℤ)
    (hA : ∀ C : CNF ℕ, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) :
    ∃ C : CNF ℕ, 0 < A C := by
  obtain ⟨_, C, hC⟩ := hT
  refine ⟨C, ?_⟩
  have hEq : A C = 2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ) := by
    have hc := hA C
    rw [abs_le] at hc
    omega
  rw [hEq]
  have hlt : ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ) < 2 * (SharpSAT C : ℤ) := by
    exact_mod_cast hC
  omega

/-- PINNED SIGN-EXACTNESS AT ZERO TOLERANCE IS NON-VACUOUS at a tight bound:
    the comparator produced by `EpsilonNetHalfSign101_pinned_signExact 0 k`
    has a true output, hence cannot be the degenerate `D := false`. -/
theorem pinned_signExact_zero_tolerance_nonvacuous (k : ℕ)
    (hpin : EpsilonNetHalfSign101_pinned_signExact 0 k)
    (p : Polynomial ℕ) (hT : TightSatBound110 p)
    (A : CNF ℕ → ℤ) (hAdeg : ComputableInPolyDeg k A encCNF encIntBin)
    (hA0 : ∀ C : CNF ℕ, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) :
    ∃ D : CNF ℕ → Bool,
      ComputableInPolyDeg k D encCNF encBool ∧
      (∀ C : CNF ℕ, D C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C) ∧
      ∃ C : CNF ℕ, D C = true := by
  have hsm : StrictMajorityAtPolynomial108 p k := hpin p A hAdeg hA0 hT.1
  obtain ⟨_, D, hDdeg, hDcorr⟩ := hsm
  exact ⟨D, hDdeg, hDcorr, pinned_tightSatBound110_excludes_const_false hT D hDcorr⟩

/-- RELATION SUMMARY for `StrictMajorityAtPolynomial108 p k`:
    it is strictly weaker than `OrderPredicate110` / `PPEqP43` /
    `PPSubsetPCeqP48` (one pinned threshold only, no free `q`, no binary
    search), and strictly stronger than the unpinned degenerate shape
    `StrictMajorityAtDeg108 k` once `p` is tight. Neither `StrictMajorityAtPolynomial108 p k
    → PPSubsetPCeqP48` nor `FingerprintBridge108 → ∃ p k,
    StrictMajorityAtPolynomial108 p k` is derivable in `closure(Γ110)`. -/
theorem pinned_vs_unpinned_relation_summary_110 :
    (PPEqP43 → ∃ (p : Polynomial ℕ) (k : ℕ), StrictMajorityAtPolynomial108 p k) ∧
    (FingerprintBridge108 → PPSubsetPCeqP48 →
      ∃ (p : Polynomial ℕ) (k : ℕ), StrictMajorityAtPolynomial108 p k) ∧
    (∀ (p : Polynomial ℕ) (k : ℕ) (hl : LooseSatBound110 p),
      StrictMajorityAtPolynomial108 p k) ∧
    (∀ (p : Polynomial ℕ), TightSatBound110 p →
      ∀ D : CNF ℕ → Bool,
        (∀ C : CNF ℕ, D C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C) →
        ∃ C : CNF ℕ, D C = true) :=
  ⟨exists_strictMajorityAtPolynomial108_of_pPEqP43_110,
    fingerprintBridge108_and_pPSubsetPCeqP48_imp_exists_strictMajority_110,
    fun p k hl => strictMajorityAtPolynomial108_const_false_of_loose p k hl,
    fun p hT => pinned_tightSatBound110_excludes_const_false hT⟩

end PinnedVsUnpinnedEpsilonNet

/-- ROOM LEDGER: the sole remaining unpaid named ingredient is
    `PPSubsetPCeqP48` ≡ `thresholdComparisonEQ49`; `OrderPredicate110` is the
    explicit ordinary-term order predicate that is NOT supplied by
    `EQMemP48` (adversary lemma `eqOnly_adversary_no_halving`). -/
theorem threshold110_ledger :
    ClosureGamma110 ∧
    (EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43) ∧
    (EQMemP48 → (PPEqP43 ↔ PPSubsetPCeqP48)) ∧
    (FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)) ∧
    (PPSubsetPCeqP48 ↔ thresholdComparisonEQ49) := by
  exact ⟨closureGamma110, eqMemP48_and_orderPredicate110_iff_pPEqP43,
    eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110,
    fingerprintBridge108_sandwich_110,
    pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110⟩

section Calibration

#print axioms closureGamma110
#print axioms b_PP_sharpPSubset_110
#print axioms b_sharpPSubset_PP_110
#print axioms sharpPSubsetFP40_iff_sharpPEqFP43_110
#print axioms pPEqP43_iff_sharpPEqFP43_110
#print axioms b_PP_EQMemP48_110
#print axioms b_PP_bridge_110
#print axioms pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110
#print axioms b_EQMemP48_bridge_PP_110
#print axioms b_PP_FingerprintBridge108_110
#print axioms b_PP_PEqNP40_110
#print axioms b_PP_hPP_110
#print axioms orderPredicate110_iff_exists_halfCertShape
#print axioms orderPredicate110_iff_pPEqP43
#print axioms b_HalfCertShape_PP_110
#print axioms b_ExactCertShape_PP_110
#print axioms b_FingerprintBridge108_EQMemP48_110
#print axioms hPP110_iff_PEqNP_imp_PPEqP43
#print axioms eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110
#print axioms fingerprintBridge108_imp_pPEqP43_iff_pPSubsetPCeqP48_110
#print axioms fingerprintBridge108_sandwich_110
#print axioms hAbs_iff_not_sharpPSubsetFP40_110
#print axioms hAbs_imp_not_pPEqP43_110
#print axioms eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110
#print axioms hPP110_imp_not_PEqNP40_and_hAbs_110
#print axioms hAbs_and_pPEqP43_explosion_110
#print axioms eqMemP48_and_orderPredicate110_iff_pPEqP43
#print axioms eqMemP48_and_orderPredicate110_imp_fingerprintBridge108
#print axioms orderPredicate110_imp_fingerprintBridge108
#print axioms eqOnly_halving_failing_term
#print axioms eqOnly_halving_omega_counterexample
#print axioms two_pow_pred_lt_two_pow_110
#print axioms eqOnly_adversary_no_halving
#print axioms minimal_order_relation_summary_110
#print axioms strictMajorityAtPolynomial108_imp_countBound_110
#print axioms exists_strictMajorityAtPolynomial108_of_pPEqP43_110
#print axioms strictMajorityAtPolynomial108_succ_of_halfCertShape_110
#print axioms fingerprintBridge108_and_pPSubsetPCeqP48_imp_exists_strictMajority_110
#print axioms looseSatBound110_of_q_plus_one
#print axioms const_false_comparator_iff_looseSatBound110
#print axioms strictMajorityAtPolynomial108_const_false_of_loose
#print axioms pinned_tightSatBound110_excludes_const_false
#print axioms tightSatBound110_imp_not_looseSatBound110
#print axioms pinned_zero_tolerance_estimator_positive
#print axioms pinned_signExact_zero_tolerance_nonvacuous
#print axioms pinned_vs_unpinned_relation_summary_110
#print axioms imp_PPEqP43_EQMemP48_110
#print axioms imp_PPEqP43_PPSubsetPCeqP48_110
#print axioms imp_PPEqP43_thresholdComparisonEQ49_110
#print axioms imp_PPEqP43_FingerprintBridge108_110
#print axioms imp_PPEqP43_PEqNP40_110
#print axioms imp_PPEqP43_hPP_110
#print axioms imp_PPEqP43_SharpPSubsetFP40_110
#print axioms imp_PPEqP43_SharpPEqFP43_110
#print axioms imp_SharpPSubsetFP40_EQMemP48_110
#print axioms imp_SharpPSubsetFP40_PPSubsetPCeqP48_110
#print axioms imp_SharpPSubsetFP40_thresholdComparisonEQ49_110
#print axioms imp_SharpPSubsetFP40_FingerprintBridge108_110
#print axioms imp_SharpPSubsetFP40_PEqNP40_110
#print axioms imp_SharpPSubsetFP40_hPP_110
#print axioms imp_SharpPSubsetFP40_PPEqP43_110
#print axioms imp_SharpPSubsetFP40_SharpPEqFP43_110
#print axioms imp_SharpPEqFP43_EQMemP48_110
#print axioms imp_SharpPEqFP43_PPSubsetPCeqP48_110
#print axioms imp_SharpPEqFP43_thresholdComparisonEQ49_110
#print axioms imp_SharpPEqFP43_FingerprintBridge108_110
#print axioms imp_SharpPEqFP43_PEqNP40_110
#print axioms imp_SharpPEqFP43_hPP_110
#print axioms imp_SharpPEqFP43_PPEqP43_110
#print axioms imp_SharpPEqFP43_SharpPSubsetFP40_110
#print axioms imp_HalfCertShape_EQMemP48_110
#print axioms imp_HalfCertShape_PPSubsetPCeqP48_110
#print axioms imp_HalfCertShape_thresholdComparisonEQ49_110
#print axioms imp_HalfCertShape_FingerprintBridge108_110
#print axioms imp_HalfCertShape_PEqNP40_110
#print axioms imp_HalfCertShape_hPP_110
#print axioms imp_HalfCertShape_PPEqP43_110
#print axioms imp_HalfCertShape_SharpPSubsetFP40_110
#print axioms imp_HalfCertShape_SharpPEqFP43_110
#print axioms imp_ExactCertShape_EQMemP48_110
#print axioms imp_ExactCertShape_PPSubsetPCeqP48_110
#print axioms imp_ExactCertShape_thresholdComparisonEQ49_110
#print axioms imp_ExactCertShape_FingerprintBridge108_110
#print axioms imp_ExactCertShape_PEqNP40_110
#print axioms imp_ExactCertShape_hPP_110
#print axioms imp_ExactCertShape_PPEqP43_110
#print axioms imp_ExactCertShape_SharpPSubsetFP40_110
#print axioms imp_ExactCertShape_SharpPEqFP43_110
#print axioms imp_PPSubsetPCeqP48_thresholdComparisonEQ49_110
#print axioms imp_thresholdComparisonEQ49_PPSubsetPCeqP48_110
#print axioms imp_FingerprintBridge108_EQMemP48_110
#print axioms threshold110_ledger

end Calibration

end FrontierThreshold110
