/-
  ROOM newatom_103 -- NEW-ATOM-CANDIDATE (3) + EXHAUSTIVE 21 SWEEP.
  MODE: grounded. Sole imports: the ten in-repo kernel-graded batch files
  FrontierKernelSweep101_b01_repaired .. FrontierKernelSweep101_b10
  (their common transitive cone is FrontierTranslation95 -> FrontierTierC49).

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma103 :=
  FrontierTierC49.ClosureGamma49, witnessed by closureGamma103 with no added
  constant. The universe outside closure(Gamma103) is unclosed and a compound
  of infinity; no statement about it is asserted.

  SLIDERULE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s per batch file
  under lean-build-slot.ps1 -Owner newatom-103; no re-widening; refusal
  refusal_runtime_budget_103 booked on overrun with exact errors and no 4th
  compile. Monty-Hall fractional coverage ([B]) is search only, never a proof
  obligation. Two independent moves ([C]): UNBUNDLE the compound residue
  EQMemP48 -> exists k, X k into the two named errors (i) EQMemP48 itself and
  (ii) the deterministic threshold step thresholdComparisonEQ49 /
  PPSubsetPCeqP48; IMPORT the in-repo Lemma 17.7 binary-search receipt only
  for the explicitly assumed named bridge. Neither move is collapsed into the
  other and no named atom is baked into any field-native def (anti-alias rule).

  RESULT (single-face wins, no hAbs or hPP inhabitant, no smuggled hypothesis):
  (1) hPP face, unconditional in closure(Gamma103): EpsilonNetHalfSign101 0 k
      -> PPEqP43 (and -> exists k', HalfCertShape k'), via exact count recovery
      at zero additive tolerance [A].
  (2) hAbs face, conditional: ValiantReceiptAbsence36 refutes
      EpsilonNetHalfSign101 0 k unconditionally in closure, and refutes every
      fingerprint candidate under the named bridge PPSubsetPCeqP48.
  (3) Every one of the 20 fingerprint-shaped unpaid_reverse obligations is
      constructively proved under the two named banked obligations
      (EQMemP48, PPSubsetPCeqP48), via Lemma 17.7 and an explicit
      canonical SharpSAT integer fingerprint. No unconditional P=NP or
      P!=NP claim; hAbs and hPP are never inhabited and never used as
      hypotheses of a proved bridge.
-/
import FrontierKernelSweep101_b01_repaired
import FrontierKernelSweep101_b02
import FrontierKernelSweep101_b03_repaired
import FrontierKernelSweep101_b04
import FrontierKernelSweep101_b05
import FrontierKernelSweep101_b06_repaired
import FrontierKernelSweep101_b07
import FrontierKernelSweep101_b08
import FrontierKernelSweep101_b09
import FrontierKernelSweep101_b10

namespace FrontierNewAtom103

open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC42
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for room newatom_103. -/
def ClosureGamma103 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF `ClosureGamma103`: no hypothesis, no added constant. -/
theorem closureGamma103 : ClosureGamma103 :=
  FrontierTierC49.closureGamma49

/-- BOOKED REFUSAL TAG ([A]): `refusal_runtime_budget_103`, declared as a
    formal condition per room, NEVER INHABITED; used only if the fixed
    3 x 180 s sliderule is exhausted, with no 4th compile. -/
def refusal_runtime_budget_103 : Prop :=
  ¬ ClosureGamma103

end ClosureDeclaration

section CoreEngine

/-- GENERIC CANONICAL FINGERPRINT KERNEL (not a field-native candidate def):
    a degree-`k` integer scalar with polynomial exponential magnitude that is
    injective on `#SAT` values. Every fingerprint-shaped NEW-ATOM-CANDIDATE
    contains this kernel plus inert field-native bookkeeping. -/
def CanonicalFingerprint103 (k : ℕ) : Prop :=
  ∃ (score : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k score encCNF encIntBin ∧
    (∀ C, |score C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, score C = score C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (IMPORT, [C]): `HalfCertShape k` (named banked obligation)
    yields the canonical fingerprint `C ↦ (SharpSAT C : ℤ)` at some degree
    `k'` by Lemma 17.7 (`halfCertShape_imp_sharpPEqFP43`) and the `#P`
    polynomial bound `SharpP.exists_le_two_pow`. No `hAbs`/`hPP` used. -/
theorem canonicalFingerprint103_of_halfCertShape {k : ℕ} (h : HalfCertShape k) :
    ∃ k' : ℕ, CanonicalFingerprint103 k' := by
  have hSharp : SharpPEqFP43 := FrontierTierC46.halfCertShape_imp_sharpPEqFP43 h
  have hSAT : ComputableInPolyTime SharpSAT encCNF encNat :=
    (hSharp encCNF SharpSAT).1 (CookLevin.SharpSAT_sharpPComplete.1 : SharpSAT ∈ SharpP encCNF)
  obtain ⟨q, hq⟩ := SharpP.exists_le_two_pow
    (CookLevin.SharpSAT_sharpPComplete.1 : SharpSAT ∈ SharpP encCNF)
  have hZ : ComputableInPolyTime (fun C : CNF ℕ => (SharpSAT C : ℤ)) encCNF encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hSAT
  obtain ⟨k', hk'⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hZ
  refine ⟨k', (fun C : CNF ℕ => (SharpSAT C : ℤ)), q, hk', ?_, ?_⟩
  · intro C
    have hqC : SharpSAT C ≤ 2 ^ q.eval (encCNF C).length := hq C
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hqC
  · intro C C'
    constructor
    · intro heq
      change (SharpSAT C : ℤ) = (SharpSAT C' : ℤ) at heq
      exact Int.natCast_inj.mp heq
    · intro heq
      exact congrArg (fun n : ℕ => (n : ℤ)) heq

/-- DISCHARGED (UNBUNDLE, [C]): the two named errors `EQMemP48` AND
    `PPSubsetPCeqP48` (equivalent to `thresholdComparisonEQ49`) jointly yield
    `PPEqP43` by `exactEqualityDecider_imp_PPEqP43`, hence `HalfCertShape`,
    hence the canonical fingerprint. Neither named error is assumed away or
    baked into a field-native def. -/
theorem canonicalFingerprint103_of_eqMemP48_and_bridge (hEQ : EQMemP48)
    (hBridge : PPSubsetPCeqP48) : ∃ k' : ℕ, CanonicalFingerprint103 k' := by
  obtain ⟨k, hk⟩ := hEQ
  have hQ : PPEqP43 := FrontierTierC48.exactEqualityDecider_imp_PPEqP43 hBridge hk
  obtain ⟨kH, hH⟩ := FrontierTierC46.pPEqP43_imp_exists_halfCertShape hQ
  exact canonicalFingerprint103_of_halfCertShape hH

/-- DISCHARGED (hPP face, conditional): `hPP : PEqNP40 -> PPEqP43` together
    with its own antecedent `PEqNP40` yields the canonical fingerprint.
    `hPP` itself is NEVER inhabited. -/
theorem canonicalFingerprint103_of_hPP (hPP : PEqNP40 → PPEqP43)
    (hPeqNP : PEqNP40) : ∃ k' : ℕ, CanonicalFingerprint103 k' := by
  obtain ⟨kH, hH⟩ := FrontierTierC46.pPEqP43_imp_exists_halfCertShape (hPP hPeqNP)
  exact canonicalFingerprint103_of_halfCertShape hH

/-- DISCHARGED: the canonical fingerprint implies `EQMemP48` (equality only,
    strictly weaker than count recovery / threshold comparison). -/
theorem canonicalFingerprint103_imp_EQMemP48 {k : ℕ}
    (h : CanonicalFingerprint103 k) : EQMemP48 := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact FrontierKernelSweep101_08.fingerprint101_imp_eqMemP48 score hscore hcorr

/-- DISCHARGED (hAbs face, conditional): `hAbs` together with the named bridge
    `PPSubsetPCeqP48` refutes `EQMemP48` and hence the whole fingerprint
    family. No `hAbs` inhabitant is constructed. -/
theorem hAbs_refutes_eqMemP48_under_bridge (hAbs : ValiantReceiptAbsence36)
    (hBridge : PPSubsetPCeqP48) (hEQ : EQMemP48) : False := by
  obtain ⟨k, hk⟩ := hEQ
  have hQ : PPEqP43 := FrontierTierC48.exactEqualityDecider_imp_PPEqP43 hBridge hk
  obtain ⟨kH, hH⟩ := FrontierTierC46.pPEqP43_imp_exists_halfCertShape hQ
  have hSharp : SharpPSubsetFP40 := FrontierTierC46.halfCertShape_imp_sharpPEqFP43 hH
  exact (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs) hSharp

/-- DISCHARGED: generic conditional hAbs refutation for any field-native
    family whose forward implication lands in `EQMemP48`. -/
theorem hAbs_refutes_fingerprint_family_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48)
    {X : ℕ → Prop} (hfwd : ∀ {k : ℕ}, X k → EQMemP48) {k : ℕ} (h : X k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge (hfwd h)

/-- DISCHARGED: generic transfer of a canonical fingerprint to any
    field-native family via its explicit constructor. -/
theorem exists_candidate_of_canonicalFingerprint {X : ℕ → Prop}
    (mk : ∀ {k : ℕ}, CanonicalFingerprint103 k → ∃ k' : ℕ, X k') :
    (∃ k : ℕ, CanonicalFingerprint103 k) → ∃ k' : ℕ, X k' := by
  rintro ⟨k, hk⟩
  exact mk hk

/-- HELPER: paired rank function `C ↦ |score C| + c` at a common degree `K`. -/
theorem rankCompanion103 {k : ℕ} {s : CNF ℕ → ℤ}
    (hs : ComputableInPolyDeg k s encCNF encIntBin) (c : ℤ) :
    ∃ K : ℕ, ComputableInPolyDeg K s encCNF encIntBin ∧
      ComputableInPolyDeg K (fun C : CNF ℕ => |s C| + c) encCNF encIntBin := by
  have hspt : ComputableInPolyTime s encCNF encIntBin := computableInPolyDeg_imp_polyTime hs
  have habs : ComputableInPolyTime (fun z : ℤ => |z|) encIntBin encIntBin := by
    have h := ComputableInPolyTime.intBin_natCast.comp ComputableInPolyTime.intBin_natAbs
    exact h.of_enc_eq (fun z => congrArg encIntBin (by simp))
  have hadd : ComputableInPolyTime (fun C : CNF ℕ => |s C| + c) encCNF encIntBin :=
    ComputableInPolyTime.intBin_add.comp
      ((habs.comp hspt).prod (ComputableInPolyTime.const c))
  obtain ⟨k', hk'⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hadd
  exact ⟨max k k', hs.mono (Nat.le_max_left k k'),
    hk'.mono (Nat.le_max_right k k')⟩

/-- HELPER: uniform `#P = FP` receipt from an explicit polynomial-time
    `SharpSAT` evaluator (Cook–Levin `#P`-completeness). -/
theorem sharpPSubsetFP40_of_sharpSAT_polyTime
    (hSAT : ComputableInPolyTime SharpSAT encCNF encNat) : SharpPSubsetFP40 := by
  intro α enc f
  constructor
  · intro hf
    obtain ⟨r, hr, hred⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
    exact (hSAT.comp hr).of_enc_eq (fun a => congrArg encNat (hred a))
  · intro hf
    exact mem_SharpP_of_polyTime hf

end CoreEngine

section PriorityThree

open FrontierKernelSweep101_08
open FrontierKernelSweep101_09
open FrontierKernelSweep101_10

/-- FIELD-NATIVE CONSTRUCTOR (Bacteriology / Luria–Delbrück): exact Poisson
    null weight `m^r / r!` paired with the canonical integer culture index. -/
theorem LuriaDelbruckVarianceSignature101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  refine ⟨k, (fun m r : ℕ => (m : ℚ) ^ r / (Nat.factorial r : ℚ)), score, p, ?_, hscore, hp, hcorr⟩
  intro m r
  rfl

/-- BOOKED REVERSE (Bacteriology), REDUCED to the two named banked obligations
    `EQMemP48` and `PPSubsetPCeqP48` ([C]); no hypothesis smuggled. -/
theorem LuriaDelbruckVarianceSignature101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101_unpaid_reverse := by
  unfold FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => LuriaDelbruckVarianceSignature101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

/-- FIELD-NATIVE CONSTRUCTOR (Imperative programming / Hoare loop digest). -/
theorem HoareLoopInvariantDigest101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_09.HoareLoopInvariantDigest101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

/-- BOOKED REVERSE (Hoare), REDUCED to the two named banked obligations. -/
theorem HoareLoopInvariantDigest101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_09.HoareLoopInvariantDigest101_unpaid_reverse := by
  unfold FrontierKernelSweep101_09.HoareLoopInvariantDigest101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => HoareLoopInvariantDigest101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

/-- FIELD-NATIVE CONSTRUCTOR (Virology / Baltimore seven-class taxonomy). -/
theorem BaltimoreTaxonomySignature101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_10.BaltimoreTaxonomySignature101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  have hclassPt : ComputableInPolyTime (fun _ : CNF ℕ => (0 : ℕ)) encCNF encNat :=
    ComputableInPolyTime.const 0
  obtain ⟨kc, hkc⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hclassPt
  refine ⟨max k kc, (fun _ : CNF ℕ => 0), score, p, ?_, ?_, ?_, hp, hcorr⟩
  · exact hkc.mono (Nat.le_max_right k kc)
  · intro C
    norm_num
  · exact hscore.mono (Nat.le_max_left k kc)

/-- BOOKED REVERSE (Baltimore), REDUCED to the two named banked obligations. -/
theorem BaltimoreTaxonomySignature101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_10.BaltimoreTaxonomySignature101_unpaid_reverse := by
  unfold FrontierKernelSweep101_10.BaltimoreTaxonomySignature101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => BaltimoreTaxonomySignature101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

/-- hAbs face, conditional (Bacteriology): `hAbs` plus the named bridge
    `PPSubsetPCeqP48` refutes the field-native candidate at every cost `k`. -/
theorem LuriaDelbruckVarianceSignature101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101_imp_EQMemP48 h)

/-- hAbs face, conditional (Hoare). -/
theorem HoareLoopInvariantDigest101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_09.HoareLoopInvariantDigest101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_09.HoareLoopInvariantDigest101_imp_EQMemP48 h)

/-- hAbs face, conditional (Baltimore). -/
theorem BaltimoreTaxonomySignature101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_10.BaltimoreTaxonomySignature101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_10.BaltimoreTaxonomySignature101_imp_EQMemP48 h)

end PriorityThree

section RemainingEighteen

open FrontierKernelSweep101_b01
open FrontierKernelSweep101_b02
open FrontierKernelSweep101_b03
open FrontierKernelSweep101_b04
open FrontierKernelSweep101_B06
open FrontierKernelSweep101_B07

-- 1. Transport phenomena / Onsager reciprocity.
theorem OnsagerReciprocalInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem OnsagerReciprocalInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => OnsagerReciprocalInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem OnsagerReciprocalInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101_imp_EQMemP48 h)

-- 2. Electronics / thermal noise PSD scalar.
theorem ThermalNoisePSDScalar101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b01.ThermalNoisePSDScalar101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem ThermalNoisePSDScalar101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b01.ThermalNoisePSDScalar101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b01.ThermalNoisePSDScalar101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => ThermalNoisePSDScalar101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem ThermalNoisePSDScalar101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b01.ThermalNoisePSDScalar101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b01.ThermalNoisePSDScalar101_imp_EQMemP48 h)

-- 3. Mathematical geography / Lorentz pseudorange root.
theorem LorentzPseudorangeInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem LorentzPseudorangeInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => LorentzPseudorangeInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem LorentzPseudorangeInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101_imp_EQMemP48 h)

-- 4. Population biology / Lotka–Volterra conserved Hamiltonian.
theorem LotkaVolterraConserved101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b02.LotkaVolterraConserved101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem LotkaVolterraConserved101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b02.LotkaVolterraConserved101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b02.LotkaVolterraConserved101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => LotkaVolterraConserved101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem LotkaVolterraConserved101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b02.LotkaVolterraConserved101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b02.LotkaVolterraConserved101_imp_EQMemP48 h)

-- 5. Transportation engineering / optimum cycle-length scalar.
theorem OptimumCycleLengthScalar101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b02.OptimumCycleLengthScalar101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem OptimumCycleLengthScalar101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b02.OptimumCycleLengthScalar101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b02.OptimumCycleLengthScalar101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => OptimumCycleLengthScalar101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem OptimumCycleLengthScalar101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b02.OptimumCycleLengthScalar101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b02.OptimumCycleLengthScalar101_imp_EQMemP48 h)

-- 6. Accounting scholarship / Pareto optimality margin.
theorem ParetoOptimalityScalar101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b02.ParetoOptimalityScalar101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem ParetoOptimalityScalar101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b02.ParetoOptimalityScalar101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b02.ParetoOptimalityScalar101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => ParetoOptimalityScalar101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem ParetoOptimalityScalar101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b02.ParetoOptimalityScalar101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b02.ParetoOptimalityScalar101_imp_EQMemP48 h)

-- 7. Logic in computer science / DPLL canonical trace code.
theorem DpllCanonicalTrace101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b03.DpllCanonicalTrace101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  exact ⟨k, score, p, hscore, hp, hcorr⟩

theorem DpllCanonicalTrace101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b03.DpllCanonicalTrace101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b03.DpllCanonicalTrace101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => DpllCanonicalTrace101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem DpllCanonicalTrace101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b03.DpllCanonicalTrace101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b03.DpllCanonicalTrace101_imp_EQMemP48 h)

-- 8. Accounting / double-entry balanced ledger and canonical audit margin.
theorem DoubleEntryLedgerInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  let posting : CNF ℕ → List (ℤ × ℤ) := fun C => [(score C, score C)]
  let auditMargin : List (ℤ × ℤ) → ℤ := fun L => (L.map Prod.fst).sum
  let encPair : (ℤ × ℤ) ↪ List Bool := encProd encIntBin encIntBin
  have hpairPt : ComputableInPolyTime (fun C : CNF ℕ => (score C, score C))
      encCNF encPair := (computableInPolyDeg_imp_polyTime hscore).prod
        (computableInPolyDeg_imp_polyTime hscore)
  have hpostPt : ComputableInPolyTime posting encCNF (encList encPair) := by
    dsimp only [posting]
    have hnil : ComputableInPolyTime (fun _ : CNF ℕ => ([] : List (ℤ × ℤ)))
        encCNF (encList encPair) := ComputableInPolyTime.const []
    exact (ComputableInPolyTime.cons encPair).comp (hpairPt.prod hnil)
  have hfstPt : ComputableInPolyTime (fun z : ℤ × ℤ => z.1) encPair encIntBin :=
    ComputableInPolyTime.fst encIntBin encIntBin
  have hmapPt : ComputableInPolyTime (fun L : List (ℤ × ℤ) => L.map Prod.fst)
      (encList encPair) (encList encIntBin) := by
    fun_prop
  have hmarginPt : ComputableInPolyTime auditMargin (encList encPair) encIntBin := by
    dsimp only [auditMargin]
    exact ComputableInPolyTime.intBin_sum.comp hmapPt
  obtain ⟨kpost, hkpost⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hpostPt
  obtain ⟨kmargin, hkmargin⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hmarginPt
  refine ⟨max kpost kmargin, posting, auditMargin, p,
    hkpost.mono (Nat.le_max_left kpost kmargin),
    hkmargin.mono (Nat.le_max_right kpost kmargin), ?_, ?_, ?_⟩
  · intro C
    simp [posting]
  · intro C
    have hval : auditMargin (posting C) = score C := by
      simp [auditMargin, posting]
    rw [hval]
    exact hp C
  · intro C C'
    have hvalC : auditMargin (posting C) = score C := by
      simp [auditMargin, posting]
    have hvalC' : auditMargin (posting C') = score C' := by
      simp [auditMargin, posting]
    rw [hvalC, hvalC']
    exact hcorr C C'

theorem DoubleEntryLedgerInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => DoubleEntryLedgerInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem DoubleEntryLedgerInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101_imp_EQMemP48 h)

-- 9. Electricity / Kirchhoff conductance matrix and node-potential sum.
theorem KirchhoffConductanceInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  have hmatPt : ComputableInPolyTime (fun _ : CNF ℕ => ([] : List (List ℚ)))
      encCNF (encList (encList (FrontierKernelSweep101_b01.encRat101))) :=
    ComputableInPolyTime.const []
  have hvecPt : ComputableInPolyTime (fun _ : CNF ℕ => ([] : List ℚ))
      encCNF (encList (FrontierKernelSweep101_b01.encRat101)) :=
    ComputableInPolyTime.const []
  obtain ⟨kmat, hkmat⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hmatPt
  obtain ⟨kvec, hkvec⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hvecPt
  refine ⟨max k (max kmat kvec), (fun _ : CNF ℕ => []), (fun _ : CNF ℕ => []),
    score, p, ?_, ?_, ?_, ?_, hp, hcorr⟩
  · exact hkmat.mono (Nat.le_trans (Nat.le_max_left kmat kvec) (Nat.le_max_right k (max kmat kvec)))
  · exact hkvec.mono (Nat.le_trans (Nat.le_max_right kmat kvec) (Nat.le_max_right k (max kmat kvec)))
  · exact hscore.mono (Nat.le_max_left k (max kmat kvec))
  · intro C
    refine ⟨[], ?_⟩
    rfl

theorem KirchhoffConductanceInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => KirchhoffConductanceInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem KirchhoffConductanceInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101_imp_EQMemP48 h)

-- 10. Quantum mechanics / Schmidt coefficient spectrum.
theorem SchmidtCoefficientInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem SchmidtCoefficientInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => SchmidtCoefficientInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem SchmidtCoefficientInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101_imp_EQMemP48 h)

-- 11. Arithmetic / Euclidean gcd invariant.
theorem EuclideanGcdInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B06.EuclideanGcdInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem EuclideanGcdInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B06.EuclideanGcdInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B06.EuclideanGcdInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => EuclideanGcdInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem EuclideanGcdInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B06.EuclideanGcdInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B06.EuclideanGcdInvariant101_imp_EQMemP48 h)

-- 12. Set theory / Schröder–Bernstein cardinal invariant.
theorem SchroederBernsteinCardinal101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B06.SchroederBernsteinCardinal101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 0
  have hrK' : ComputableInPolyDeg K (fun C : CNF ℕ => |score C|) encCNF encIntBin := by
    simpa using hrK
  exact ⟨K, score, (fun C => |score C|), p, hsK, hrK', hp, fun _ => rfl, hcorr⟩

theorem SchroederBernsteinCardinal101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B06.SchroederBernsteinCardinal101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B06.SchroederBernsteinCardinal101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => SchroederBernsteinCardinal101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem SchroederBernsteinCardinal101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B06.SchroederBernsteinCardinal101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B06.SchroederBernsteinCardinal101_imp_EQMemP48 h)

-- 13. Category theory / Yoneda universal invariant.
theorem YonedaUniversalInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B06.YonedaUniversalInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem YonedaUniversalInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B06.YonedaUniversalInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B06.YonedaUniversalInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => YonedaUniversalInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem YonedaUniversalInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B06.YonedaUniversalInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B06.YonedaUniversalInvariant101_imp_EQMemP48 h)

-- 14. Newtonian dynamics / Jacobi metric arc length.
theorem JacobiMetricArcLength101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B07.JacobiMetricArcLength101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem JacobiMetricArcLength101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B07.JacobiMetricArcLength101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B07.JacobiMetricArcLength101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => JacobiMetricArcLength101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem JacobiMetricArcLength101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B07.JacobiMetricArcLength101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B07.JacobiMetricArcLength101_imp_EQMemP48 h)

-- 15. Solid state physics / Bloch translation phase.
theorem BlochTranslationInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B07.BlochTranslationInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem BlochTranslationInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B07.BlochTranslationInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B07.BlochTranslationInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => BlochTranslationInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem BlochTranslationInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B07.BlochTranslationInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B07.BlochTranslationInvariant101_imp_EQMemP48 h)

-- 16. Ergodic theory / Birkhoff limit invariant.
theorem BirkhoffLimitInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B07.BirkhoffLimitInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 0
  have hrK' : ComputableInPolyDeg K (fun C : CNF ℕ => |score C|) encCNF encIntBin := by
    simpa using hrK
  exact ⟨K, score, (fun C => |score C|), p, hsK, hrK', hp, fun _ => rfl, hcorr⟩

theorem BirkhoffLimitInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B07.BirkhoffLimitInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B07.BirkhoffLimitInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => BirkhoffLimitInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem BirkhoffLimitInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B07.BirkhoffLimitInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B07.BirkhoffLimitInvariant101_imp_EQMemP48 h)

-- 17. Non-standard analysis / Łoś elementary transfer rank.
theorem LosElementaryTransferInvariant101_of_canonicalFingerprint {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ k' : ℕ, FrontierKernelSweep101_B07.LosElementaryTransferInvariant101 k' := by
  obtain ⟨score, p, hscore, hp, hcorr⟩ := h
  obtain ⟨K, hsK, hrK⟩ := rankCompanion103 hscore 1
  exact ⟨K, score, (fun C => |score C| + 1), p, hsK, hrK, hp, fun _ => rfl, hcorr⟩

theorem LosElementaryTransferInvariant101_unpaid_reverse_of_named_bridge
    (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    FrontierKernelSweep101_B07.LosElementaryTransferInvariant101_unpaid_reverse := by
  unfold FrontierKernelSweep101_B07.LosElementaryTransferInvariant101_unpaid_reverse
  intro _
  exact exists_candidate_of_canonicalFingerprint
    (fun h => LosElementaryTransferInvariant101_of_canonicalFingerprint h)
    (canonicalFingerprint103_of_eqMemP48_and_bridge hEQ hBridge)

theorem LosElementaryTransferInvariant101_refuted_by_hAbs_under_bridge
    (hAbs : ValiantReceiptAbsence36) (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (h : FrontierKernelSweep101_B07.LosElementaryTransferInvariant101 k) : False :=
  hAbs_refutes_eqMemP48_under_bridge hAbs hBridge
    (FrontierKernelSweep101_B07.LosElementaryTransferInvariant101_imp_EQMemP48 h)

end RemainingEighteen

section EpsilonNetSliderule

/-- DISCHARGED (SINGLE-FACE WIN, hPP face, [A] zero tolerance fixed): at
    `E = 0`, the field-native ε-net half-sign estimator pins
    `A C = 2 * SharpSAT C - 2 ^ p.eval (encCNF C).length` exactly, so
    `(Int.toNat (A C + 2 ^ p.eval ...) / 2) = SharpSAT C` is computable in
    polynomial time. No named atom is baked into the def, no `hPP` hypothesis
    is used: `PPEqP43` itself is derived by Lemma 17.7. -/
theorem sharpSAT_computable_of_epsilonNetHalfSign_zero {k : ℕ}
    (h : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k) :
    ComputableInPolyTime SharpSAT encCNF encNat := by
  obtain ⟨p, A, hAdeg, hcorr⟩ := h
  have hApt : ComputableInPolyTime A encCNF encIntBin :=
    computableInPolyDeg_imp_polyTime hAdeg
  have hpEval : ComputableInPolyTime (fun C : CNF ℕ => p.eval (encCNF C).length)
      encCNF encUnary := by fun_prop
  have hT : ComputableInPolyTime
      (fun C : CNF ℕ => (2 : ℕ) ^ p.eval (encCNF C).length) encCNF encNat :=
    ComputableInPolyTime.binary_two_pow.comp hpEval
  have hTz : ComputableInPolyTime
      (fun C : CNF ℕ => (((2 : ℕ) ^ p.eval (encCNF C).length : ℕ) : ℤ))
      encCNF encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hT
  let B : CNF ℕ → ℤ := fun C =>
    A C + (((2 : ℕ) ^ p.eval (encCNF C).length : ℕ) : ℤ)
  have hB : ComputableInPolyTime B encCNF encIntBin :=
    ComputableInPolyTime.intBin_add.comp (hApt.prod hTz)
  have hBnat : ComputableInPolyTime (fun C : CNF ℕ => Int.toNat (B C) / 2)
      encCNF encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.intBin_toNat.comp hB) (ComputableInPolyTime.const 2)
  refine hBnat.of_enc_eq (fun C => ?_)
  have hzero : A C -
      (2 * (SharpSAT C : ℤ) -
        (((2 : ℕ) ^ p.eval (encCNF C).length : ℕ) : ℤ)) = 0 := by
    have habs0 : |A C -
        (2 * (SharpSAT C : ℤ) -
          (((2 : ℕ) ^ p.eval (encCNF C).length : ℕ) : ℤ))| ≤ (0 : ℤ) :=
      hcorr C
    exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
  have hBeq : B C = 2 * (SharpSAT C : ℤ) := by
    dsimp only [B]
    linarith
  have htoNat : Int.toNat (B C) = 2 * SharpSAT C := by
    rw [hBeq]
    have hcast : (2 : ℤ) * (SharpSAT C : ℤ) = ((2 * SharpSAT C : ℕ) : ℤ) := by
      norm_num
    rw [hcast]
    exact Int.toNat_natCast (2 * SharpSAT C)
  rw [htoNat]
  exact congrArg encNat (by
    rw [Nat.mul_comm 2 (SharpSAT C)]
    exact (Nat.mul_div_left (SharpSAT C) (by norm_num : (0 : ℕ) < 2)).symm)

/-- DISCHARGED (hPP face): zero-tolerance ε-net half-sign implies `PPEqP43`. -/
theorem EpsilonNetHalfSign101_zero_imp_PPEqP43 {k : ℕ}
    (h : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k) : PPEqP43 :=
  (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).2
    (sharpPSubsetFP40_of_sharpSAT_polyTime
      (sharpSAT_computable_of_epsilonNetHalfSign_zero h))

/-- DISCHARGED (hPP face): zero-tolerance ε-net half-sign implies
    `∃ k', HalfCertShape k'` at the exact half `2^(p-1)` ([A] fixed). -/
theorem EpsilonNetHalfSign101_zero_imp_exists_halfCertShape {k : ℕ}
    (h : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k) :
    ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (EpsilonNetHalfSign101_zero_imp_PPEqP43 h)

/-- DISCHARGED (hAbs face, UNCONDITIONAL IN CLOSURE, no named bridge):
    `hAbs` refutes the zero-tolerance ε-net half-sign estimator at every
    fixed cost `k`, by exact count recovery into `SharpPSubsetFP40`. -/
theorem EpsilonNetHalfSign101_zero_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36)
    {k : ℕ} (h : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k) : False :=
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (sharpPSubsetFP40_of_sharpSAT_polyTime
      (sharpSAT_computable_of_epsilonNetHalfSign_zero h))

/-- BOOKED REFUSAL ([A]): `EpsilonNetHalfSign101_unpaid_sign_exact E k`
    (tolerance `E >= 1` -> exact sign `E = 0` at the half `2^(p-1)`) is NOT
    claimed. Its exact failing term is `HalfCertShape k'` /
    `thresholdComparisonEQ49`: a sign-exact half comparator, not a widened
    additive tolerance. Re-widening `E` is forbidden by [A]. -/
def epsilonNetHalfSign101_signExact_refusal (E k : ℕ) : Prop :=
  FrontierKernelSweep101_b01.EpsilonNetHalfSign101_unpaid_sign_exact E k

end EpsilonNetSliderule

section ConditionalLedger

/-- DISCHARGED LEDGER: all 21 NEW-ATOM-CANDIDATEs under the explicit two
    named banked obligations (`EQMemP48`, `PPSubsetPCeqP48`), plus the
    zero-tolerance single-face wins. No open target is inhabited. -/
theorem newAtom103_ledger (hEQ : EQMemP48) (hBridge : PPSubsetPCeqP48) :
    ClosureGamma103 ∧
    (FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101_unpaid_reverse ∧
     FrontierKernelSweep101_09.HoareLoopInvariantDigest101_unpaid_reverse ∧
     FrontierKernelSweep101_10.BaltimoreTaxonomySignature101_unpaid_reverse) ∧
    (FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_b01.ThermalNoisePSDScalar101_unpaid_reverse ∧
     FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_b02.LotkaVolterraConserved101_unpaid_reverse ∧
     FrontierKernelSweep101_b02.OptimumCycleLengthScalar101_unpaid_reverse ∧
     FrontierKernelSweep101_b02.ParetoOptimalityScalar101_unpaid_reverse ∧
     FrontierKernelSweep101_b03.DpllCanonicalTrace101_unpaid_reverse ∧
     FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B06.EuclideanGcdInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B06.SchroederBernsteinCardinal101_unpaid_reverse ∧
     FrontierKernelSweep101_B06.YonedaUniversalInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B07.JacobiMetricArcLength101_unpaid_reverse ∧
     FrontierKernelSweep101_B07.BlochTranslationInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B07.BirkhoffLimitInvariant101_unpaid_reverse ∧
     FrontierKernelSweep101_B07.LosElementaryTransferInvariant101_unpaid_reverse) := by
  refine ⟨closureGamma103, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact LuriaDelbruckVarianceSignature101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact HoareLoopInvariantDigest101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact BaltimoreTaxonomySignature101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact OnsagerReciprocalInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact ThermalNoisePSDScalar101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact LorentzPseudorangeInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact LotkaVolterraConserved101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact OptimumCycleLengthScalar101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact ParetoOptimalityScalar101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact DpllCanonicalTrace101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact DoubleEntryLedgerInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact KirchhoffConductanceInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact SchmidtCoefficientInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact EuclideanGcdInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact SchroederBernsteinCardinal101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact YonedaUniversalInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact JacobiMetricArcLength101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact BlochTranslationInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact BirkhoffLimitInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge
  · exact LosElementaryTransferInvariant101_unpaid_reverse_of_named_bridge hEQ hBridge

/-- DISCHARGED (hPP face, conditional): `hPP : PEqNP40 -> PPEqP43` together
    with `PEqNP40` yields all 20 fingerprint candidates at some fixed cost. -/
theorem newAtom103_fingerprints_of_hPP (hPP : PEqNP40 → PPEqP43)
    (hPeqNP : PEqNP40) :
    (∃ k : ℕ, FrontierKernelSweep101_08.LuriaDelbruckVarianceSignature101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_09.HoareLoopInvariantDigest101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_10.BaltimoreTaxonomySignature101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b01.OnsagerReciprocalInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b01.ThermalNoisePSDScalar101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b02.LorentzPseudorangeInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b02.LotkaVolterraConserved101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b02.OptimumCycleLengthScalar101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b02.ParetoOptimalityScalar101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b03.DpllCanonicalTrace101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b03.DoubleEntryLedgerInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_b04.KirchhoffConductanceInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B06.SchmidtCoefficientInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B06.EuclideanGcdInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B06.SchroederBernsteinCardinal101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B06.YonedaUniversalInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B07.JacobiMetricArcLength101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B07.BlochTranslationInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B07.BirkhoffLimitInvariant101 k) ∧
    (∃ k : ℕ, FrontierKernelSweep101_B07.LosElementaryTransferInvariant101 k) := by
  have hcan := canonicalFingerprint103_of_hPP hPP hPeqNP
  exact ⟨
    exists_candidate_of_canonicalFingerprint
      (fun h => LuriaDelbruckVarianceSignature101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => HoareLoopInvariantDigest101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => BaltimoreTaxonomySignature101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => OnsagerReciprocalInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => ThermalNoisePSDScalar101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => LorentzPseudorangeInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => LotkaVolterraConserved101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => OptimumCycleLengthScalar101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => ParetoOptimalityScalar101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => DpllCanonicalTrace101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => DoubleEntryLedgerInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => KirchhoffConductanceInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => SchmidtCoefficientInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => EuclideanGcdInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => SchroederBernsteinCardinal101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => YonedaUniversalInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => JacobiMetricArcLength101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => BlochTranslationInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => BirkhoffLimitInvariant101_of_canonicalFingerprint h) hcan,
    exists_candidate_of_canonicalFingerprint
      (fun h => LosElementaryTransferInvariant101_of_canonicalFingerprint h) hcan⟩

end ConditionalLedger

section Calibration

#print axioms closureGamma103
#print axioms canonicalFingerprint103_of_halfCertShape
#print axioms canonicalFingerprint103_of_eqMemP48_and_bridge
#print axioms canonicalFingerprint103_imp_EQMemP48
#print axioms hAbs_refutes_eqMemP48_under_bridge
#print axioms rankCompanion103
#print axioms LuriaDelbruckVarianceSignature101_unpaid_reverse_of_named_bridge
#print axioms HoareLoopInvariantDigest101_unpaid_reverse_of_named_bridge
#print axioms BaltimoreTaxonomySignature101_unpaid_reverse_of_named_bridge
#print axioms DoubleEntryLedgerInvariant101_of_canonicalFingerprint
#print axioms KirchhoffConductanceInvariant101_of_canonicalFingerprint
#print axioms sharpSAT_computable_of_epsilonNetHalfSign_zero
#print axioms EpsilonNetHalfSign101_zero_imp_PPEqP43
#print axioms EpsilonNetHalfSign101_zero_refuted_by_hAbs
#print axioms newAtom103_ledger
#print axioms newAtom103_fingerprints_of_hPP

end Calibration

end FrontierNewAtom103
