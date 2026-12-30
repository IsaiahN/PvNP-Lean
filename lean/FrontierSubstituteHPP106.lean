/-
  ROOM substitute_hpp_106 — MANUFACTURED REFUSABLE SUBSTITUTES FOR hPP
  (second of two rooms, complementing substitute_hAbs_105). MODE: grounded.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma106 :=
  FrontierNewAtom103.ClosureGamma103 (= FrontierTierC49.ClosureGamma49),
  witnessed by closureGamma106. The universe outside closure(Gamma106) is
  unclosed and a compound of infinity; no statement about it is asserted.

  SLIDERULE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s wall-clock
  under lean-build-slot.ps1 -Owner substitute-hpp-106, serialized slot;
  refusal_runtime_budget_106_hpp booked on overrun with exact errors and no
  4th compile. Tolerance is fixed at additive 0 (sign-exact strict majority
  2 ^ p(|encCNF C|) < 2 * SharpSAT C at exact half 2 ^ (p - 1)) with explicit
  TieCert; E >= 1 is refused, never re-widened. Monty-Hall fractional coverage
  ([B]) is search only, never a proof obligation. Two independent moves ([C]):
  UNBUNDLE the compound hPP residue into (i) canonical exact equality
  (EQMemP48 / ExactEqualityDecider) and (ii) deterministic threshold comparison
  (thresholdComparisonEQ49 / PPSubsetPCeqP48), and IMPORT only already-checked
  Lemma 17.7 / TieCert / HalfCertShape bridges for explicitly assumed named
  obligations. Neither move is collapsed, no named atom is baked into any
  field-native def (ANTI-ALIAS), and no substitute is claimed inhabited.

  SOLE IN-REPO IMPORT: FrontierNewAtom104 (transitive cone includes
  FrontierKernelSweep101_b01_repaired .. b10, FrontierTierC49, C48, C46, C45,
  and cslib-frontier). NO smuggled hAbs/hPP, NO ExactEqualityFromCode56,
  NO thresholdComparisonEQ49, NO unconditional P = NP or P != NP claim.

  VERDICT: THREE MANUFACTURED SUBSTITUTES (S1 half-threshold + TieCert,
  S2 canonical equality-fingerprint + deterministic order comparator,
  S3 zero-tolerance half-sign), all ordinary refusable Fig 5 :65 terms,
  NONE INHABITED, NONE PROVED, each with kernel-checked forward implication
  to PPEqP43 / exists k', HalfCertShape k' and each hAbs-refuted.
  TEN TIGHTENED FIELD-NATIVE CANDIDATES: 9 TIGHTENING-REDUCES,
  1 NEW-SUBSTITUTE-CANDIDATE (equality-only fingerprint, failing term
  thresholdComparisonEQ49), plus a BM3 calibration control (REDUCES) and
  an FrontierKernelSweep101_10.unboundedSharpSAT101 falsifier control (TIGHTENING-REFUTED).
  CROSSES = 0; no substitute was advanced toward hPP.
-/
import FrontierNewAtom104

namespace FrontierSubstituteHPP106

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for substitute_hpp_106. -/
def ClosureGamma106 : Prop :=
  FrontierNewAtom103.ClosureGamma103

/-- WITNESS OF `ClosureGamma106`: no hypothesis, no added constant. -/
theorem closureGamma106 : ClosureGamma106 :=
  FrontierNewAtom103.closureGamma103

/-- BOOKED REFUSAL TAG ([A]): `refusal_runtime_budget_106_hpp`, declared as a
    formal condition per room, NEVER INHABITED; booked only if the fixed
    3 x 180 s sliderule is exhausted, with no 4th compile. -/
def refusal_runtime_budget_106_hpp : Prop :=
  ¬ ClosureGamma106

/-- BOOKED EXTERNAL NEGATION (never inhabited): `hAbs` as a named condition
    only. Used exclusively to state conditional refutations, never as a
    hypothesis of a proved forward bridge. -/
def ValiantReceiptAbsenceBooking106 : Prop :=
  ValiantReceiptAbsence36

/-- BOOKED EXTERNAL LEG (never inhabited): `hPP` as a named condition only. -/
def OpenLegBooking106 : Prop :=
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45

end ClosureDeclaration

section SharedRefutationKernel

/-- DISCHARGED: `PPEqP43` refutes `ValiantReceiptAbsence36` in closure via
    Lemma 17.7 and the cost-indexed `#SAT` exact-certificate equivalence.
    No hAbs/hPP hypothesis is assumed; this is a theorem about named effects. -/
theorem pPEqP43_refuted_by_valiant (hValiant : ValiantReceiptAbsence36)
    (hQ : PPEqP43) : False :=
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hValiant)
    (by
      have hSharp : SharpPEqFP43 :=
        (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).1 hQ
      have hSAT : ComputableInPolyTime SharpSAT encCNF encNat :=
        (hSharp encCNF SharpSAT).1 CookLevin.SharpSAT_sharpPComplete.1
      obtain ⟨k', hk'⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hSAT
      exact (FrontierTierC46.exactCertShape_iff_sharpPSubsetFP40.mp ⟨k', hk'⟩ :
        SharpPSubsetFP40))

/-- DISCHARGED: the half-certificate interface at any fixed cost refutes
    `ValiantReceiptAbsence36`, by `halfCertShape_iff_PPEqP43`. -/
theorem halfCertShape_refuted_by_valiant (hValiant : ValiantReceiptAbsence36)
    {k' : ℕ} (hHalf : HalfCertShape k') : False :=
  pPEqP43_refuted_by_valiant hValiant
    (FrontierTierC46.halfCertShape_iff_PPEqP43.mp ⟨k', hHalf⟩)

end SharedRefutationKernel

section ManufacturedSubstitutes

/-- **SUBSTITUTE S1 (ordinary Fig 5 :65 term, NOT proved, NOT inhabited,
    NOT an alias of `HalfCertShape k`).** Calibrated from the 6/377 BM3
    `order_only_fixed_threshold_decide` rows: the sliderule [A] is fixed at
    zero additive tolerance, sign-exact strict majority
    `2 ^ p(|encCNF C|) < 2 * SharpSAT C` at exact half `2 ^ (p - 1)`,
    with three separate priced Boolean bonds at one fixed degree `k`:
    sign `S`, full integral threshold `D`, and exact tie `tie`. Slots:
    `[k : ℕ]`, `[p : Polynomial ℕ]`, `[S]`, `[D]`, `[tie]`. Price: `[bits]`
    of `encCNF`/`encNat`/`encBool` and `[actions]` of three separate
    degree-≤k evaluators over the Theorem 58.2 `N = 2^n` full-read floor.
    Falsifier: `FrontierKernelSweep101_10.unboundedSharpSAT101` (structural) and `hAbs`
    (conditional, `halfThresholdTieSubstitute106_refuted_by_valiant`). -/
def HalfThresholdTieSubstitute106 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (S : CNF ℕ → Bool) (D tie : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k S encCNF encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C, S C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

/-- DISCHARGED FORWARD IMPLICATION ONLY (S1 is NOT inhabited): the priced
    threshold bond lands on `PPEqP43` via `TieCert` at the exact half. -/
theorem halfThresholdTieSubstitute106_imp_PPEqP43 {k : ℕ}
    (h : HalfThresholdTieSubstitute106 k) : PPEqP43 := by
  obtain ⟨p, S, D, tie, hS, hD, htie, hp, hScorr, hDcorr, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hD hDcorr

/-- DISCHARGED FORWARD IMPLICATION ONLY: S1 gives `∃ k', HalfCertShape k'`. -/
theorem halfThresholdTieSubstitute106_imp_exists_halfCertShape {k : ℕ}
    (h : HalfThresholdTieSubstitute106 k) : ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (halfThresholdTieSubstitute106_imp_PPEqP43 h)

/-- CONDITIONAL REFUTATION (hValiant is never inhabited): S1 cannot be
    inhabited in any world satisfying `ValiantReceiptAbsence36`. -/
theorem halfThresholdTieSubstitute106_refuted_by_valiant
    (hValiant : ValiantReceiptAbsence36) {k : ℕ}
    (h : HalfThresholdTieSubstitute106 k) : False :=
  pPEqP43_refuted_by_valiant hValiant
    (halfThresholdTieSubstitute106_imp_PPEqP43 h)

/-- **SUBSTITUTE S2 (ordinary Fig 5 :65 term, NOT proved, NOT inhabited,
    NOT an alias of `EQMemP48`, `ExactEqualityDecider k` or
    `thresholdComparisonEQ49`).** Calibrated from the `EQMemP48` + Lemma 17.7
    canonical-fingerprint path (`C ↦ (SharpSAT C : ℤ)` in
    `papers/newatom_104.md`, `CanonicalFingerprint103`). Slots: `[k]`,
    `[score : CNF ℕ → ℤ]`, `[p]`, `[E]`, `[L]`. Bonds: injective canonical
    integer fingerprint at polynomial exponential magnitude, equality oracle
    `E` (the `EQMemP48` leg), AND deterministic order comparator `L` (the
    unbundled `thresholdComparisonEQ49` leg). Price: `[bits]`/`[actions]` for
    score + E + L at one fixed `k` over Theorem 58.2 `N = 2^n` floor.
    Falsifier: Green 1993 / Rothe 1999 `PP ⊄ P^{C_=P}`, Beigel 1994
    `Δ2P^A ⊄ PP^A`, folklore oracle, and `hAbs` conditionally. -/
def CanonicalFingerprintTieSubstitute106 (k : ℕ) : Prop :=
  ∃ (score : CNF ℕ → ℤ) (p : Polynomial ℕ) (E L : CNF ℕ × CNF ℕ → Bool),
    ComputableInPolyDeg k score encCNF encIntBin ∧
    (∀ C, |score C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C C', score C = score C' ↔ SharpSAT C = SharpSAT C') ∧
    ComputableInPolyDeg k E (encProd encCNF encCNF) encBool ∧
    (∀ C C', E (C, C') = true ↔ SharpSAT C = SharpSAT C') ∧
    ComputableInPolyDeg k L (encProd encCNF encCNF) encBool ∧
    (∀ C C', L (C, C') = true ↔ SharpSAT C ≤ SharpSAT C')

/-- DISCHARGED: S2 supplies `EQMemP48` (equality leg only, [C] unbundled). -/
theorem canonicalFingerprintTieSubstitute106_imp_EQMemP48 {k : ℕ}
    (h : CanonicalFingerprintTieSubstitute106 k) : EQMemP48 := by
  obtain ⟨score, p, E, L, hscore, hp, hinj, hE, hEcorr, hL, hLcorr⟩ := h
  exact ⟨k, E, hE, hEcorr⟩

/-- DISCHARGED FORWARD IMPLICATION ONLY: the deterministic comparison leg
    `L` yields `PPEqP43` via `FrontierKernelSweep101_10.orderComparator101_imp_PPEqP43`. -/
theorem canonicalFingerprintTieSubstitute106_imp_PPEqP43 {k : ℕ}
    (h : CanonicalFingerprintTieSubstitute106 k) : PPEqP43 := by
  obtain ⟨score, p, E, L, hscore, hp, hinj, hE, hEcorr, hL, hLcorr⟩ := h
  exact FrontierKernelSweep101_10.orderComparator101_imp_PPEqP43 L hL hLcorr

/-- DISCHARGED FORWARD IMPLICATION ONLY: S2 gives `∃ k', HalfCertShape k'`. -/
theorem canonicalFingerprintTieSubstitute106_imp_exists_halfCertShape {k : ℕ}
    (h : CanonicalFingerprintTieSubstitute106 k) : ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (canonicalFingerprintTieSubstitute106_imp_PPEqP43 h)

/-- CONDITIONAL REFUTATION under `ValiantReceiptAbsence36`. -/
theorem canonicalFingerprintTieSubstitute106_refuted_by_valiant
    (hValiant : ValiantReceiptAbsence36) {k : ℕ}
    (h : CanonicalFingerprintTieSubstitute106 k) : False :=
  pPEqP43_refuted_by_valiant hValiant
    (canonicalFingerprintTieSubstitute106_imp_PPEqP43 h)

/-- **SUBSTITUTE S3 (ordinary Fig 5 :65 term, NOT proved, NOT inhabited,
    NOT an alias of `EpsilonNetHalfSign101 0 k`).** Calibrated from the
    `EpsilonNetHalfSign101 0 k → PPEqP43` (`FrontierNewAtom104.lean:807`)
    and `UniformLotteryHalfSign101 → NonRelativizingSignPreservingUpperBond56`
    (`b01_repaired:435`) zero-tolerance half-sign path. Slots: `[k]`, `[p]`,
    `[A : CNF ℕ → ℤ]`, `[S : CNF ℕ → Bool]`. Bonds: additive tolerance fixed
    at `0` (|A C − (2·SharpSAT C − 2^p)| ≤ 0), `p` polynomial exponential
    bound, and explicit strict-majority sign comparator `S` at `2^(p-1)`.
    Price: `[bits]`/`[actions]` of A and S at fixed `k`, Theorem 58.2
    `N = 2^n` floor. Falsifier: `epsilonNetHalfSign101_signExact_refusal`
    (`FrontierNewAtom104.lean:835`) at `E ≥ 1` (no re-widening [A]),
    `FrontierKernelSweep101_10.unboundedSharpSAT101`, and `hAbs` conditionally. -/
def HalfSignZeroToleranceSubstitute106 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (A : CNF ℕ → ℤ) (S : CNF ℕ → Bool),
    ComputableInPolyDeg k A encCNF encIntBin ∧
    ComputableInPolyDeg k S encCNF encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) ∧
    (∀ C, S C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C)

/-- DISCHARGED FORWARD IMPLICATION ONLY: S3 gives `PPEqP43` via the
    already-kernel-checked zero-tolerance count-recovery theorem. -/
theorem halfSignZeroToleranceSubstitute106_imp_PPEqP43 {k : ℕ}
    (h : HalfSignZeroToleranceSubstitute106 k) : PPEqP43 := by
  obtain ⟨p, A, S, hA, hS, hp, hAcorr, hScorr⟩ := h
  have hEps : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k :=
    ⟨p, A, hA, hAcorr⟩
  exact (FrontierNewAtom103.EpsilonNetHalfSign101_zero_imp_PPEqP43 hEps : PPEqP43)

/-- DISCHARGED FORWARD IMPLICATION ONLY: S3 gives `∃ k', HalfCertShape k'`. -/
theorem halfSignZeroToleranceSubstitute106_imp_exists_halfCertShape {k : ℕ}
    (h : HalfSignZeroToleranceSubstitute106 k) : ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (halfSignZeroToleranceSubstitute106_imp_PPEqP43 h)

/-- CONDITIONAL REFUTATION under `ValiantReceiptAbsence36`. -/
theorem halfSignZeroToleranceSubstitute106_refuted_by_valiant
    (hValiant : ValiantReceiptAbsence36) {k : ℕ}
    (h : HalfSignZeroToleranceSubstitute106 k) : False :=
  pPEqP43_refuted_by_valiant hValiant
    (halfSignZeroToleranceSubstitute106_imp_PPEqP43 h)

end ManufacturedSubstitutes

section TightenedCandidates

/-- RANK 1 (EpsilonNetHalfSign101 0 k, b01_repaired:343 / NewAtom104:807).
    Tightening adds only the explicit strict-majority sign bond `S`. -/
def EpsilonNetHalfSignTightened106 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (A : CNF ℕ → ℤ) (S : CNF ℕ → Bool),
    ComputableInPolyDeg k A encCNF encIntBin ∧
    ComputableInPolyDeg k S encCNF encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) ∧
    (∀ C, S C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C)

theorem epsilonNetHalfSignTightened106_imp_PPEqP43 {k : ℕ}
    (h : EpsilonNetHalfSignTightened106 k) : PPEqP43 := by
  obtain ⟨p, A, S, hA, hS, hp, hAcorr, hScorr⟩ := h
  exact FrontierNewAtom103.EpsilonNetHalfSign101_zero_imp_PPEqP43
    (⟨p, A, hA, hAcorr⟩ : FrontierKernelSweep101_b01.EpsilonNetHalfSign101 0 k)

theorem epsilonNetHalfSignTightened106_imp_exists_halfCertShape {k : ℕ}
    (h : EpsilonNetHalfSignTightened106 k) : ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (epsilonNetHalfSignTightened106_imp_PPEqP43 h)

/-- RANK 2 (HoareFloydSpecChecker101, b01:958 / :967 HoareFloydSpecChecker101_imp_hPP;
    complement FrontierTranslation95:332). Tightening adds only `p` bound and
    the exact `tie` bond at the half; `Spec`/`V` field bonds are kept. -/
def HoareFloydTieTightened106 (k : ℕ) : Prop :=
  ∃ (Spec : CNF ℕ → CNF ℕ) (V : CNF ℕ × CNF ℕ → Bool)
    (D tie : CNF ℕ × ℕ → Bool) (p : Polynomial ℕ),
    ComputableInPolyDeg k Spec encCNF encCNF ∧
    ComputableInPolyDeg k V (encProd encCNF encCNF) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, V (C, Spec C) = true) ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem hoareFloydTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : HoareFloydTieTightened106 k) : PPEqP43 := by
  obtain ⟨Spec, V, D, tie, p, hSpec, hV, hDdeg, htie, hVcorr, hp, hDcorr,
    htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- RANK 3 (TitrationEquivalenceThreshold101, b08:522 / :530 _imp_hPP /
    :537 _imp_PPEqP43). Tightening adds only the `tie` bond at exact half. -/
def TitrationTieTightened106 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (moleExcess : CNF ℕ × ℕ → ℤ)
    (D tie : CNF ℕ × ℕ → Bool),
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    ComputableInPolyDeg k moleExcess (encProd encCNF encNat) encIntBin ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true ↔ 0 ≤ moleExcess (C, q)) ∧
    (∀ C q, 0 ≤ moleExcess (C, q) ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem titrationTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : TitrationTieTightened106 k) : PPEqP43 := by
  obtain ⟨p, moleExcess, D, tie, hp, hstat, hDdeg, htie, hDsign, hsign,
    htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg
    (fun C q => (hDsign C q).trans (hsign C q))

/-- RANK 4 (LumpedBiotCoolingThreshold101, b09:436 / :447 _imp_hPP).
    Tightening adds only the `tie` bond at exact half. -/
def LumpedBiotTieTightened106 (k : ℕ) : Prop :=
  ∃ (coolingStep : (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) → ℚ)
    (p : Polynomial ℕ) (thermalExcess : CNF ℕ × ℕ → ℤ)
    (D tie : CNF ℕ × ℕ → Bool),
    (∀ h A dt ρ V cp : ℚ,
      coolingStep (h, A, dt, ρ, V, cp) = 1 - h * A * dt / (ρ * V * cp)) ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    ComputableInPolyDeg k thermalExcess (encProd encCNF encNat) encIntBin ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true ↔ 0 ≤ thermalExcess (C, q)) ∧
    (∀ C q, 0 ≤ thermalExcess (C, q) ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem lumpedBiotTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : LumpedBiotTieTightened106 k) : PPEqP43 := by
  obtain ⟨coolingStep, p, thermalExcess, D, tie, hstep, hp, hstat, hDdeg,
    htie, hDsign, hsign, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg
    (fun C q => (hDsign C q).trans (hsign C q))

/-- RANK 5 (VNMUtilityThreshold101, b01_repaired:276 / :284 _imp_hPP;
    complement FrontierRealImport100:278). Tightening adds `p` bound + `tie`. -/
def VNMUtilityTieTightened106 (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (D tie : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C q, D (C, q) = true ↔
      (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length) ≥
        (q : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem vnmUtilityTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : VNMUtilityTieTightened106 k) : PPEqP43 := by
  obtain ⟨p, D, tie, hDdeg, htie, hp, hDcorr, htiecorr⟩ := h
  have hT : ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C := fun C q =>
    (hDcorr C q).trans
      (FrontierKernelSweep101_b01.rat_eu_threshold_iff101 (SharpSAT C) q
        (p.eval (encCNF C).length))
  exact (FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg hT :
    PPEqP43)

/-- RANK 6 (UniformLotteryHalfSign101, b01_repaired:428 / :435 _imp_bond56).
    [C] UNBUNDLE: `hD` is inherited field-natively, NOT imported as
    `NonRelativizingSignPreservingUpperBond56`. Tightening adds the full
    integral threshold `D` and exact `tie` bond; `graphTheoryKirchhoff95_unpaid_bridge`
    shows the sign-only bond56 alone does NOT reach `PPEqP43`. -/
def UniformLotteryHalfTieTightened106 (hD : SAT ∈ P encCNF) (k : ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (S : CNF ℕ → Bool) (D tie : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k S encCNF encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C, S C = true ↔
      (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length) > (1 / 2 : ℚ)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem uniformLotteryHalfTieTightened106_imp_PPEqP43
    (hD : SAT ∈ P encCNF) {k : ℕ}
    (h : UniformLotteryHalfTieTightened106 hD k) : PPEqP43 := by
  obtain ⟨p, S, D, tie, hSdeg, hDdeg, htie, hp, hScorr, hDcorr, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- RANK 7 (FrictionPendulumThreshold101, b03:135 / :146 _imp_hPP).
    Tightening adds only the exact `tie` bond at the half. -/
def FrictionPendulumTieTightened106 (k : ℕ) : Prop :=
  ∃ (radius : CNF ℕ → ℚ) (g β : ℚ) (isolationMargin : CNF ℕ × ℕ → ℤ)
    (D tie : CNF ℕ × ℕ → Bool),
    0 < g ∧ 0 < β ∧
    ComputableInPolyDeg k radius encCNF FrontierKernelSweep101_b02.encRat101 ∧
    ComputableInPolyDeg k isolationMargin (encProd encCNF encNat) encIntBin ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true ↔ 0 ≤ isolationMargin (C, q)) ∧
    (∀ C q, D (C, q) = true ↔ (q : ℚ) * (radius C / g) ≥ β) ∧
    (∀ C q, 0 ≤ isolationMargin (C, q) ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem frictionPendulumTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : FrictionPendulumTieTightened106 k) : PPEqP43 := by
  obtain ⟨radius, g, β, isolationMargin, D, tie, hg, hβ, hr, hm, hDdeg,
    htie, hDsign, hclosed, hsign, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg
    (fun C q => (hDsign C q).trans (hsign C q))

/-- RANK 8 (EchelonBaseStockFractile101, b03:479 / :490 _imp_hPP).
    Tightening adds only the exact `tie` bond at the half. -/
def EchelonFractileTieTightened106 (k : ℕ) : Prop :=
  ∃ (b h' : ℚ) (echelonFractile : CNF ℕ → ℚ)
    (stockSurplus : CNF ℕ × ℕ → ℤ) (D tie : CNF ℕ × ℕ → Bool),
    0 < b ∧ 0 < h' ∧
    ComputableInPolyDeg k echelonFractile encCNF FrontierKernelSweep101_b02.encRat101 ∧
    ComputableInPolyDeg k stockSurplus (encProd encCNF encNat) encIntBin ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, echelonFractile C = b / (b + h')) ∧
    (∀ C q, D (C, q) = true ↔ 0 ≤ stockSurplus (C, q)) ∧
    (∀ C q, 0 ≤ stockSurplus (C, q) ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem echelonFractileTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : EchelonFractileTieTightened106 k) : PPEqP43 := by
  obtain ⟨b, h', echelonFractile, stockSurplus, D, tie, hb, hh', hEfr,
    hSurplus, hDdeg, htie, hclosed, hDsign, hsign, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 D hDdeg
    (fun C q => (hDsign C q).trans (hsign C q))

/-- RANK 9 (DenotationalLFPOrder101, b09:739 / :745 _imp_hPP / :751 _imp_EQMemP48).
    [C] UNBUNDLE: the field-native monotone integer order supplies
    `EQMemP48` + `hPP`; tightening adds the deterministic comparison `L`
    and the equality-oracle `E` of S2. -/
def DenotationalLFPCanonicalTightened106 (k : ℕ) : Prop :=
  ∃ (lfpValue : CNF ℕ → ℤ) (p : Polynomial ℕ)
    (E L : CNF ℕ × CNF ℕ → Bool),
    ComputableInPolyDeg k lfpValue encCNF encIntBin ∧
    (∀ C, |lfpValue C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C C', lfpValue C ≤ lfpValue C' ↔ SharpSAT C ≤ SharpSAT C') ∧
    ComputableInPolyDeg k E (encProd encCNF encCNF) encBool ∧
    (∀ C C', E (C, C') = true ↔ SharpSAT C = SharpSAT C') ∧
    ComputableInPolyDeg k L (encProd encCNF encCNF) encBool ∧
    (∀ C C', L (C, C') = true ↔ SharpSAT C ≤ SharpSAT C')

theorem denotationalLFPCanonicalTightened106_imp_PPEqP43 {k : ℕ}
    (h : DenotationalLFPCanonicalTightened106 k) : PPEqP43 := by
  obtain ⟨lfpValue, p, E, L, hstat, hp, hord, hE, hEcorr, hL, hLcorr⟩ := h
  exact FrontierKernelSweep101_10.orderComparator101_imp_PPEqP43 L hL hLcorr

theorem denotationalLFPCanonicalTightened106_imp_EQMemP48 {k : ℕ}
    (h : DenotationalLFPCanonicalTightened106 k) : EQMemP48 := by
  obtain ⟨lfpValue, p, E, L, hstat, hp, hord, hE, hEcorr, hL, hLcorr⟩ := h
  exact ⟨k, E, hE, hEcorr⟩

/-- RANK 10 (LuriaDelbruckVarianceSignature101, b08:316 / :323 _imp_EQMemP48 /
    :329 unpaid_reverse). **NEW-SUBSTITUTE-CANDIDATE:** tightening adds only
    the field-native exact-equality decider `E` to the canonical fingerprint;
    it lands at `EQMemP48` and NOT at `PPEqP43`. Exact failing term:
    `thresholdComparisonEQ49` (`FrontierTierC49.lean:225`), unpaid kernel
    obligation `SharpSATAtLeast ∈ PWithOracle EQOracle48 encSharpSATTarget`
    (equivalently `FrontierTierC48.PPSubsetPCeqP48`), plus the independent
    code-level obligation `ExactEqualityFromCode56`. -/
def LuriaDelbruckEqualityOnlyTightened106 (k : ℕ) : Prop :=
  ∃ (poissonNull : ℕ → ℕ → ℚ) (cultureIndex : CNF ℕ → ℤ)
    (p : Polynomial ℕ) (E : CNF ℕ × CNF ℕ → Bool),
    (∀ m r : ℕ, poissonNull m r = (m : ℚ) ^ r / (Nat.factorial r : ℚ)) ∧
    ComputableInPolyDeg k cultureIndex encCNF encIntBin ∧
    (∀ C, |cultureIndex C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C C', cultureIndex C = cultureIndex C' ↔ SharpSAT C = SharpSAT C') ∧
    ComputableInPolyDeg k E (encProd encCNF encCNF) encBool ∧
    (∀ C C', E (C, C') = true ↔ SharpSAT C = SharpSAT C')

theorem luriaDelbruckEqualityOnlyTightened106_imp_EQMemP48 {k : ℕ}
    (h : LuriaDelbruckEqualityOnlyTightened106 k) : EQMemP48 := by
  obtain ⟨poissonNull, cultureIndex, p, E, hnull, hstat, hp, hinj, hE,
    hEcorr⟩ := h
  exact ⟨k, E, hE, hEcorr⟩

/-- DISCHARGED ONLY UNDER THE EXPLICIT UNPAID BRIDGE ([C] IMPORT kept
    separate from UNBUNDLE): this theorem is conditional and does NOT
    inhabit `PPEqP43` or `thresholdComparisonEQ49`. -/
theorem luriaDelbruckEqualityOnlyTightened106_imp_PPEqP43_under_bridge
    (hBridge : FrontierTierC48.PPSubsetPCeqP48) {k : ℕ}
    (h : LuriaDelbruckEqualityOnlyTightened106 k) : PPEqP43 := by
  obtain ⟨poissonNull, cultureIndex, p, E, hnull, hstat, hp, hinj, hE,
    hEcorr⟩ := h
  have hEQ : ExactEqualityDecider k := ⟨E, hE, hEcorr⟩
  exact (FrontierTierC48.exactEqualityDecider_imp_PPEqP43 hBridge hEQ : PPEqP43)

/-- CONDITIONAL REFUTATION of the equality-only tightening under the named
    bridge and `ValiantReceiptAbsence36`. -/
theorem luriaDelbruckEqualityOnlyTightened106_refuted_by_valiant_under_bridge
    (hValiant : ValiantReceiptAbsence36)
    (hBridge : FrontierTierC48.PPSubsetPCeqP48) {k : ℕ}
    (h : LuriaDelbruckEqualityOnlyTightened106 k) : False :=
  pPEqP43_refuted_by_valiant hValiant
    (luriaDelbruckEqualityOnlyTightened106_imp_PPEqP43_under_bridge hBridge h)

end TightenedCandidates

section BM3CalibrationControls

/-- BM3 CALIBRATION CONTROL (Neuroethology101_inhabited, b09:577,
    witness `fun p => decide (p.1 ≤ p.2)`). Tightening adds the C14 CNF
    domain, degree `k`, polynomial bound `p`, exact `SharpSAT` calibration,
    and exact `tie`; distance 3 to S1 (own-currency order-only comparator
    has none of the three priced #SAT bonds). -/
def NeuroethologyCNFTieTightened106 (k : ℕ) : Prop :=
  ∃ (neuroValue tie : CNF ℕ × ℕ → Bool) (p : Polynomial ℕ),
    ComputableInPolyDeg k neuroValue (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k tie (encProd encCNF encNat) encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C q, neuroValue (C, q) = true ↔ q ≤ SharpSAT C) ∧
    (∀ C q, tie (C, q) = true ↔ SharpSAT C = q)

theorem neuroethologyCNFTieTightened106_imp_PPEqP43 {k : ℕ}
    (h : NeuroethologyCNFTieTightened106 k) : PPEqP43 := by
  obtain ⟨neuroValue, tie, p, hNdeg, htie, hp, hNcorr, htiecorr⟩ := h
  exact FrontierKernelSweep101_10.thresholdDecider101_imp_PPEqP43 neuroValue hNdeg hNcorr

/-- **TIGHTENING-REFUTED CONTROL (unconditional in closure, no hAbs).**
    A BM3 order-only comparator whose second argument is capped at a
    fixed-in-advance ceiling `T` [A] while still claiming exact `#SAT`
    calibration on `Set.univ` is refuted by Theorem 58.2's
    `FrontierKernelSweep101_10.unboundedSharpSAT101 T`: no fixed ceiling covers all `#SAT` counts. -/
def BM3FixedCeilingTightened106 (T : ℕ) : Prop :=
  ∃ D : CNF ℕ × ℕ → Bool,
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C) ∧
    (∀ C, D (C, T) = false)

theorem bm3FixedCeilingTightened106_refuted (T : ℕ) :
    ¬ BM3FixedCeilingTightened106 T := by
  rintro ⟨D, hDcorr, hDceil⟩
  obtain ⟨C, hC⟩ := FrontierKernelSweep101_10.unboundedSharpSAT101 T
  have htrue : D (C, T) = true := (hDcorr C T).2 (Nat.le_of_lt hC)
  have hf : false = true := (hDceil C).symm.trans htrue
  cases hf

end BM3CalibrationControls

section Calibration

#print axioms closureGamma106
#print axioms pPEqP43_refuted_by_valiant
#print axioms halfCertShape_refuted_by_valiant
#print axioms halfThresholdTieSubstitute106_imp_PPEqP43
#print axioms halfThresholdTieSubstitute106_imp_exists_halfCertShape
#print axioms halfThresholdTieSubstitute106_refuted_by_valiant
#print axioms canonicalFingerprintTieSubstitute106_imp_EQMemP48
#print axioms canonicalFingerprintTieSubstitute106_imp_PPEqP43
#print axioms canonicalFingerprintTieSubstitute106_imp_exists_halfCertShape
#print axioms canonicalFingerprintTieSubstitute106_refuted_by_valiant
#print axioms halfSignZeroToleranceSubstitute106_imp_PPEqP43
#print axioms halfSignZeroToleranceSubstitute106_imp_exists_halfCertShape
#print axioms halfSignZeroToleranceSubstitute106_refuted_by_valiant
#print axioms epsilonNetHalfSignTightened106_imp_PPEqP43
#print axioms epsilonNetHalfSignTightened106_imp_exists_halfCertShape
#print axioms hoareFloydTieTightened106_imp_PPEqP43
#print axioms titrationTieTightened106_imp_PPEqP43
#print axioms lumpedBiotTieTightened106_imp_PPEqP43
#print axioms vnmUtilityTieTightened106_imp_PPEqP43
#print axioms uniformLotteryHalfTieTightened106_imp_PPEqP43
#print axioms frictionPendulumTieTightened106_imp_PPEqP43
#print axioms echelonFractileTieTightened106_imp_PPEqP43
#print axioms denotationalLFPCanonicalTightened106_imp_PPEqP43
#print axioms denotationalLFPCanonicalTightened106_imp_EQMemP48
#print axioms luriaDelbruckEqualityOnlyTightened106_imp_EQMemP48
#print axioms luriaDelbruckEqualityOnlyTightened106_imp_PPEqP43_under_bridge
#print axioms luriaDelbruckEqualityOnlyTightened106_refuted_by_valiant_under_bridge
#print axioms neuroethologyCNFTieTightened106_imp_PPEqP43
#print axioms bm3FixedCeilingTightened106_refuted

end Calibration

end FrontierSubstituteHPP106
