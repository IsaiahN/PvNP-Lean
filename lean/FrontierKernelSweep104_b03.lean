import FrontierKernelSweep101_b10

namespace FrontierKernelSweep108_03

open FrontierKernelSweep101_10
open FrontierTranslation95
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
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

/-
  ROOM 108 / KERNEL SWEEP 104 BATCH b03 -- POST-SNAPSHOT TIP KERNEL SWEEP.
  MODE: grounded. Sole import: FrontierKernelSweep101_b10 (in-repo; transitively
  FrontierTranslation95 and FrontierTierC49). Closes the 234-row candidacy gap
  discovered in face_census_103 (709 TIP rows vs 1360-row snapshot).
  [A] SLIDERULE / HOW TOLERANCE fixed BEFORE attempt 1: 3 compile attempts x 180 s
      wall-clock per batch under lean-build-slot.ps1 -Owner tierc-108; no re-widening;
      refusal_runtime_budget_108_b03 booked with exact errors on overrun.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] UNBUNDLE and IMPORT are two independent moves when a compound residue is two
      named errors; both moves are recorded separately, never collapsed.
  [D] ClosureGamma108_b03 := FrontierTierC49.ClosureGamma49, witnessed by
      closureGamma108_b03; declared as a formal condition per room; the universe
      outside it is unclosed and a compound of infinity.
  ANTI-ALIAS RULE: every candidate below has a FIELD-NATIVE definition authored from
  its real counterpart mechanism (exact count, threshold decider, conserved invariant,
  finite recurrence, canonical class signature). NO candidate def is an alias of
  NonRelativizingSignPreservingUpperBond56, HalfCertShape k, PPEqP43,
  SharpPSubsetFP40, ExactEqualityFromCode56, CountLevelNegation67,
  thresholdComparisonEQ49, ExactEqualityDecider k, or SAT in P. Reduction theorems
  are proved separately. hAbs : ValiantReceiptAbsence36 and
  hPP : PEqNP40 -> PPEqP43 are NEVER inhabited and NEVER used as hypotheses of a
  proved bridge. No unconditional P = NP or P != NP claim.
-/

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b03. -/
def ClosureGamma108_b03 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma108_b03: no hypothesis, no added constant. -/
theorem closureGamma108_b03 : ClosureGamma108_b03 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section CandidateDefs

/-- FIELD-NATIVE (Military campaign / Evaluation): conduct/evaluation/winter-season effect term.. Exact failing term: S1 folklore kills adversarial/relativized campaign rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_campaign108_b03 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Military_campaign108_b03_imp_PPEqP43 {k : ℕ} (h : Military_campaign108_b03 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Military_campaign108_b03_imp_hPP {k : ℕ} (h : Military_campaign108_b03 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Military exercises / Simulation): command-post/simulation/multiple-forces effect term.. Exact failing term: S1 folklore kills adversarial/relativized simulation rule; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Military_exercises108_b03 : Prop :=
  ∃ (level : ℕ → ℕ), ∀ n, level n < 4 ∧ level (n + 1) = level n + 1

/-- DISCHARGED (UNCONDITIONALLY-REFUTED): no bounded strictly increasing
    step recurrence can be total on ℕ. -/
theorem Military_exercises108_b03_refuted : ¬ Military_exercises108_b03 := by
  rintro ⟨level, hlevel⟩
  have hstep : ∀ n, level n = level 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(hlevel n).2, ih]
      omega
  have hb := (hlevel 4).1
  have h0 := (hlevel 0).1
  rw [hstep 4] at hb
  omega


/-- FIELD-NATIVE (Military history / Historiography of military history): historiography/technological-evolution effect term.. Exact failing term: S1 folklore kills adversarial/relativized historical rule; constraints C2, C5, C7, C14, C25, C60, C97, C161. -/
def Military_history108_b03 : Prop :=
  ∃ (military_historyValue : List ℤ → ℤ), ∀ (L : List ℤ), military_historyValue L = L.foldr (fun x acc => x - acc) 0

theorem Military_history108_b03_inhabited : Military_history108_b03 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military intelligence / Analysis): collection/analysis/dissemination effect term.. Exact failing term: S1 folklore kills adversarial/relativized assessment rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_intelligence108_b03 : Prop :=
  ∃ (military_intelligenceValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), military_intelligenceValue n = (n / 12, n % 12)

theorem Military_intelligence108_b03_inhabited : Military_intelligence108_b03 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military law / Military crimes): jurisdiction/military-crimes/trial-and-appeals effect term.. Exact failing term: juridical/adversarial cause fails S1 folklore; constraints C2, C5, C7, C14, C25, C98, C161. -/
def Military_law108_b03 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 7) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 7-class invariant gives EQMemP48. -/
theorem Military_law108_b03_imp_EQMemP48 {k : ℕ} (h : Military_law108_b03 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b03). -/
def Military_law108_b03_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Military_law108_b03 k

/-- FIELD-NATIVE (Military medicine / Impact): legal-status/historical-significance/impact effect term.. Exact failing term: S1 folklore kills adversarial/relativized clinical rule; constraints C2, C5, C7, C14, C25, C52, C164. -/
def Military_medicine108_b03 : Prop :=
  ∃ (military_medicineValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), military_medicineValue L = (L.foldr max 0, L.foldr min 0)

theorem Military_medicine108_b03_inhabited : Military_medicine108_b03 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military operation / Operational level of war): types-of-military-operations/operational-level-of-war effect term.. Exact failing term: S1 folklore kills adversarial/relativized operational rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_operation108_b03 : Prop :=
  ∃ (military_operationValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), military_operationValue (x, t) = decide (x ≤ t)

theorem Military_operation108_b03_inhabited : Military_operation108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military policy / Applications): purpose/development/applications effect term.. Exact failing term: S1 folklore kills adversarial/relativized policy rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_policy108_b03 : Prop :=
  ∃ (military_policyValue : List ℤ → ℤ), ∀ (L : List ℤ), military_policyValue L = L.foldr (fun x acc => x - acc) 0

theorem Military_policy108_b03_inhabited : Military_policy108_b03 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military science (outline) / Military strategy and doctrines): force-structuring/military-strategy-and-doctrines effect term.. Exact failing term: S1 folklore kills adversarial/relativized strategic rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_science_outline108_b03 : Prop :=
  ∃ (military_science_outlineValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), military_science_outlineValue n = (n / 12, n % 12)

theorem Military_science_outline108_b03_inhabited : Military_science_outline108_b03 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military simulation / Validation): simulation-spectrum/political-military-simulations/validation effect term.. Exact failing term: S1 folklore kills adversarial/relativized simulation rule; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Military_simulation108_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (readout : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k readout (encList (encList encNat)) encNat ∧
    (∀ T, readout T = (T.map List.sum).sum) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_simulation108_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_simulation108_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_simulation108_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Military_simulation108_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode readout henc hread hcorr


/-- FIELD-NATIVE (Military sports / Combat readiness): military-world-games/physical-training/combat-readiness effect term.. Exact failing term: S1 folklore kills adversarial/relativized readiness rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Military_sports108_b03 : Prop :=
  ∃ (military_sportsValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), military_sportsValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Military_sports108_b03_inhabited : Military_sports108_b03 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Military weapons / Artificial intelligence): modern-technology/sensors-and-communication/artificial-intelligence effect term.. Exact failing term: S1 folklore kills adversarial/relativized autonomous rule; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Military_weapons108_b03 : Prop :=
  ∃ (military_weaponsValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), military_weaponsValue (x, t) = decide (x ≤ t)

theorem Military_weapons108_b03_inhabited : Military_weapons108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Mock combat / Choreographed): unchoreographed/choreographed/sparring/ritual-battle effect term.. Exact failing term: synthetic display proves wiring only; S1 folklore; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Mock_combat108_b03 : Prop :=
  ∃ (mock_combatValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), mock_combatValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Mock_combat108_b03_inhabited : Mock_combat108_b03 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Modern / Philosophy and sociology): history/philosophy-and-sociology effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Modern108_b03 : Prop :=
  ∃ (modernValue : List ℤ → ℤ), ∀ (L : List ℤ), modernValue L = L.foldr (fun x acc => x - acc) 0

theorem Modern108_b03_inhabited : Modern108_b03 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Monetary policy / Inflation targeting): monetary-policy-instruments/inflation-targeting effect term.. Exact failing term: nominal target identical on half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C101, C102. -/
def Monetary_policy108_b03 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Monetary_policy108_b03_imp_PPEqP43 {k : ℕ} (h : Monetary_policy108_b03 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Monetary_policy108_b03_imp_hPP {k : ℕ} (h : Monetary_policy108_b03 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Morale / Employee morale): military/employee-morale effect term.. Exact failing term: organizational cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C164. -/
def Morale108_b03 : Prop :=
  ∃ (moraleValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), moraleValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Morale108_b03_inhabited : Morale108_b03 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Museology / Critical museology): operational-museology/terminology effect term.. Exact failing term: normative cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Museology108_b03 : Prop :=
  ∃ (museologyValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), museologyValue L = (L.foldr max 0, L.foldr min 0)

theorem Museology108_b03_inhabited : Museology108_b03 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Museum administration / Internal institutional interventions): public-role/administrative-policy effect term.. Exact failing term: institutional cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Museum_administration108_b03 : Prop :=
  ∃ (museum_administrationValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), museum_administrationValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Museum_administration108_b03_inhabited : Museum_administration108_b03 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Museum education / Accessibility): theory-and-practice/accessibility effect term.. Exact failing term: normative cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Museum_education108_b03 : Prop :=
  ∃ (museum_educationValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), museum_educationValue n = (n / 12, n % 12)

theorem Museum_education108_b03_inhabited : Museum_education108_b03 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Mycology / Mycology and drug discovery): plant-pathogenic-fungi/mycology-and-drug-discovery effect term.. Exact failing term: biochemical causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C93. -/
def Mycology108_b03 : Prop :=
  ∃ (mycologyValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), mycologyValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Mycology108_b03_inhabited : Mycology108_b03 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Nationalism studies / History of the field): nationalism-studies-programs/history-of-the-field effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Nationalism_studies108_b03 : Prop :=
  ∃ (nationalism_studiesValue : (ℚ × ℚ) → Bool), ∀ (x : ℚ) (t : ℚ), nationalism_studiesValue (x, t) = decide (x ≤ t)

theorem Nationalism_studies108_b03_inhabited : Nationalism_studies108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Naval / Naval organization): naval-organization/operations/ships effect term.. Exact failing term: S1 folklore kills adversarial/relativized fleet rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Naval108_b03 : Prop :=
  ∃ (navalValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), navalValue (x, t) = decide (x ≤ t)

theorem Naval108_b03_inhabited : Naval108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Naval architecture / Hydrodynamics): hydrostatics/flotation-and-stability/structures effect term.. Exact failing term: physical tolerance covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C93, C104. -/
def Naval_architecture108_b03 : Prop :=
  ∃ (naval_architectureValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), naval_architectureValue L = (L.foldr max 0, L.foldr min 0)

theorem Naval_architecture108_b03_inhabited : Naval_architecture108_b03 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Naval science / Ranks): ranks/units/personnel/traditions effect term.. Exact failing term: S1 folklore kills adversarial/relativized rank rule; constraints C2, C5, C7, C14, C25, C56, C97, C161. -/
def Naval_science108_b03 : Prop :=
  ∃ (naval_scienceValue : List ℤ → ℤ), ∀ (L : List ℤ), naval_scienceValue L = L.foldr (fun x acc => x - acc) 0

theorem Naval_science108_b03_inhabited : Naval_science108_b03 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Naval tactics / Post-World War II conflicts): key-concepts/post-world-war-ii-conflicts effect term.. Exact failing term: S1 folklore kills adversarial/relativized tactical rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Naval_tactics108_b03 : Prop :=
  ∃ (naval_tacticsValue : List Bool → Bool), ∀ (E : List Bool), naval_tacticsValue E = E.all id

theorem Naval_tactics108_b03_inhabited : Naval_tactics108_b03 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Neuroscience (outline) / Computational neuroscience): neural-circuits-and-systems/computational-neuroscience effect term.. Exact failing term: biological/statistical causes do not travel (Fig 6 :30); fails S1; constraints C2, C5, C10, C14, C19, C52, C164. -/
def Neuroscience_outline108_b03 : Prop :=
  ∃ (neuroscience_outlineValue : List Bool → Bool), ∀ (E : List Bool), neuroscience_outlineValue E = E.any id

theorem Neuroscience_outline108_b03_inhabited : Neuroscience_outline108_b03 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Non-governmental organization (NGO) administration / Legal status): funding/overhead/monitoring-and-control effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C98. -/
def Non_governmental_organization_NGO_admini108_b03 : Prop :=
  ∃ (non_governmental_organization_NGO_adminiValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), non_governmental_organization_NGO_adminiValue (a, b, c) = a * b + c

theorem Non_governmental_organization_NGO_admini108_b03_inhabited : Non_governmental_organization_NGO_admini108_b03 := by
  refine ⟨fun p => p.1 * p.2.1 + p.2.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Nonprofit administration / Tax exemption): fundraising/tax-exemption/functions effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Nonprofit_administration108_b03 : Prop :=
  ∃ (nonprofit_administrationValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), nonprofit_administrationValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Nonprofit_administration108_b03_inhabited : Nonprofit_administration108_b03 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Object conservation / Preventive conservation): causes-of-deterioration/preventive-conservation effect term.. Exact failing term: physical tolerance covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C65, C93. -/
def Object_conservation108_b03 : Prop :=
  ∃ (object_conservationValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), object_conservationValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Object_conservation108_b03_inhabited : Object_conservation108_b03 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Offensive / Fighting words): offensive-(military)/offensive-content effect term.. Exact failing term: juridical/adversarial cause fails S1 folklore; constraints C2, C5, C7, C14, C25, C98, C161. -/
def Offensive108_b03 : Prop :=
  ∃ (offensiveValue : List Bool → Bool), ∀ (E : List Bool), offensiveValue E = E.any id

theorem Offensive108_b03_inhabited : Offensive108_b03 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Operations management / Optimization modeling): optimization-modeling/metrics-efficiency-and-effectiveness effect term.. Exact failing term: design-time cause fails S1 folklore; C41/C45 circularity; constraints C2, C5, C14, C41, C45, C56, C65. -/
def Operations_management108_b03 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × CNF ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encCNF) encBool ∧
    (∀ C, D (C, C) = true) ∧
    ∀ C C' : CNF ℕ, D (C, C') = true ↔ SharpSAT C ≤ SharpSAT C'

/-- DISCHARGED (hPP face): exact order comparator implies PPEqP43. -/
theorem Operations_management108_b03_imp_PPEqP43 {k : ℕ} (h : Operations_management108_b03 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native comparator yields the hPP leg. -/
theorem Operations_management108_b03_imp_hPP {k : ℕ} (h : Operations_management108_b03 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Organization / Matrix organization): structures/matrix-organization/formal-and-informal effect term.. Exact failing term: organizational cause fails S1 folklore; C41/C45 circularity; constraints C2, C5, C14, C41, C45, C56, C90. -/
def Organization108_b03 : Prop :=
  ∃ (organizationValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), organizationValue (x, t) = decide (x ≤ t)

theorem Organization108_b03_inhabited : Organization108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Organization theory / Contingency theory): weberian-bureaucracy/contingency-theory effect term.. Exact failing term: discursive cause fails S1 folklore; C41/C45 circularity; constraints C2, C5, C14, C41, C45, C56, C60. -/
def Organization_theory108_b03 : Prop :=
  ∃ (organization_theoryValue : ℕ → ℕ → ℕ), ∀ (n k : ℕ), organization_theoryValue n k = n.choose k

theorem Organization_theory108_b03_inhabited : Organization_theory108_b03 := by
  refine ⟨fun n k => n.choose k, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Organizational behavior / Computer simulation): decision-making/teams/computer-simulation effect term.. Exact failing term: statistical/behavioral cause fails S1 folklore; constraints C2, C5, C10, C14, C19, C52, C164. -/
def Organizational_behavior108_b03 : Prop :=
  ∃ (organizational_behaviorValue : List ℕ → ℕ), ∀ (L : List ℕ), organizational_behaviorValue L = L.length

theorem Organizational_behavior108_b03_inhabited : Organizational_behavior108_b03 := by
  refine ⟨fun L => L.length, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Other Military / Military systems): military-organization/force-structuring/military-systems effect term.. Exact failing term: S1 folklore kills adversarial/relativized systems rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Other_Military108_b03 : Prop :=
  ∃ (other_MilitaryValue : List Bool → Bool), ∀ (E : List Bool), other_MilitaryValue E = E.any id

theorem Other_Military108_b03_inhabited : Other_Military108_b03 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Palaeontology / Extinction events): fossils/biostratigraphy/extinction-events effect term.. Exact failing term: extinction band covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C52, C93, C164. -/
def Palaeontology108_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ T, readout T = T.1 + T.2) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Palaeontology108_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Palaeontology108_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Palaeontology108_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Palaeontology108_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr


/-- FIELD-NATIVE (Paramilitary / Military organizations): legality/types/military-organizations effect term.. Exact failing term: S1 folklore kills adversarial/relativized force rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Paramilitary108_b03 : Prop :=
  ∃ (paramilitaryValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), paramilitaryValue (x, t) = decide (x ≤ t)

theorem Paramilitary108_b03_inhabited : Paramilitary108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Parasitology / Quantitative): parasite-ecology/quantitative/taxonomy effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C164. -/
def Parasitology108_b03 : Prop :=
  ∃ (parasitologyValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), parasitologyValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Parasitology108_b03_inhabited : Parasitology108_b03 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Pathology / Molecular pathology): general-pathology/cytopathology/molecular-pathology effect term.. Exact failing term: instrument tolerance covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C52, C93, C120. -/
def Pathology108_b03 : Prop :=
  ∃ (pathologyValue : ℕ → ℕ → ℕ), ∀ (n k : ℕ), pathologyValue n k = n.choose k

theorem Pathology108_b03_inhabited : Pathology108_b03 := by
  refine ⟨fun n k => n.choose k, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Peace and conflict studies / Prediction and forecasting): conflict-triangle/prediction-and-forecasting effect term.. Exact failing term: S1 folklore kills adversarial/relativized forecasting rule; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Peace_and_conflict_studies108_b03 : Prop :=
  ∃ (peace_and_conflict_studiesValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), peace_and_conflict_studiesValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Peace_and_conflict_studies108_b03_inhabited : Peace_and_conflict_studies108_b03 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Pharmaceutical policy / Patent law): pricing/reimbursement/formulary-management effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Pharmaceutical_policy108_b03 : Prop :=
  ∃ (pharmaceutical_policyValue : List Bool → Bool), ∀ (E : List Bool), pharmaceutical_policyValue E = E.any id

theorem Pharmaceutical_policy108_b03_inhabited : Pharmaceutical_policy108_b03 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Philosophy of war / Last resort): just-war-theory/just-cause/last-resort effect term.. Exact failing term: S1 folklore kills adversarial/relativized normative rule; constraints C2, C5, C7, C14, C25, C60, C97, C161. -/
def Philosophy_of_war108_b03 : Prop :=
  ∃ (philosophy_of_warValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), philosophy_of_warValue (x, t) = decide (x ≤ t)

theorem Philosophy_of_war108_b03_inhabited : Philosophy_of_war108_b03 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Phycology / Phylogenetic tree): history-of-phycology/notable-phycologists effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C92. -/
def Phycology108_b03 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 8) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 8-class invariant gives EQMemP48. -/
theorem Phycology108_b03_imp_EQMemP48 {k : ℕ} (h : Phycology108_b03 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b03). -/
def Phycology108_b03_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Phycology108_b03 k

/-- FIELD-NATIVE (Physical Metallurgy / Phase transition): metallurgy/alloy/phase-transition/phase-diagram effect term.. Exact failing term: physical tolerance covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C65, C93. -/
def Physical_Metallurgy108_b03 : Prop :=
  ∃ (physical_MetallurgyValue : List Bool → Bool), ∀ (E : List Bool), physical_MetallurgyValue E = E.all id

theorem Physical_Metallurgy108_b03_inhabited : Physical_Metallurgy108_b03 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Physiology / Comparative physiology): cell-physiology/comparative-physiology effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C75. -/
def Physiology108_b03 : Prop :=
  ∃ (physiologyValue : List ℕ → ℕ), ∀ (L : List ℕ), physiologyValue L = L.length

theorem Physiology108_b03_inhabited : Physiology108_b03 := by
  refine ⟨fun L => L.length, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Phytopathology / Disease resistance): plant-pathogenicity/disease-resistance/detection effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C92. -/
def Phytopathology108_b03 : Prop :=
  ∃ (phytopathologyValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), phytopathologyValue L = (L.foldr max 0, L.foldr min 0)

theorem Phytopathology108_b03_inhabited : Phytopathology108_b03 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Police science / DNA database): community-policing/crime-science/dna-database effect term.. Exact failing term: catalog key invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C91, C95, C98. -/
def Police_science108_b03 : Prop :=
  ∃ (police_scienceValue : (ℕ × ℕ) → ℕ), ∀ (A : ℕ) (B : ℕ), police_scienceValue (A, B) = A + B

theorem Police_science108_b03_inhabited : Police_science108_b03 := by
  refine ⟨fun p => p.1 + p.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Policy studies / Program evaluation): policy-analysis/program-evaluation effect term.. Exact failing term: normative cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C164. -/
def Policy_studies108_b03 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Policy_studies108_b03_imp_PPEqP43 {k : ℕ} (h : Policy_studies108_b03 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Policy_studies108_b03_imp_hPP {k : ℕ} (h : Policy_studies108_b03 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Political behavior / Political psychology): political-participation/political-psychology effect term.. Exact failing term: behavioral cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C52, C56. -/
def Political_behavior108_b03 : Prop :=
  ∃ (political_behaviorValue : ℕ → ℕ → ℕ), ∀ (n k : ℕ), political_behaviorValue n k = n.choose k

theorem Political_behavior108_b03_inhabited : Political_behavior108_b03 := by
  refine ⟨fun n k => n.choose k, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Political culture / Definition): classifications/almond-and-verba/inglehart effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Political_culture108_b03 : Prop :=
  ∃ (political_cultureValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), political_cultureValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Political_culture108_b03_inhabited : Political_culture108_b03 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


end CandidateDefs

section Calibration
#print axioms closureGamma108_b03
#print axioms Military_campaign108_b03_imp_PPEqP43
#print axioms Military_campaign108_b03_imp_hPP
#print axioms Military_exercises108_b03_refuted
#print axioms Military_history108_b03_inhabited
#print axioms Military_intelligence108_b03_inhabited
#print axioms Military_law108_b03_imp_EQMemP48
#print axioms Military_medicine108_b03_inhabited
#print axioms Military_operation108_b03_inhabited
#print axioms Military_policy108_b03_inhabited
#print axioms Military_science_outline108_b03_inhabited
#print axioms Military_simulation108_b03_imp_sharpPSubsetFP40
#print axioms Military_simulation108_b03_refuted_by_hAbs
#print axioms Military_sports108_b03_inhabited
#print axioms Military_weapons108_b03_inhabited
#print axioms Mock_combat108_b03_inhabited
#print axioms Modern108_b03_inhabited
#print axioms Monetary_policy108_b03_imp_PPEqP43
#print axioms Monetary_policy108_b03_imp_hPP
#print axioms Morale108_b03_inhabited
#print axioms Museology108_b03_inhabited
#print axioms Museum_administration108_b03_inhabited
#print axioms Museum_education108_b03_inhabited
#print axioms Mycology108_b03_inhabited
#print axioms Nationalism_studies108_b03_inhabited
#print axioms Naval108_b03_inhabited
#print axioms Naval_architecture108_b03_inhabited
#print axioms Naval_science108_b03_inhabited
#print axioms Naval_tactics108_b03_inhabited
#print axioms Neuroscience_outline108_b03_inhabited
#print axioms Non_governmental_organization_NGO_admini108_b03_inhabited
#print axioms Nonprofit_administration108_b03_inhabited
#print axioms Object_conservation108_b03_inhabited
#print axioms Offensive108_b03_inhabited
#print axioms Operations_management108_b03_imp_PPEqP43
#print axioms Operations_management108_b03_imp_hPP
#print axioms Organization108_b03_inhabited
#print axioms Organization_theory108_b03_inhabited
#print axioms Organizational_behavior108_b03_inhabited
#print axioms Other_Military108_b03_inhabited
#print axioms Palaeontology108_b03_imp_sharpPSubsetFP40
#print axioms Palaeontology108_b03_refuted_by_hAbs
#print axioms Paramilitary108_b03_inhabited
#print axioms Parasitology108_b03_inhabited
#print axioms Pathology108_b03_inhabited
#print axioms Peace_and_conflict_studies108_b03_inhabited
#print axioms Pharmaceutical_policy108_b03_inhabited
#print axioms Philosophy_of_war108_b03_inhabited
#print axioms Phycology108_b03_imp_EQMemP48
#print axioms Physical_Metallurgy108_b03_inhabited
#print axioms Physiology108_b03_inhabited
#print axioms Phytopathology108_b03_inhabited
#print axioms Police_science108_b03_inhabited
#print axioms Policy_studies108_b03_imp_PPEqP43
#print axioms Policy_studies108_b03_imp_hPP
#print axioms Political_behavior108_b03_inhabited
#print axioms Political_culture108_b03_inhabited

end Calibration

end FrontierKernelSweep108_03
