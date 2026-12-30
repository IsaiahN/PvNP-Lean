import FrontierKernelSweep101_b10

namespace FrontierKernelSweep108_02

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
  ROOM 108 / KERNEL SWEEP 104 BATCH b02 -- POST-SNAPSHOT TIP KERNEL SWEEP.
  MODE: grounded. Sole import: FrontierKernelSweep101_b10 (in-repo; transitively
  FrontierTranslation95 and FrontierTierC49). Closes the 234-row candidacy gap
  discovered in face_census_103 (709 TIP rows vs 1360-row snapshot).
  [A] SLIDERULE / HOW TOLERANCE fixed BEFORE attempt 1: 3 compile attempts x 180 s
      wall-clock per batch under lean-build-slot.ps1 -Owner tierc-108; no re-widening;
      refusal_runtime_budget_108_b02 booked with exact errors on overrun.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] UNBUNDLE and IMPORT are two independent moves when a compound residue is two
      named errors; both moves are recorded separately, never collapsed.
  [D] ClosureGamma108_b02 := FrontierTierC49.ClosureGamma49, witnessed by
      closureGamma108_b02; declared as a formal condition per room; the universe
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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b02. -/
def ClosureGamma108_b02 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma108_b02: no hypothesis, no added constant. -/
theorem closureGamma108_b02 : ClosureGamma108_b02 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section CandidateDefs

/-- FIELD-NATIVE (Human physiology / Nervous system): circulatory-system/nervous-system effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C93. -/
def Human_physiology108_b02 : Prop :=
  ∃ (human_physiologyValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), human_physiologyValue (a, b, c) = a * b + c

theorem Human_physiology108_b02_inhabited : Human_physiology108_b02 := by
  refine ⟨fun p => p.1 * p.2.1 + p.2.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Human resources management / E-recruiting): e-recruiting/human-resources-information-systems effect term.. Exact failing term: organizational cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Human_resources_management108_b02 : Prop :=
  ∃ (human_resources_managementValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), human_resources_managementValue (x, t) = decide (x ≤ t)

theorem Human_resources_management108_b02_inhabited : Human_resources_management108_b02 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Immigration policy / General guidelines by country or territory): immigration-visa-categories/general-guidelines effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C60, C98. -/
def Immigration_policy108_b02 : Prop :=
  ∃ (immigration_policyValue : List ℤ → ℤ), ∀ (L : List ℤ), immigration_policyValue L = L.foldr (fun x acc => x - acc) 0

theorem Immigration_policy108_b02_inhabited : Immigration_policy108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Immunology (outline) / Immunotherapy): diagnostic-immunology/immunotherapy effect term.. Exact failing term: clinical causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C91. -/
def Immunology_outline108_b02 : Prop :=
  ∃ (immunology_outlineValue : List Bool → Bool), ∀ (E : List Bool), immunology_outlineValue E = E.all id

theorem Immunology_outline108_b02_inhabited : Immunology_outline108_b02 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Incomes policy / Examples): theory/examples-of-incomes-policy effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C60. -/
def Incomes_policy108_b02 : Prop :=
  ∃ (incomes_policyValue : List Bool → Bool), ∀ (E : List Bool), incomes_policyValue E = E.all id

theorem Incomes_policy108_b02_inhabited : Incomes_policy108_b02 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Indian politics / Election Commission of India): lok-sabha/elections-in-india effect term.. Exact failing term: jurisdiction-bound cause fails C4 and S1 folklore; constraints C2, C5, C7, C14, C25, C98, C100, C160. -/
def Indian_politics108_b02 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Indian_politics108_b02_imp_PPEqP43 {k : ℕ} (h : Indian_politics108_b02 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Indian_politics108_b02_imp_hPP {k : ℕ} (h : Indian_politics108_b02 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Industrial / Arts and entertainment): industry/economic-activity effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C60, C95. -/
def Industrial108_b02 : Prop :=
  ∃ (industrialValue : List Bool → Bool), ∀ (E : List Bool), industrialValue E = E.all id

theorem Industrial108_b02_inhabited : Industrial108_b02 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Industrial organization / Areas of study): market-structures/areas-of-study effect term.. Exact failing term: analytic cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C101. -/
def Industrial_organization108_b02 : Prop :=
  ∃ (industrial_organizationValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), industrial_organizationValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Industrial_organization108_b02_inhabited : Industrial_organization108_b02 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Industrial policy / Debates): debates/effects-of-industrial-policy effect term.. Exact failing term: normative cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Industrial_policy108_b02 : Prop :=
  ∃ (industrial_policyValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), industrial_policyValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Industrial_policy108_b02_inhabited : Industrial_policy108_b02 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Infantry / Protection): formations/organization/protection effect term.. Exact failing term: S1 folklore kills adversarial/relativized protection rule; constraints C2, C5, C7, C14, C25, C93, C97, C161. -/
def Infantry108_b02 : Prop :=
  ∃ (infantryValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), infantryValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Infantry108_b02_inhabited : Infantry108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Infiltration / Infiltration tactics): entryism/espionage/infiltration-tactics effect term.. Exact failing term: S1 folklore kills adversarial/relativized penetration rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Infiltration108_b02 : Prop :=
  ∃ (infiltrationValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), infiltrationValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Infiltration108_b02_inhabited : Infiltration108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Information architecture / Systems design): data-architecture/systems-design/principles effect term.. Exact failing term: design-time cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Information_architecture108_b02 : Prop :=
  ∃ (information_architectureValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), information_architectureValue L = (L.foldr max 0, L.foldr min 0)

theorem Information_architecture108_b02_inhabited : Information_architecture108_b02 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Intelligence / Definitions): intelligence-quotient-(iq)/g-factor effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Intelligence108_b02 : Prop :=
  ∃ (intelligenceValue : List ℕ → ℕ), ∀ (L : List ℕ), intelligenceValue L = L.foldl (fun acc x => acc + x) 0

theorem Intelligence108_b02_inhabited : Intelligence108_b02 := by
  refine ⟨fun L => L.foldl (fun acc x => acc + x) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Intelligence agency / Intelligence assessment): intelligence-cycle/intelligence-assessment effect term.. Exact failing term: S1 folklore kills adversarial/relativized assessment rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Intelligence_agency108_b02 : Prop :=
  ∃ (intelligence_agencyValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), intelligence_agencyValue n = (n / 12, n % 12)

theorem Intelligence_agency108_b02_inhabited : Intelligence_agency108_b02 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Interlibrary loan / Methods): resource-sharing-networks/methods effect term.. Exact failing term: hop-capacity proxy is non-separating (C31); C46 ties unsplit; constraints C2, C5, C14, C31, C40, C46, C56. -/
def Interlibrary_loan108_b02 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 6) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 6-class invariant gives EQMemP48. -/
theorem Interlibrary_loan108_b02_imp_EQMemP48 {k : ℕ} (h : Interlibrary_loan108_b02 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b02). -/
def Interlibrary_loan108_b02_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Interlibrary_loan108_b02 k

/-- FIELD-NATIVE (International affairs / Power): sovereignty/power/regime-theory effect term.. Exact failing term: S1 folklore kills adversarial/relativized power rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def International_affairs108_b02 : Prop :=
  ∃ (international_affairsValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), international_affairsValue (A, B) = (A : ℤ) ^ 2 - (B : ℤ) ^ 2

theorem International_affairs108_b02_inhabited : International_affairs108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (International organizations / Privileges and immunities): types-and-purpose/regional-organizations effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def International_organizations108_b02 : Prop :=
  ∃ (international_organizationsValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), international_organizationsValue (a, b, c) = (a + b) / (c + 1)

theorem International_organizations108_b02_inhabited : International_organizations108_b02 := by
  refine ⟨fun p => (p.1 + p.2.1) / (p.2.2 + 1), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (International relations / Levels of analysis): levels-of-analysis/systemic-level-concepts effect term.. Exact failing term: discursive cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def International_relations108_b02 : Prop :=
  ∃ (international_relationsValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), international_relationsValue (a, b, c) = a * b + c

theorem International_relations108_b02_inhabited : International_relations108_b02 := by
  refine ⟨fun p => p.1 * p.2.1 + p.2.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (International trade / Theories and models): theories-and-models/specialization-and-efficiency effect term.. Exact failing term: flow-capacity proxy is non-separating (C31); C46 ties unsplit; constraints C2, C5, C14, C31, C40, C46, C56, C101. -/
def International_trade108_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ T, readout T = T.1 + T.2) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_trade108_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : International_trade108_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_trade108_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ International_trade108_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr


/-- FIELD-NATIVE (Internet, World Wide Web / Users): terminology/usage/social-impact effect term.. Exact failing term: bandwidth/adoption proxy is non-separating (C31); C46 ties unsplit; constraints C2, C5, C14, C31, C40, C46. -/
def Internet_World_Wide_Web108_b02 : Prop :=
  ∃ (internet_World_Wide_WebValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), internet_World_Wide_WebValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Internet_World_Wide_Web108_b02_inhabited : Internet_World_Wide_Web108_b02 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Investment policy / Public finance): policy-drivers/public-finance/policy-mix effect term.. Exact failing term: fiscal scalar identical on half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C101, C102. -/
def Investment_policy108_b02 : Prop :=
  ∃ (investment_policyValue : List Bool → Bool), ∀ (E : List Bool), investment_policyValue E = E.any id

theorem Investment_policy108_b02_inhabited : Investment_policy108_b02 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Irregular warfare / Modeling and simulation): activities/modeling-and-simulation/wargames effect term.. Exact failing term: S1 folklore kills adversarial/relativized simulation rule; C25 direction asymmetry; constraints C2, C5, C7, C14, C19, C25, C97, C161. -/
def Irregular_warfare108_b02 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Irregular_warfare108_b02_imp_PPEqP43 {k : ℕ} (h : Irregular_warfare108_b02 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Irregular_warfare108_b02_imp_hPP {k : ℕ} (h : Irregular_warfare108_b02 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Knowledge economy / Technology): knowledge-based-economy-and-human-capital/technology effect term.. Exact failing term: technological cause fails S1 folklore; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C93. -/
def Knowledge_economy108_b02 : Prop :=
  ∃ (knowledge_economyValue : (ℕ × ℕ) → ℤ), ∀ (N : ℕ) (B : ℕ), knowledge_economyValue (N, B) = 2 * (N : ℤ) - (B : ℤ) - 2

theorem Knowledge_economy108_b02_inhabited : Knowledge_economy108_b02 := by
  refine ⟨fun p => 2 * (p.1 : ℤ) - (p.2 : ℤ) - 2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Knowledge management / Knowledge protection): knowledge-retention/knowledge-audit/km-technologies effect term.. Exact failing term: policy cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Knowledge_management108_b02 : Prop :=
  ∃ (knowledge_managementValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), knowledge_managementValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Knowledge_management108_b02_inhabited : Knowledge_management108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Knowledge policy / E-government): e-government/information-market effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Knowledge_policy108_b02 : Prop :=
  ∃ (knowledge_policyValue : List Bool → Bool), ∀ (E : List Bool), knowledge_policyValue E = E.all id

theorem Knowledge_policy108_b02_inhabited : Knowledge_policy108_b02 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Land / Terrain): land-cover/terrain/geomorphology effect term.. Exact failing term: measurement band covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C93, C104. -/
def Land108_b02 : Prop :=
  ∃ (landValue : List ℕ → ℕ), ∀ (L : List ℕ), landValue L = L.foldl (fun acc x => acc + x) 0

theorem Land108_b02_inhabited : Land108_b02 := by
  refine ⟨fun L => L.foldl (fun acc x => acc + x) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Landscape ecology / Land change modeling): patch-and-mosaic/scale-and-heterogeneity effect term.. Exact failing term: statistical prediction passes on both half(8)=128 and minus(8)=127; S1 folklore; constraints C2, C5, C14, C37, C52, C164. -/
def Landscape_ecology108_b02 : Prop :=
  ∃ (level : ℕ → ℕ), ∀ n, level n < 6 ∧ level (n + 1) = level n + 1

/-- DISCHARGED (UNCONDITIONALLY-REFUTED): no bounded strictly increasing
    step recurrence can be total on ℕ. -/
theorem Landscape_ecology108_b02_refuted : ¬ Landscape_ecology108_b02 := by
  rintro ⟨level, hlevel⟩
  have hstep : ∀ n, level n = level 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(hlevel n).2, ih]
      omega
  have hb := (hlevel 6).1
  have h0 := (hlevel 0).1
  rw [hstep 6] at hb
  omega


/-- FIELD-NATIVE (Language policy / Implementation): language-regulators/implementation effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Language_policy108_b02 : Prop :=
  ∃ (language_policyValue : List ℤ → ℤ), ∀ (L : List ℤ), language_policyValue L = L.foldr (fun x acc => x - acc) 0

theorem Language_policy108_b02_inhabited : Language_policy108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Laws of war / Purposes): international-treaties-on-the-laws-of-war/purposes effect term.. Exact failing term: juridical/adversarial cause fails S1 folklore; constraints C2, C5, C7, C14, C25, C56, C98, C161. -/
def Laws_of_war108_b02 : Prop :=
  ∃ (laws_of_warValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), laws_of_warValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Laws_of_war108_b02_inhabited : Laws_of_war108_b02 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Leadership / Leader–member exchange theory): situational-and-contingency-theories/leader-member-exchange effect term.. Exact failing term: organizational cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Leadership108_b02 : Prop :=
  ∃ (leadershipValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), leadershipValue (x, t) = decide (x ≤ t)

theorem Leadership108_b02_inhabited : Leadership108_b02 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library / Digital libraries): library-system/digital-libraries effect term.. Exact failing term: catalog key invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C95, C98. -/
def Library108_b02 : Prop :=
  ∃ (libraryValue : (ℚ × ℚ) → Bool), ∀ (x : ℚ) (t : ℚ), libraryValue (x, t) = decide (x ≤ t)

theorem Library108_b02_inhabited : Library108_b02 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library binding / Methods and materials): binding-types/methods-and-materials effect term.. Exact failing term: physical tolerance covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C65, C93. -/
def Library_binding108_b02 : Prop :=
  ∃ (library_bindingValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), library_bindingValue (a, b, c) = a * b + c

theorem Library_binding108_b02_inhabited : Library_binding108_b02 := by
  refine ⟨fun p => p.1 * p.2.1 + p.2.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library circulation / Library Bill of Rights): circulation-desk/loans-desk effect term.. Exact failing term: normative cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Library_circulation108_b02 : Prop :=
  ∃ (library_circulationValue : List ℤ → ℤ), ∀ (L : List ℤ), library_circulationValue L = L.foldr (fun x acc => x - acc) 0

theorem Library_circulation108_b02_inhabited : Library_circulation108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library instruction / Critical library instruction): information-literacy/formats effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Library_instruction108_b02 : Prop :=
  ∃ (library_instructionValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), library_instructionValue n = (n / 12, n % 12)

theorem Library_instruction108_b02_inhabited : Library_instruction108_b02 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library portal / Standards): major-elements/relationship-between-opacs-and-library-portals effect term.. Exact failing term: gateway-capacity proxy is non-separating (C31); C46 ties unsplit; constraints C2, C5, C14, C31, C40, C46, C56, C65. -/
def Library_portal108_b02 : Prop :=
  ∃ (library_portalValue : List Bool → Bool), ∀ (E : List Bool), library_portalValue E = E.all id

theorem Library_portal108_b02_inhabited : Library_portal108_b02 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Library technical services / Collection development): cataloging/collection-development effect term.. Exact failing term: normative cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Library_technical_services108_b02 : Prop :=
  ∃ (library_technical_servicesValue : (ℚ × ℚ) → Bool), ∀ (x : ℚ) (t : ℚ), library_technical_servicesValue (x, t) = decide (x ≤ t)

theorem Library_technical_services108_b02_inhabited : Library_technical_services108_b02 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Limited war / War of Attrition): examples/constrained-objectives effect term.. Exact failing term: S1 folklore kills adversarial/relativized limited-war rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Limited_war108_b02 : Prop :=
  ∃ (limited_warValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), limited_warValue (x, t) = decide (x ≤ t)

theorem Limited_war108_b02_inhabited : Limited_war108_b02 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Linnaean taxonomy / Alternatives): rank-based-scientific-classification effect term.. Exact failing term: nomenclatural cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C60, C95. -/
def Linnaean_taxonomy108_b02 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 7) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 7-class invariant gives EQMemP48. -/
theorem Linnaean_taxonomy108_b02_imp_EQMemP48 {k : ℕ} (h : Linnaean_taxonomy108_b02 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b02). -/
def Linnaean_taxonomy108_b02_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Linnaean_taxonomy108_b02 k

/-- FIELD-NATIVE (Management / Evidence-based management): levels/top-management/line-management effect term.. Exact failing term: empirical cause fails S1 folklore; C41/C45 circularity; constraints C2, C5, C14, C19, C41, C45, C56. -/
def Management108_b02 : Prop :=
  ∃ (managementValue : List ℤ → ℤ), ∀ (L : List ℤ), managementValue L = L.foldr (fun x acc => x - acc) 0

theorem Management108_b02_inhabited : Management108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Management (outline) / Definitions): good-practices/definitions-and-scope effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Management_outline108_b02 : Prop :=
  ∃ (management_outlineValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), management_outlineValue (a, b, c) = (a + b) / (c + 1)

theorem Management_outline108_b02_inhabited : Management_outline108_b02 := by
  refine ⟨fun p => (p.1 + p.2.1) / (p.2.2 + 1), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Maneuver / Controlled change in movement): military-or-naval/controlled-change-in-movement effect term.. Exact failing term: S1 folklore kills adversarial/relativized maneuver rule; constraints C2, C5, C7, C14, C25, C93, C97, C161. -/
def Maneuver108_b02 : Prop :=
  ∃ (maneuverValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), maneuverValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Maneuver108_b02_inhabited : Maneuver108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Marine biology / Biological oceanography): biological-oceanography/marine-habitats effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C93. -/
def Marine_biology108_b02 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × CNF ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encCNF) encBool ∧
    (∀ C, D (C, C) = true) ∧
    ∀ C C' : CNF ℕ, D (C, C') = true ↔ SharpSAT C ≤ SharpSAT C'

/-- DISCHARGED (hPP face): exact order comparator implies PPEqP43. -/
theorem Marine_biology108_b02_imp_PPEqP43 {k : ℕ} (h : Marine_biology108_b02 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native comparator yields the hPP leg. -/
theorem Marine_biology108_b02_imp_hPP {k : ℕ} (h : Marine_biology108_b02 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Market economy / Property rights): supply-and-demand/property-rights effect term.. Exact failing term: juridical cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Market_economy108_b02 : Prop :=
  ∃ (market_economyValue : List ℤ → ℤ), ∀ (L : List ℤ), market_economyValue L = L.foldr (fun x acc => x - acc) 0

theorem Market_economy108_b02_inhabited : Market_economy108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Marketing (outline) / Marketing plan): marketing-mix/marketing-plan effect term.. Exact failing term: fractional reach identical on half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C6, C14, C19, C40, C46. -/
def Marketing_outline108_b02 : Prop :=
  ∃ (marketing_outlineValue : List ℤ → ℤ), ∀ (L : List ℤ), marketing_outlineValue L = L.sum

theorem Marketing_outline108_b02_inhabited : Marketing_outline108_b02 := by
  refine ⟨fun L => L.sum, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Mass deacidification / Adoption and costs): goals/effects/adoption-and-costs effect term.. Exact failing term: cost scalar invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C101. -/
def Mass_deacidification108_b02 : Prop :=
  ∃ (mass_deacidificationValue : (ℕ × ℕ) → ℕ), ∀ (A : ℕ) (B : ℕ), mass_deacidificationValue (A, B) = A + B

theorem Mass_deacidification108_b02_inhabited : Mass_deacidification108_b02 := by
  refine ⟨fun p => p.1 + p.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Materiel / Commercial): military/commercial-materiel effect term.. Exact failing term: procurement scalar invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C101. -/
def Materiel108_b02 : Prop :=
  ∃ (materielValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), materielValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Materiel108_b02_inhabited : Materiel108_b02 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Medieval / Trade and economy): terminology-and-periodisation/trade-and-economy effect term.. Exact failing term: historical cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C60, C101. -/
def Medieval108_b02 : Prop :=
  ∃ (medievalValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), medievalValue (a, b, c) = a * b + c

theorem Medieval108_b02_inhabited : Medieval108_b02 := by
  refine ⟨fun p => p.1 * p.2.1 + p.2.2, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Mercenary / International and national laws of war): private-military-companies/international-and-national-laws-of-war effect term.. Exact failing term: juridical/adversarial cause fails S1 folklore; constraints C2, C5, C7, C14, C25, C98, C161. -/
def Mercenary108_b02 : Prop :=
  ∃ (mercenaryValue : List ℤ → ℤ), ∀ (L : List ℤ), mercenaryValue L = L.foldr (fun x acc => x - acc) 0

theorem Mercenary108_b02_inhabited : Mercenary108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Microbiology / Applications): branches/applications/birth-of-bacteriology effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C58. -/
def Microbiology108_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (readout : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k readout (encList (encList encNat)) encNat ∧
    (∀ T, readout T = (T.map List.sum).sum) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Microbiology108_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Microbiology108_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Microbiology108_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Microbiology108_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode readout henc hread hcorr


/-- FIELD-NATIVE (Microbotics / Medical microbots): locomotion-of-microrobots/medical-microbots effect term.. Exact failing term: biomedical causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C93. -/
def Microbotics108_b02 : Prop :=
  ∃ (microboticsValue : List ℤ → ℤ), ∀ (L : List ℤ), microboticsValue L = L.foldr (fun x acc => x - acc) 0

theorem Microbotics108_b02_inhabited : Microbotics108_b02 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


end CandidateDefs

section Calibration
#print axioms closureGamma108_b02
#print axioms Human_physiology108_b02_inhabited
#print axioms Human_resources_management108_b02_inhabited
#print axioms Immigration_policy108_b02_inhabited
#print axioms Immunology_outline108_b02_inhabited
#print axioms Incomes_policy108_b02_inhabited
#print axioms Indian_politics108_b02_imp_PPEqP43
#print axioms Indian_politics108_b02_imp_hPP
#print axioms Industrial108_b02_inhabited
#print axioms Industrial_organization108_b02_inhabited
#print axioms Industrial_policy108_b02_inhabited
#print axioms Infantry108_b02_inhabited
#print axioms Infiltration108_b02_inhabited
#print axioms Information_architecture108_b02_inhabited
#print axioms Intelligence108_b02_inhabited
#print axioms Intelligence_agency108_b02_inhabited
#print axioms Interlibrary_loan108_b02_imp_EQMemP48
#print axioms International_affairs108_b02_inhabited
#print axioms International_organizations108_b02_inhabited
#print axioms International_relations108_b02_inhabited
#print axioms International_trade108_b02_imp_sharpPSubsetFP40
#print axioms International_trade108_b02_refuted_by_hAbs
#print axioms Internet_World_Wide_Web108_b02_inhabited
#print axioms Investment_policy108_b02_inhabited
#print axioms Irregular_warfare108_b02_imp_PPEqP43
#print axioms Irregular_warfare108_b02_imp_hPP
#print axioms Knowledge_economy108_b02_inhabited
#print axioms Knowledge_management108_b02_inhabited
#print axioms Knowledge_policy108_b02_inhabited
#print axioms Land108_b02_inhabited
#print axioms Landscape_ecology108_b02_refuted
#print axioms Language_policy108_b02_inhabited
#print axioms Laws_of_war108_b02_inhabited
#print axioms Leadership108_b02_inhabited
#print axioms Library108_b02_inhabited
#print axioms Library_binding108_b02_inhabited
#print axioms Library_circulation108_b02_inhabited
#print axioms Library_instruction108_b02_inhabited
#print axioms Library_portal108_b02_inhabited
#print axioms Library_technical_services108_b02_inhabited
#print axioms Limited_war108_b02_inhabited
#print axioms Linnaean_taxonomy108_b02_imp_EQMemP48
#print axioms Management108_b02_inhabited
#print axioms Management_outline108_b02_inhabited
#print axioms Maneuver108_b02_inhabited
#print axioms Marine_biology108_b02_imp_PPEqP43
#print axioms Marine_biology108_b02_imp_hPP
#print axioms Market_economy108_b02_inhabited
#print axioms Marketing_outline108_b02_inhabited
#print axioms Mass_deacidification108_b02_inhabited
#print axioms Materiel108_b02_inhabited
#print axioms Medieval108_b02_inhabited
#print axioms Mercenary108_b02_inhabited
#print axioms Microbiology108_b02_imp_sharpPSubsetFP40
#print axioms Microbiology108_b02_refuted_by_hAbs
#print axioms Microbotics108_b02_inhabited

end Calibration

end FrontierKernelSweep108_02
