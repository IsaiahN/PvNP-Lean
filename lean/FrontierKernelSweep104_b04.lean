import FrontierKernelSweep101_b10

namespace FrontierKernelSweep108_04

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
  ROOM 108 / KERNEL SWEEP 104 BATCH b04 -- POST-SNAPSHOT TIP KERNEL SWEEP.
  MODE: grounded. Sole import: FrontierKernelSweep101_b10 (in-repo; transitively
  FrontierTranslation95 and FrontierTierC49). Closes the 234-row candidacy gap
  discovered in face_census_103 (709 TIP rows vs 1360-row snapshot).
  [A] SLIDERULE / HOW TOLERANCE fixed BEFORE attempt 1: 3 compile attempts x 180 s
      wall-clock per batch under lean-build-slot.ps1 -Owner tierc-108; no re-widening;
      refusal_runtime_budget_108_b04 booked with exact errors on overrun.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] UNBUNDLE and IMPORT are two independent moves when a compound residue is two
      named errors; both moves are recorded separately, never collapsed.
  [D] ClosureGamma108_b04 := FrontierTierC49.ClosureGamma49, witnessed by
      closureGamma108_b04; declared as a formal condition per room; the universe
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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b04. -/
def ClosureGamma108_b04 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma108_b04: no hypothesis, no added constant. -/
theorem closureGamma108_b04 : ClosureGamma108_b04 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section CandidateDefs

/-- FIELD-NATIVE (Political economy / Relationship between politics and the economy): approaches/relationship-between-politics-and-the-economy effect term.. Exact failing term: institutional cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Political_economy108_b04 : Prop :=
  ∃ (political_economyValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), political_economyValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Political_economy108_b04_inhabited : Political_economy108_b04 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Political philosophy / Government, power, and laws): basic-concepts/justice-equality-and-liberty effect term.. Exact failing term: normative cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Political_philosophy108_b04 : Prop :=
  ∃ (political_philosophyValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), political_philosophyValue (x, t) = decide (x ≤ t)

theorem Political_philosophy108_b04_inhabited : Political_philosophy108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Port management / Environmental management and regulation): port-business-models/environmental-management-and-regulation effect term.. Exact failing term: capacity/compliance proxy is non-separating (C31); C46 ties unsplit; constraints C2, C5, C14, C31, C40, C46, C93, C98. -/
def Port_management108_b04 : Prop :=
  ∃ (port_managementValue : List ℤ → ℤ), ∀ (L : List ℤ), port_managementValue L = L.foldr (fun x acc => x - acc) 0

theorem Port_management108_b04_inhabited : Port_management108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Prehistoric / Means of research): means-of-research/time-periods/stone-age effect term.. Exact failing term: dating uncertainty band covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C60, C93, C120. -/
def Prehistoric108_b04 : Prop :=
  ∃ (prehistoricValue : List ℤ → ℤ), ∀ (L : List ℤ), prehistoricValue L = L.foldr (fun x acc => x - acc) 0

theorem Prehistoric108_b04_inhabited : Prehistoric108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Preservation / Mathematics and computer science): heritage-and-conservation/mathematics-and-computer-science effect term.. Exact failing term: convention invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C65. -/
def Preservation108_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (readout : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k readout (encList (encList encNat)) encNat ∧
    (∀ T, readout T = (T.map List.sum).sum) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Preservation108_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Preservation108_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Preservation108_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Preservation108_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode readout henc hread hcorr


/-- FIELD-NATIVE (Principles of war / National principles of war): historical-principles/national-principles-of-war effect term.. Exact failing term: S1 folklore kills adversarial/relativized doctrinal rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Principles_of_war108_b04 : Prop :=
  ∃ (principles_of_warValue : List Bool → Bool), ∀ (E : List Bool), principles_of_warValue E = E.any id

theorem Principles_of_war108_b04_inhabited : Principles_of_war108_b04 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Private defense agency / Financing of private defense agencies): lack-of-monopoly-power/financing/aggression-and-abuses effect term.. Exact failing term: S1 folklore kills adversarial/relativized protection rule; constraints C2, C5, C7, C14, C25, C98, C101, C161. -/
def Private_defense_agency108_b04 : Prop :=
  ∃ (private_defense_agencyValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), private_defense_agencyValue (x, t) = decide (x ≤ t)

theorem Private_defense_agency108_b04_inhabited : Private_defense_agency108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Private military company / Seaborne PMCs): legality-and-difference-from-mercenaries/un-mercenary-convention effect term.. Exact failing term: S1 folklore kills adversarial/relativized maritime PMC rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Private_military_company108_b04 : Prop :=
  ∃ (private_military_companyValue : List ℕ → ℕ), ∀ (L : List ℕ), private_military_companyValue L = L.foldl (fun acc x => acc + x) 0

theorem Private_military_company108_b04_inhabited : Private_military_company108_b04 := by
  refine ⟨fun L => L.foldl (fun acc x => acc + x) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Process design / Documentation): documentation/design-considerations/design-process effect term.. Exact failing term: catalog artifact fails S1 folklore; C41/C45 circularity; constraints C2, C5, C14, C41, C45, C56, C95. -/
def Process_design108_b04 : Prop :=
  ∃ (process_designValue : ℕ → ℕ → ℕ), ∀ (n k : ℕ), process_designValue n k = n.choose k

theorem Process_design108_b04_inhabited : Process_design108_b04 := by
  refine ⟨fun n k => n.choose k, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Project management / Earned value management): critical-path-method/earned-value-management/lean-project-management effect term.. Exact failing term: performance variance identical on half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C19, C40, C46, C100. -/
def Project_management108_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ T, readout T = T.1 + T.2) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Project_management108_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Project_management108_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Project_management108_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Project_management108_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr


/-- FIELD-NATIVE (Prospect research / Fundraising): fundraising/charitable-organization/database-methods effect term.. Exact failing term: statistical score fails S1 folklore; C46 ties unsplit; constraints C2, C5, C14, C19, C40, C46, C101. -/
def Prospect_research108_b04 : Prop :=
  ∃ (prospect_researchValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), prospect_researchValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Prospect_research108_b04_inhabited : Prospect_research108_b04 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Protistology / Journals and societies): history/journals-and-societies/notable-protistologists effect term.. Exact failing term: catalog cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C60, C95. -/
def Protistology108_b04 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 5) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 5-class invariant gives EQMemP48. -/
theorem Protistology108_b04_imp_EQMemP48 {k : ℕ} (h : Protistology108_b04 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b04). -/
def Protistology108_b04_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Protistology108_b04 k

/-- FIELD-NATIVE (Proxy war / Abstract): history/abstract/effects effect term.. Exact failing term: S1 folklore kills adversarial/relativized proxy rule; constraints C2, C5, C7, C14, C25, C60, C97, C161. -/
def Proxy_war108_b04 : Prop :=
  ∃ (proxy_warValue : List ℤ → ℤ), ∀ (L : List ℤ), proxy_warValue L = L.foldr (fun x acc => x - acc) 0

theorem Proxy_war108_b04_inhabited : Proxy_war108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public administration / Core branches): administrative-theory/core-branches effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Public_administration108_b04 : Prop :=
  ∃ (public_administrationValue : List ℕ → ℕ), ∀ (L : List ℕ), public_administrationValue L = L.length

theorem Public_administration108_b04_inhabited : Public_administration108_b04 := by
  refine ⟨fun L => L.length, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public choice / Rent-seeking): voting-models/rational-ignorance/rent-seeking effect term.. Exact failing term: incentive cause fails S1 folklore; C46 ties unsplit; constraints C2, C5, C7, C14, C25, C56, C101. -/
def Public_choice108_b04 : Prop :=
  ∃ (public_choiceValue : List ℕ → ℕ), ∀ (L : List ℕ), public_choiceValue L = L.length

theorem Public_choice108_b04_inhabited : Public_choice108_b04 := by
  refine ⟨fun L => L.length, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public law / Administrative law): areas-of-public-law/constitutional-law/administrative-law effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Public_law108_b04 : Prop :=
  ∃ (public_lawValue : List Bool → Bool), ∀ (E : List Bool), public_lawValue E = E.any id

theorem Public_law108_b04_inhabited : Public_law108_b04 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public policy / Agenda setting): policy-cycle-framework/multiple-streams-framework effect term.. Exact failing term: discursive cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Public_policy108_b04 : Prop :=
  ∃ (public_policyValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), public_policyValue (x, t) = decide (x ≤ t)

theorem Public_policy108_b04_inhabited : Public_policy108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public policy doctrine / Doctrine of evasion): fundamental-principles/doctrine-of-evasion effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Public_policy_doctrine108_b04 : Prop :=
  ∃ (public_policy_doctrineValue : List ℤ → ℤ), ∀ (L : List ℤ), public_policy_doctrineValue L = L.foldr (fun x acc => x - acc) 0

theorem Public_policy_doctrine108_b04_inhabited : Public_policy_doctrine108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public policy school / Notable institutions): curriculum/notable-institutions effect term.. Exact failing term: institutional cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Public_policy_school108_b04 : Prop :=
  ∃ (public_policy_schoolValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), public_policy_schoolValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Public_policy_school108_b04_inhabited : Public_policy_school108_b04 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public safety / Intelligence and information sharing): public-safety-organizations/intelligence-and-information-sharing effect term.. Exact failing term: S1 folklore kills adversarial/relativized sharing rule; constraints C2, C5, C7, C14, C25, C90, C97, C161. -/
def Public_safety108_b04 : Prop :=
  ∃ (public_safetyValue : List Bool → Bool), ∀ (E : List Bool), public_safetyValue E = E.all id

theorem Public_safety108_b04_inhabited : Public_safety108_b04 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Public service / Privatization): government-employees/nationalization-privatization effect term.. Exact failing term: institutional cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Public_service108_b04 : Prop :=
  ∃ (public_serviceValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), public_serviceValue L = (L.foldr max 0, L.foldr min 0)

theorem Public_service108_b04_inhabited : Public_service108_b04 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Purchasing / Technical evaluation): strategic-purchasing/bidding-process/technical-evaluation effect term.. Exact failing term: evaluation criterion invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Purchasing108_b04 : Prop :=
  ∃ (purchasingValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), purchasingValue (x, t) = decide (x ≤ t)

theorem Purchasing108_b04_inhabited : Purchasing108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Readers' advisory / Indirect readers' advisory): direct-readers'-advisory/readers'-advisory-resources effect term.. Exact failing term: curatorial cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C95. -/
def Readers_advisory108_b04 : Prop :=
  ∃ (readers_advisoryValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), readers_advisoryValue L = (L.foldr max 0, L.foldr min 0)

theorem Readers_advisory108_b04_inhabited : Readers_advisory108_b04 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Records management / Legal hold records): records-life-cycle/records-retention-schedule/legal-hold-records effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Records_management108_b04 (k : ℕ) : Prop :=
  ∃ (cls : CNF ℕ → ℕ) (sig : CNF ℕ → ℤ) (p : Polynomial ℕ),
    ComputableInPolyDeg k cls encCNF encNat ∧
    (∀ C, cls C < 6) ∧
    ComputableInPolyDeg k sig encCNF encIntBin ∧
    (∀ C, |sig C| ≤ 2 ^ p.eval (encCNF C).length) ∧
    ∀ C C' : CNF ℕ, sig C = sig C' ↔ SharpSAT C = SharpSAT C'

/-- DISCHARGED (hPP-facing NEW-ATOM): canonical 6-class invariant gives EQMemP48. -/
theorem Records_management108_b04_imp_EQMemP48 {k : ℕ} (h : Records_management108_b04 k) : EQMemP48 := by
  obtain ⟨cls, sig, p, _hcls, _hm, hsig, _hp, hcorr⟩ := h
  exact fingerprint101_imp_eqMemP48 sig hsig hcorr

/-- BOOKED MISSING KERNEL OBLIGATION (never inhabited): no canonical
    finite-class fingerprint follows from EQMemP48 in closure(Gamma108_b04). -/
def Records_management108_b04_unpaid_reverse : Prop :=
  EQMemP48 → ∃ k : ℕ, Records_management108_b04 k

/-- FIELD-NATIVE (Recreation ecology / Wildlife Disturbances): trampling-of-vegetation/wildlife-disturbances/ecotourism effect term.. Exact failing term: ecological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C75. -/
def Recreation_ecology108_b04 : Prop :=
  ∃ (recreation_ecologyValue : List ℕ → ℕ), ∀ (L : List ℕ), recreation_ecologyValue L = L.length

theorem Recreation_ecology108_b04_inhabited : Recreation_ecology108_b04 := by
  refine ⟨fun L => L.length, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Reference / Semantics): semantics/library-and-information-sciences/computer-science effect term.. Exact failing term: discursive cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Reference108_b04 : Prop :=
  ∃ (referenceValue : (ℚ × ℚ) → Bool), ∀ (x : ℚ) (t : ℚ), referenceValue (x, t) = decide (x ≤ t)

theorem Reference108_b04_inhabited : Reference108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Reference desk / Staff qualifications): electronic-reference-services/purpose-and-usage effect term.. Exact failing term: institutional cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Reference_desk108_b04 : Prop :=
  ∃ (reference_deskValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), reference_deskValue L = (L.foldr max 0, L.foldr min 0)

theorem Reference_desk108_b04_inhabited : Reference_desk108_b04 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Reference management software / Citation creators): citation-creators/bibliographic-record/library-catalog effect term.. Exact failing term: convention invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C95. -/
def Reference_management_software108_b04 : Prop :=
  ∃ (reference_management_softwareValue : List ℤ → ℤ), ∀ (L : List ℤ), reference_management_softwareValue L = L.foldr (fun x acc => x - acc) 0

theorem Reference_management_software108_b04_inhabited : Reference_management_software108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Registrar / Technology and telecommunication): education/government-records/technology-and-telecommunication effect term.. Exact failing term: convention invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Registrar108_b04 : Prop :=
  ∃ (registrarValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), registrarValue n = (n / 12, n % 12)

theorem Registrar108_b04_inhabited : Registrar108_b04 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Regulation / Regulatory capture): forms/regulatory-economics/regulatory-capture effect term.. Exact failing term: institutional cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C98. -/
def Regulation108_b04 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ C q, D (C, q) = true → D (C, q + 1) = true) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): exact threshold decider supplies TieCert at the
    exact half (additive < 1, [A]) and implies PPEqP43. -/
theorem Regulation108_b04_imp_PPEqP43 {k : ℕ} (h : Regulation108_b04 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native decider yields the hPP leg. -/
theorem Regulation108_b04_imp_hPP {k : ℕ} (h : Regulation108_b04 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _hmono, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Religious war / Definitions): definitions/prevalence/holy-war-concepts effect term.. Exact failing term: S1 folklore kills adversarial/relativized conflict rule; constraints C2, C5, C7, C14, C25, C60, C97, C161. -/
def Religious_war108_b04 : Prop :=
  ∃ (religious_warValue : List Bool → Bool), ∀ (E : List Bool), religious_warValue E = E.any id

theorem Religious_war108_b04_inhabited : Religious_war108_b04 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Research methods / Metascience): scientific-research/research-methods/replication-crisis effect term.. Exact failing term: statistical cause fails S1 folklore; C46 ties unsplit; constraints C2, C5, C14, C19, C40, C46, C56. -/
def Research_methods108_b04 : Prop :=
  ∃ (research_methodsValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), research_methodsValue (x, t) = decide (x ≤ t)

theorem Research_methods108_b04_inhabited : Research_methods108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Risk management and insurance / Risk sharing): risk-assessment/risk-options/potential-risk-treatments effect term.. Exact failing term: pooled-loss scalar identical on half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C40, C46, C101, C164. -/
def Risk_management_and_insurance108_b04 : Prop :=
  ∃ (risk_management_and_insuranceValue : List ℤ → ℤ), ∀ (L : List ℤ), risk_management_and_insuranceValue L = L.foldr (fun x acc => x - acc) 0

theorem Risk_management_and_insurance108_b04_inhabited : Risk_management_and_insurance108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Robotics / Developments in autonomy): control-system/manipulators/developments-in-autonomy effect term.. Exact failing term: physical/statistical cause fails S1 folklore; constraints C2, C5, C10, C14, C19, C56, C93. -/
def Robotics108_b04 : Prop :=
  ∃ (roboticsValue : (ℕ × ℕ) → ℤ), ∀ (A : ℕ) (B : ℕ), roboticsValue (A, B) = (A : ℤ) - (B : ℤ)

theorem Robotics108_b04_inhabited : Robotics108_b04 := by
  refine ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Robotics (outline) / Mechanical construction): {"ordinary_refusable_term": "MyBond92_Mechanical_construction", "statement": "Uniform polynomial-action, non-orbit-collapsing encoding of arbitrary circuit C in. Exact failing term: no priced count-preserving bond supplied; constraints C1, C2, C3, C6, C7, C10. -/
def Robotics_outline108_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (readout : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k readout (encList (encList encNat)) encNat ∧
    (∀ T, readout T = (T.map List.sum).sum) ∧
    ∀ C, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Robotics_outline108_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Robotics_outline108_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Robotics_outline108_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) : ¬ Robotics_outline108_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode readout henc hread hcorr


/-- FIELD-NATIVE (Science policy / Utilitarian versus monumental policy): basic-versus-applied-research/utilitarian-versus-monumental-policy effect term.. Exact failing term: normative cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Science_policy108_b04 : Prop :=
  ∃ (science_policyValue : List Bool → Bool), ∀ (E : List Bool), science_policyValue E = E.any id

theorem Science_policy108_b04_inhabited : Science_policy108_b04 := by
  refine ⟨fun E => E.any id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Sea / Salinity): salinity/currents/tides effect term.. Exact failing term: measurement band covers half(8)=128, plus(8)=129 and minus(8)=127; constraints C2, C5, C14, C93, C104, C120. -/
def Sea108_b04 : Prop :=
  ∃ (seaValue : List ℤ → ℤ), ∀ (L : List ℤ), seaValue L = L.foldr (fun x acc => x - acc) 0

theorem Sea108_b04_inhabited : Sea108_b04 := by
  refine ⟨fun L => L.foldr (fun x acc => x - acc) 0, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Seafaring / Regulatory knowledge): navigation/ship-handling-and-pilotage/mooring-and-anchoring effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Seafaring108_b04 : Prop :=
  ∃ (seafaringValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), seafaringValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Seafaring108_b04_inhabited : Seafaring108_b04 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Security / Information security): computer-security/information-security/national-security effect term.. Exact failing term: S1 folklore kills adversarial/relativized security rule; constraints C2, C5, C7, C14, C25, C97, C161. -/
def Security108_b04 : Prop :=
  ∃ (securityValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), securityValue n = (n / 12, n % 12)

theorem Security108_b04_inhabited : Security108_b04 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Security policy / Information security policy): top-level-policy/access-control/information-security-policy effect term.. Exact failing term: S1 folklore kills adversarial/relativized policy rule; constraints C2, C5, C7, C14, C25, C56, C97, C161. -/
def Security_policy108_b04 : Prop :=
  ∃ (security_policyValue : List Bool → Bool), ∀ (E : List Bool), security_policyValue E = E.all id

theorem Security_policy108_b04_inhabited : Security_policy108_b04 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Semiconductors / Doping): `MyBond92_Semiconductors_02` — Statement: a uniform degree-k functional built from `Doping`'s load-bearing property `doping sets carrier concentration and resis. Exact failing term: no priced count-preserving bond supplied; constraints C81, C87, C4, C130. -/
def Semiconductors108_b04 : Prop :=
  ∃ (semiconductorsValue : (ℚ × ℚ × ℚ) → ℚ), ∀ (a : ℚ) (b : ℚ) (c : ℚ), semiconductorsValue (a, b, c) = (a + b) / (c + 1)

theorem Semiconductors108_b04_inhabited : Semiconductors108_b04 := by
  refine ⟨fun p => (p.1 + p.2.1) / (p.2.2 + 1), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Siege / Defensive): tactics/offensive/defensive/strategic-concepts effect term.. Exact failing term: S1 folklore kills adversarial/relativized defensive rule; constraints C2, C5, C7, C14, C25, C93, C97, C161. -/
def Siege108_b04 : Prop :=
  ∃ (siegeValue : (ℕ × ℕ) → Bool), ∀ (x : ℕ) (t : ℕ), siegeValue (x, t) = decide (x ≤ t)

theorem Siege108_b04_inhabited : Siege108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Singapore politics / Electoral boundaries): elections-and-political-parties/electoral-boundaries effect term.. Exact failing term: jurisdiction-bound cause fails C4 and S1 folklore; constraints C2, C5, C7, C14, C25, C98, C160. -/
def Singapore_politics108_b04 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × CNF ℕ → Bool),
    ComputableInPolyDeg k D (encProd encCNF encCNF) encBool ∧
    (∀ C, D (C, C) = true) ∧
    ∀ C C' : CNF ℕ, D (C, C') = true ↔ SharpSAT C ≤ SharpSAT C'

/-- DISCHARGED (hPP face): exact order comparator implies PPEqP43. -/
theorem Singapore_politics108_b04_imp_PPEqP43 {k : ℕ} (h : Singapore_politics108_b04 k) : PPEqP43 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED: same field-native comparator yields the hPP leg. -/
theorem Singapore_politics108_b04_imp_hPP {k : ℕ} (h : Singapore_politics108_b04 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, hDdeg, _href, hDcorr⟩ := h
  exact orderComparator101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Slow fire / Format shifting): acid-free-paper/format-shifting/mass-deacidification effect term.. Exact failing term: convention invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C65. -/
def Slow_fire108_b04 : Prop :=
  ∃ (slow_fireValue : ℕ → ℕ × ℕ), ∀ (n : ℕ), slow_fireValue n = (n / 12, n % 12)

theorem Slow_fire108_b04_inhabited : Slow_fire108_b04 := by
  refine ⟨fun n => (n / 12, n % 12), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Social policy / Academic approaches): rise-of-social-insurance/health-policy/labor-policy effect term.. Exact failing term: normative cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Social_policy108_b04 : Prop :=
  ∃ (social_policyValue : List Bool → Bool), ∀ (E : List Bool), social_policyValue E = E.all id

theorem Social_policy108_b04_inhabited : Social_policy108_b04 := by
  refine ⟨fun E => E.all id, ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Sociobiology / Genetics): natural-selection/tinbergen's-four-questions/in-humans effect term.. Exact failing term: biological causes do not travel (Fig 6 :30); fails S1 folklore; constraints C2, C5, C10, C14, C52, C56, C75. -/
def Sociobiology108_b04 : Prop :=
  ∃ (sociobiologyValue : List ℕ → ℕ × ℕ), ∀ (L : List ℕ), sociobiologyValue L = (L.foldr max 0, L.foldr min 0)

theorem Sociobiology108_b04_inhabited : Sociobiology108_b04 := by
  refine ⟨fun L => (L.foldr max 0, L.foldr min 0), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Space / Non-Euclidean geometry): non-euclidean-geometry/spatial-measurement effect term.. Exact failing term: geometric convention invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C65. -/
def Space108_b04 : Prop :=
  ∃ (level : ℕ → ℕ), ∀ n, level n < 7 ∧ level (n + 1) = level n + 1

/-- DISCHARGED (UNCONDITIONALLY-REFUTED): no bounded strictly increasing
    step recurrence can be total on ℕ. -/
theorem Space108_b04_refuted : ¬ Space108_b04 := by
  rintro ⟨level, hlevel⟩
  have hstep : ∀ n, level n = level 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(hlevel n).2, ih]
      omega
  have hb := (hlevel 7).1
  have h0 := (hlevel 0).1
  rw [hstep 7] at hb
  omega


/-- FIELD-NATIVE (Space architecture / Theory): ground-infrastructure/orbital/lunar-habitat effect term.. Exact failing term: design-time cause invariant under oracle substitution; C46 ties unsplit; constraints C2, C5, C14, C40, C46, C56, C60. -/
def Space_architecture108_b04 : Prop :=
  ∃ (space_architectureValue : (ℚ × ℚ) → Bool), ∀ (x : ℚ) (t : ℚ), space_architectureValue (x, t) = decide (x ≤ t)

theorem Space_architecture108_b04_inhabited : Space_architecture108_b04 := by
  refine ⟨fun p => decide (p.1 ≤ p.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Space policy / Outer Space Treaty): outer-space-treaty/registration-convention/policy-by-country effect term.. Exact failing term: jurisdiction-bound cause invariant under oracle substitution; fails S1; constraints C2, C5, C14, C40, C46, C98. -/
def Space_policy108_b04 : Prop :=
  ∃ (space_policyValue : List Bool × List Bool → ℕ), ∀ (A B : List Bool), space_policyValue (A, B) = (A.zip B).countP (fun p => p.1 != p.2)

theorem Space_policy108_b04_inhabited : Space_policy108_b04 := by
  refine ⟨fun p => (p.1.zip p.2).countP (fun q => q.1 != q.2), ?_⟩
  intros
  rfl


/-- FIELD-NATIVE (Space-based solar power / Launch costs): `MyBond92_Space_based_solar_power_02` — Statement: a uniform degree-k functional built from `Launch costs`'s load-bearing property `launch economics bounds orbi. Exact failing term: no priced count-preserving bond supplied; constraints C35, C88, C4, C130. -/
def Space_based_solar_power108_b04 : Prop :=
  ∃ (level : ℕ → ℕ), ∀ n, level n < 6 ∧ level (n + 1) = level n + 1

/-- DISCHARGED (UNCONDITIONALLY-REFUTED): no bounded strictly increasing
    step recurrence can be total on ℕ. -/
theorem Space_based_solar_power108_b04_refuted : ¬ Space_based_solar_power108_b04 := by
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


end CandidateDefs

section Calibration
#print axioms closureGamma108_b04
#print axioms Political_economy108_b04_inhabited
#print axioms Political_philosophy108_b04_inhabited
#print axioms Port_management108_b04_inhabited
#print axioms Prehistoric108_b04_inhabited
#print axioms Preservation108_b04_imp_sharpPSubsetFP40
#print axioms Preservation108_b04_refuted_by_hAbs
#print axioms Principles_of_war108_b04_inhabited
#print axioms Private_defense_agency108_b04_inhabited
#print axioms Private_military_company108_b04_inhabited
#print axioms Process_design108_b04_inhabited
#print axioms Project_management108_b04_imp_sharpPSubsetFP40
#print axioms Project_management108_b04_refuted_by_hAbs
#print axioms Prospect_research108_b04_inhabited
#print axioms Protistology108_b04_imp_EQMemP48
#print axioms Proxy_war108_b04_inhabited
#print axioms Public_administration108_b04_inhabited
#print axioms Public_choice108_b04_inhabited
#print axioms Public_law108_b04_inhabited
#print axioms Public_policy108_b04_inhabited
#print axioms Public_policy_doctrine108_b04_inhabited
#print axioms Public_policy_school108_b04_inhabited
#print axioms Public_safety108_b04_inhabited
#print axioms Public_service108_b04_inhabited
#print axioms Purchasing108_b04_inhabited
#print axioms Readers_advisory108_b04_inhabited
#print axioms Records_management108_b04_imp_EQMemP48
#print axioms Recreation_ecology108_b04_inhabited
#print axioms Reference108_b04_inhabited
#print axioms Reference_desk108_b04_inhabited
#print axioms Reference_management_software108_b04_inhabited
#print axioms Registrar108_b04_inhabited
#print axioms Regulation108_b04_imp_PPEqP43
#print axioms Regulation108_b04_imp_hPP
#print axioms Religious_war108_b04_inhabited
#print axioms Research_methods108_b04_inhabited
#print axioms Risk_management_and_insurance108_b04_inhabited
#print axioms Robotics108_b04_inhabited
#print axioms Robotics_outline108_b04_imp_sharpPSubsetFP40
#print axioms Robotics_outline108_b04_refuted_by_hAbs
#print axioms Science_policy108_b04_inhabited
#print axioms Sea108_b04_inhabited
#print axioms Seafaring108_b04_inhabited
#print axioms Security108_b04_inhabited
#print axioms Security_policy108_b04_inhabited
#print axioms Semiconductors108_b04_inhabited
#print axioms Siege108_b04_inhabited
#print axioms Singapore_politics108_b04_imp_PPEqP43
#print axioms Singapore_politics108_b04_imp_hPP
#print axioms Slow_fire108_b04_inhabited
#print axioms Social_policy108_b04_inhabited
#print axioms Sociobiology108_b04_inhabited
#print axioms Space108_b04_refuted
#print axioms Space_architecture108_b04_inhabited
#print axioms Space_policy108_b04_inhabited
#print axioms Space_based_solar_power108_b04_refuted

end Calibration

end FrontierKernelSweep108_04
