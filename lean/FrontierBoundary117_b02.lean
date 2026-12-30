/-
  ROOM boundary_117 / BATCH 02 -- BARRIER TAXONOMY, FORMAL [D] CONDITION FOR
  `CROSSES = 0` OVER closure(Gamma117), AND THE EXACT CROSSING OBLIGATION.

  MODE: grounded. User direction (verbatim choice): "do the prove and the
  non relativizing construct in separate rooms" -- this room is THE PROVE.
  Sibling room: nonrel_118 (the non-relativizing construct).

  SOLE IN-REPO IMPORT: FrontierThreshold110 (EXIT=0 receipt `227e6531`).
  Fixed sliderule [A]: 3 x 180 s per batch, 2 batches declared before first
  compile, serialized slot -Owner boundary-117; on overrun book
  `refusal_runtime_budget_117_b02` with exact errors and NO 4th compile.
  Kernel grade EXIT=0, every `#print axioms` strictly within
  [propext, Classical.choice, Quot.sound], 0 sorryAx, 0 sorry/admit/axiom/
  native_decide constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma117b02 :=
  FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 :=
  FrontierTierC49.ClosureGamma49, witnessed by closureGamma117b02 with no added
  constant. The universe outside closure(Gamma117) is unclosed, a compound of ∞;
  no statement about it is asserted.

  ANTI-ALIAS: no smuggled hAbs / hPP / PPSubsetPCeqP48 / OrderPredicate110 as
  a hypothesis of a claimed unconditional bridge; no unconditional P = NP or
  P != NP claim. The formal condition `CrossesZeroCondition117b02` proved here
  is a statement about the TRANSLATION PROTOCOL, explicitly compatible with
  `OrderPredicate110` (theorem `crossesZeroCondition117b02_compatible_with_order`).
-/
import FrontierThreshold110

namespace FrontierBoundary117_b02

open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierNewAtom103
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for boundary_117 b02. -/
def ClosureGamma117b02 : Prop :=
  FrontierThreshold110.ClosureGamma110

/-- WITNESS OF `ClosureGamma117b02`: no hypothesis, no added constant. -/
theorem closureGamma117b02 : ClosureGamma117b02 :=
  FrontierThreshold110.closureGamma110

end ClosureDeclaration

section InterfaceRecap117b02

/-- Field-native exact predicate at fixed degree `k'` ([A], C14), recapitulated
    in this batch so that b02 is self-contained on `FrontierThreshold110`. -/
structure FieldPredicate117b02 (k' : ℕ) where
  α : Type
  encF : α ↪ List Bool
  F : α → Prop
  decF : α → Bool
  hdec : ComputableInPolyDeg k' decF encF encBool
  hcorr : ∀ x : α, decF x = true ↔ F x

/-- Code-level degree-`k` tie-mode translation into the field domain (C14). -/
structure TieTranslation117b02 (k k' : ℕ) (P : FieldPredicate117b02 k') where
  TT : CNF ℕ × CNF ℕ → P.α
  hTT : ComputableInPolyDeg k TT (encProd encCNF encCNF) P.encF

/-- Tie-only exactness bond: granularity 1, additive 0, `Set.univ`, [A]. -/
def TieBond117b02 {k k' : ℕ} (P : FieldPredicate117b02 k')
    (ttr : TieTranslation117b02 k k' P) : Prop :=
  ∀ C C' : CNF ℕ, P.F (ttr.TT (C, C')) ↔ SharpSAT C = SharpSAT C'

/-- Equality-only query profile on the scalar count range. -/
def EqualityOnlyProfile117b02 (Q : List ℕ) (D : ℕ → Bool) : Prop :=
  ∀ s t : ℕ, (∀ K ∈ Q, (s = K ↔ t = K)) → D s = D t

/-- The tie-query decider along the parsimonious constant-CNF ladder `r`. -/
def tieQueryDecider117b02 {k k' : ℕ} (P : FieldPredicate117b02 k')
    (ttr : TieTranslation117b02 k k' P) (r : ℕ → CNF ℕ) (Q : List ℕ) (s : ℕ) : Bool :=
  (Q.map (fun K => P.decF (ttr.TT (r s, r K)))).any id

/-- Separate `[bits]`/`[actions]` price (Fig 12 :125-126; never summed). -/
structure Price117b02 where
  bits : ℕ
  actions : ℕ

/-- Theorem 58.2 `N = 2^n` full-read floor as a formal pricing condition. -/
def FullReadFloor117b02 (n : ℕ) (pr : Price117b02) : Prop :=
  2 ^ n ≤ pr.actions ∧ 2 ^ n * (1 + n) ≤ pr.bits

/-- The guard product `SUPPORT × REACHABILITY × NOVELTY` (no crossing unless
    all three factors are nonzero). -/
structure Guard117b02 where
  support : ℕ
  reachability : ℕ
  novelty : ℕ

def guardProduct117b02 (g : Guard117b02) : ℕ :=
  g.support * g.reachability * g.novelty

end InterfaceRecap117b02

section BarrierTaxonomy

/-- THE FOUR FORBIDDEN CURRENCIES (verbatim class names from
    papers/anabelian_115.md:157, papers/bridge_import_111.md:50). -/
inductive ForbiddenCurrency117b02
  | richerOracleOrFreeCounts
  | superPolynomialSize
  | approximationOrRandomness
  | differentModel

/-- A TYPED BARRIER RECEIPT: currency class, violated constraints, exact
    failing term(s). Not an empirical field score. -/
structure BarrierReceipt117b02 where
  currency : ForbiddenCurrency117b02
  constraints : String
  failingTerm : String

/-- THE EXACT BARRIER TABLE for this protocol (4 classes, 4 distinct receipts). -/
def barrierTable117b02 : List BarrierReceipt117b02 :=
  [ { currency := ForbiddenCurrency117b02.richerOracleOrFreeCounts
      constraints := "C1 NonRelativizingLiftFalsified; C14 CodeLevelNonBlackBox; C40 EqualityToOrderRequiresExponentialAnchorCover; C46 AdaptiveRigidTieQueriesDoNotSplitTheCountRange"
      failingTerm := "eqOnly_adversary_no_halving (FrontierThreshold110.lean:486); eqOnly_halving_failing_term (:451); sharpSATExact_mem_PWithOracle_EQOracle48 (FrontierTierC49.lean:180) gives tie only; Green 1993 / Rothe 1999 Thm 4.12 PP^A ⊄ P^{C_=P^A}; Beigel 1994; folklore P^A=NP^A, PP^A≠P^A; PSPACE oracle" }
  , { currency := ForbiddenCurrency117b02.superPolynomialSize
      constraints := "C3 FixedCostIndex_k_ComputableInPolyDeg; [actions]/[bits] separate"
      failingTerm := "Theorem 58.2 N = 2^n full-read floor (>= N actions, >= N(1+ceil(log2 N)) bits); Cor 58.3; q1(d)=8d+32 / q2(d)=2d+8; polyDeg_budget_below_fullReadFloor117b02" }
  , { currency := ForbiddenCurrency117b02.approximationOrRandomness
      constraints := "C2 SignExactAtHalf_2^(n-1)_AdditiveHalfWidth<1/2; C1 SignExact; C4 MultiplicityFaithful_IntegralConstructive; [A] additive 0, granularity 1"
      failingTerm := "eqOnly_halving_failing_term (FrontierThreshold110.lean:451); pinned_tightSatBound110_excludes_const_false (:681); pinned_zero_tolerance_estimator_positive (:703); tightSatBound110_imp_not_looseSatBound110 (:692)" }
  , { currency := ForbiddenCurrency117b02.differentModel
      constraints := "C14 CodeLevelNonBlackBox; C25 ShadowDirectionAsymmetry_ALowerVsBUpper; room 66 RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66"
      failingTerm := "Lemma 56.1 / Cor 56.2/56.3 TP erasure under downstream quotients; face_census_103.md:66-71 corrected four worlds; hAbs_imp_not_pPEqP43_110 (FrontierThreshold110.lean:397); eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110 (:403)" }
  ]

/-- The barrier table has exactly 4 rows, one per forbidden currency. -/
theorem barrierTable117b02_length : barrierTable117b02.length = 4 := rfl

/-- Each forbidden currency class has a distinct barrier receipt. -/
theorem barrierTable117b02_four_distinct_receipts :
    (barrierTable117b02.get ⟨0, by simp [barrierTable117b02]⟩).currency ≠
      (barrierTable117b02.get ⟨1, by simp [barrierTable117b02]⟩).currency ∧
    (barrierTable117b02.get ⟨1, by simp [barrierTable117b02]⟩).currency ≠
      (barrierTable117b02.get ⟨2, by simp [barrierTable117b02]⟩).currency ∧
    (barrierTable117b02.get ⟨2, by simp [barrierTable117b02]⟩).currency ≠
      (barrierTable117b02.get ⟨3, by simp [barrierTable117b02]⟩).currency := by
  simp [barrierTable117b02]

/-- BARRIER 1 KERNEL RECEIPT (richer oracle / free counts): equality-only
    count queries of polynomial budget `Q.length` cannot decide the exact
    half-line, because `eqOnly_adversary_no_halving` supplies a concrete
    indistinguishable pair in the upper and lower halves. -/
theorem barrier_richerOracle_no_halving117b02 {lo j : ℕ} (hj : 2 ≤ j)
    (Q : List ℕ) (hcard : Q.length + 2 ≤ 2 ^ (j - 1)) (D : ℕ → Bool)
    (hD : EqualityOnlyProfile117b02 Q D) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x)) := by
  exact eqOnly_adversary_no_halving hj Q hcard D hD

/-- BARRIER 2 KERNEL RECEIPT (super-polynomial size vs fixed degree k):
    a degree-`k` action budget below `2^n` cannot meet Theorem 58.2's
    `N = 2^n` full-read floor. -/
theorem barrier_superPolynomial_below_58_2_floor117b02 (k c n : ℕ)
    (h : c * (n + 1) ^ k < 2 ^ n) :
    ¬ ∃ pr : Price117b02, pr.actions ≤ c * (n + 1) ^ k ∧ FullReadFloor117b02 n pr := by
  rintro ⟨pr, hpa, ⟨ha, _⟩⟩
  omega

/-- BARRIER 3 KERNEL RECEIPT (approximation / randomness refused at [A]
    additive 0): at a tight pinned count bound, zero tolerance forces a
    strictly positive estimator sign, so the degenerate `D := false`
    comparator is excluded and no approximation can satisfy both sides. -/
theorem barrier_approximation_zero_tolerance117b02 {p : Polynomial ℕ}
    (hT : TightSatBound110 p) (A : CNF ℕ → ℤ)
    (hA : ∀ C : CNF ℕ, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) :
    ∃ C : CNF ℕ, 0 < A C :=
  pinned_zero_tolerance_estimator_positive hT A hA

/-- BARRIER 4 KERNEL RECEIPT (different model / C25 direction asymmetry):
    the A-side absence face (`hAbs = ¬ SharpPSubsetFP40`) refutes `PPEqP43`,
    and with `EQMemP48` also refutes `PPSubsetPCeqP48`; a single
    shadow-direction-symmetric statistic cannot satisfy both directions. -/
theorem barrier_differentModel_directionAsymmetry117b02
    (hAbs : FrontierTierC.TierC36.ValiantReceiptAbsence36) (hEQ : EQMemP48) :
    ¬ PPEqP43 ∧ ¬ PPSubsetPCeqP48 :=
  ⟨hAbs_imp_not_pPEqP43_110 hAbs,
    eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110 hEQ hAbs⟩

/-- THE GUARD: any candidate with REACHABILITY = 0 has crossing product 0. -/
theorem guard_zero_reachability117b02 (g : Guard117b02) (hr : g.reachability = 0) :
    guardProduct117b02 g = 0 := by
  simp [guardProduct117b02, hr]

end BarrierTaxonomy

section CrossesZeroCondition

/-- THE TIE-QUERY PROFILE RECEIPT of any field-native tie-only bond. -/
theorem tieQueryDecider117b02_profile {k k' : ℕ} (P : FieldPredicate117b02 k')
    (ttr : TieTranslation117b02 k k' P) (r : ℕ → CNF ℕ)
    (hr : ∀ K : ℕ, SharpSAT (r K) = K) (hb : TieBond117b02 P ttr)
    (Q : List ℕ) :
    EqualityOnlyProfile117b02 Q (tieQueryDecider117b02 P ttr r Q) := by
  intro s t hst
  unfold tieQueryDecider117b02
  congr 1
  apply List.map_congr_left
  intro K hK
  have hsf : P.decF (ttr.TT (r s, r K)) = true ↔ s = K := by
    exact ((P.hcorr (ttr.TT (r s, r K))).trans (hb (r s) (r K))).trans
      (by rw [hr s, hr K])
  have htf : P.decF (ttr.TT (r t, r K)) = true ↔ t = K := by
    exact ((P.hcorr (ttr.TT (r t, r K))).trans (hb (r t) (r K))).trans
      (by rw [hr t, hr K])
  have hstK : s = K ↔ t = K := hst K hK
  cases hA : P.decF (ttr.TT (r s, r K)) <;>
    cases hB : P.decF (ttr.TT (r t, r K)) <;> simp_all

/-- THE FORMAL CONDITION [D] STATEMENT FOR `CROSSES = 0` OVER
    `closure(Γ117)`: every field-native tie-only bond admitted by the
    protocol (degree-k, additive 0, granularity 1, Set.univ, four forbidden
    currencies excluded) has a decider that provably FAILS the exact halving
    predicate once its polynomial equality-query budget is below `2^(j-1)`.
    Hence no strictly weaker field-native bond crosses the boundary;
    an order-mode bond is already `OrderPredicate110` ≡ `thresholdComparisonEQ49`
    under `EQMemP48`. This is a PROTOCOL-relative condition, NOT `¬ OrderPredicate110`. -/
def CrossesZeroCondition117b02 : Prop :=
  ∀ {k k' : ℕ} (P : FieldPredicate117b02 k') (ttr : TieTranslation117b02 k k' P)
    (r : ℕ → CNF ℕ) (hr : ∀ K : ℕ, SharpSAT (r K) = K)
    (hb : TieBond117b02 P ttr) {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ)
    (hcard : Q.length + 2 ≤ 2 ^ (j - 1)),
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (tieQueryDecider117b02 P ttr r Q x = true ↔ lo + 2 ^ (j - 1) ≤ x))

/-- `CrossesZeroCondition117b02` IS KERNEL-RECEIPTED (EXIT=0, trio-only). -/
theorem crossesZeroCondition117b02 : CrossesZeroCondition117b02 := by
  intro k k' P ttr r hr hb lo j hj Q hcard
  exact barrier_richerOracle_no_halving117b02 hj Q hcard
    (tieQueryDecider117b02 P ttr r Q)
    (tieQueryDecider117b02_profile P ttr r hr hb Q)

/-- EXPLICIT NON-REFUTATION: `CROSSES = 0` is compatible with
    `OrderPredicate110`; the boundary concerns this translation protocol,
    not the truth of `P = NP` or `P ≠ NP`. -/
theorem crossesZeroCondition117b02_compatible_with_order
    (hOrd : OrderPredicate110) : CrossesZeroCondition117b02 :=
  crossesZeroCondition117b02

/-- THE EXACT CLOSURE LEDGER in `closure(Γ117)` (all receipts from
    `FrontierThreshold110`, no new atom, no smuggled bridge). -/
theorem boundary117_ledger :
    ClosureGamma117b02 ∧
    (EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43) ∧
    (EQMemP48 → (PPEqP43 ↔ PPSubsetPCeqP48)) ∧
    (PPSubsetPCeqP48 ↔ thresholdComparisonEQ49) ∧
    (FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)) ∧
    (OrderPredicate110 → PPSubsetPCeqP48) ∧
    (FrontierTierC.TierC36.ValiantReceiptAbsence36 → ¬ PPEqP43) ∧
    CrossesZeroCondition117b02 := by
  exact ⟨closureGamma117b02,
    eqMemP48_and_orderPredicate110_iff_pPEqP43,
    eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110,
    pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110,
    fingerprintBridge108_sandwich_110,
    fun hOrd => b_PP_bridge_110 (orderPredicate110_iff_pPEqP43.mp hOrd),
    hAbs_imp_not_pPEqP43_110,
    crossesZeroCondition117b02⟩

/-- THE EXACT CROSSING OBLIGATION (formal condition [D], NEVER INHABITED;
    sibling room `nonrel_118`): a non-relativizing counting/order technique
    supplying `OrderPredicate110` at fixed degree with granularity 1,
    additive 0, `Set.univ` and no forbidden currency. Equivalently, under
    `EQMemP48`, the named bridge `thresholdComparisonEQ49`. -/
def CrossingTechnique117b02 : Prop := OrderPredicate110

theorem crossingTechnique117b02_iff_bridge_under_eq (hEQ : EQMemP48) :
    CrossingTechnique117b02 ↔ thresholdComparisonEQ49 :=
  orderPredicate110_iff_pPEqP43.trans
    ((pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48 hEQ).trans
      pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110)

theorem crossingTechnique117b02_imp_pPSubsetPCeqP48 (h : CrossingTechnique117b02) :
    PPSubsetPCeqP48 :=
  b_PP_bridge_110 (orderPredicate110_iff_pPEqP43.mp h)

end CrossesZeroCondition

section Calibration

#print axioms closureGamma117b02
#print axioms barrierTable117b02_length
#print axioms barrierTable117b02_four_distinct_receipts
#print axioms barrier_richerOracle_no_halving117b02
#print axioms barrier_superPolynomial_below_58_2_floor117b02
#print axioms barrier_approximation_zero_tolerance117b02
#print axioms barrier_differentModel_directionAsymmetry117b02
#print axioms guard_zero_reachability117b02
#print axioms tieQueryDecider117b02_profile
#print axioms crossesZeroCondition117b02
#print axioms crossesZeroCondition117b02_compatible_with_order
#print axioms boundary117_ledger
#print axioms crossingTechnique117b02_iff_bridge_under_eq
#print axioms crossingTechnique117b02_imp_pPSubsetPCeqP48

end Calibration

end FrontierBoundary117_b02
