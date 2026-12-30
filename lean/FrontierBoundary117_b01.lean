/-
  ROOM boundary_117 / BATCH 01 -- KERNEL-CHECKED FIELD-NATIVE TRANSLATION
  INTERFACE AND FIXED-POINT / NO-FREE-LUNCH BOUNDARY CHARACTERIZATION.

  MODE: grounded. User direction (verbatim choice): "do the prove and the
  non relativizing construct in separate rooms" -- this room is THE PROVE:
  turn the invariant CROSSES = 0 into an explicit, kernel-checked boundary
  characterization of our search protocol, NOT another field enumeration.
  Sibling room: nonrel_118.

  SOLE IN-REPO IMPORT: FrontierThreshold110 (EXIT=0 receipt `227e6531`).
  Fixed sliderule [A]: 3 x 180 s per batch, 2 batches declared before first
  compile, serialized slot -Owner boundary-117; on overrun book
  `refusal_runtime_budget_117_b<nn>` with exact errors and NO 4th compile.
  Kernel grade EXIT=0, every `#print axioms` strictly within
  [propext, Classical.choice, Quot.sound], 0 sorryAx, 0 sorry/admit/axiom/
  native_decide constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma117 :=
  FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 :=
  FrontierTierC49.ClosureGamma49, witnessed by closureGamma117 with no added
  constant. The universe outside closure(Gamma117) is unclosed, a compound of ∞;
  no statement about it is asserted.

  ANTI-ALIAS: no smuggled hAbs / hPP / PPSubsetPCeqP48 / OrderPredicate110
  as a hypothesis of a claimed unconditional bridge. All appearances of those
  names are in exact conditional equivalences or in the fixed-point conclusion
  of a translation interface, never as an assumed input. No unconditional
  P = NP or P != NP claim. [B] fractional coverage is search only, never a
  proof obligation. [C] unbundle (count vs order; tie vs threshold) and
  import (field-native predicate vs our cone) remain independent moves.
-/
import FrontierThreshold110

namespace FrontierBoundary117_b01

open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierNewAtom103
open FrontierKernelSweep101_08
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for boundary_117. -/
def ClosureGamma117 : Prop :=
  FrontierThreshold110.ClosureGamma110

/-- WITNESS OF `ClosureGamma117`: no hypothesis, no added constant. -/
theorem closureGamma117 : ClosureGamma117 :=
  FrontierThreshold110.closureGamma110

end ClosureDeclaration

section TranslationInterface117

/-- A FIELD-NATIVE EXACT PREDICATE at fixed degree `k'` ([A], C14): the field's
    own domain `α`, its own code-level encoding `encF`, its own exact relation
    `F`, and a deterministic degree-`k'` Boolean evaluator `decF` of `F`.
    No oracle, no approximation, no randomness, no super-polynomial size,
    no model change: the four forbidden currencies are excluded by construction. -/
structure FieldPredicate117 (k' : ℕ) where
  α : Type
  encF : α ↪ List Bool
  F : α → Prop
  decF : α → Bool
  hdec : ComputableInPolyDeg k' decF encF encBool
  hcorr : ∀ x : α, decF x = true ↔ F x

/-- A CODE-LEVEL DEGREE-`k` TRANSLATION (C14) from our fixed
    `CNF ℕ × ℕ` order-query substrate into the field's own domain. The second
    component is a granularity-1 integer target `q`, never approximate. -/
structure OrderTranslation117 (k k' : ℕ) (P : FieldPredicate117 k') where
  T : CNF ℕ × ℕ → P.α
  hT : ComputableInPolyDeg k T (encProd encCNF encNat) P.encF

/-- A CODE-LEVEL DEGREE-`k` TRANSLATION (C14) from our fixed
    `CNF ℕ × CNF ℕ` equality-query substrate into the field's own domain. -/
structure TieTranslation117 (k k' : ℕ) (P : FieldPredicate117 k') where
  TT : CNF ℕ × CNF ℕ → P.α
  hTT : ComputableInPolyDeg k TT (encProd encCNF encCNF) P.encF

/-- THE ORDER-MODE EXACTNESS BOND ([A], granularity 1, additive 0, Set.univ,
    fixed tolerance E = 0, never re-widened): the field's own relation `F`
    pulled back along `T` is exactly `q ≤ SharpSAT C`. -/
def OrderBond117 {k k' : ℕ} (P : FieldPredicate117 k')
    (tr : OrderTranslation117 k k' P) : Prop :=
  ∀ C : CNF ℕ, ∀ q : ℕ, P.F (tr.T (C, q)) ↔ q ≤ SharpSAT C

/-- THE TIE-ONLY EXACTNESS BOND: the strictly weaker field-native relation,
    equality of `#SAT` with no comparison and no half-line sign. -/
def TieBond117 {k k' : ℕ} (P : FieldPredicate117 k')
    (ttr : TieTranslation117 k k' P) : Prop :=
  ∀ C C' : CNF ℕ, P.F (ttr.TT (C, C')) ↔ SharpSAT C = SharpSAT C'

/-- SEPARATE PRICING ([bits] and [actions], never summed, Fig 12 :125-126):
    `bits` prices the description, `actions` prices finding out whether it
    holds. Theorem 58.2's `N = 2^n` full-read floor is the formal condition
    `FullReadFloor117`: `≥ N` actions and `≥ N(1+⌈log₂ N⌉) = N(1+n)` bits. -/
structure Price117 where
  bits : ℕ
  actions : ℕ

/-- THE FORMAL CONDITION FOR THEOREM 58.2 `N = 2^n` FULL-READ FLOOR. -/
def FullReadFloor117 (n : ℕ) (pr : Price117) : Prop :=
  2 ^ n ≤ pr.actions ∧ 2 ^ n * (1 + n) ≤ pr.bits

/-- AN EQUALITY-ONLY QUERY PROFILE: on the scalar count range, the Boolean
    answer is determined by agreement on a finite list `Q` of exact tie targets
    `s = K`. This is the exact information content of `EQMemP48` /
    `FingerprintBridge108` (granularity 1, additive 0). -/
def EqualityOnlyProfile117 (Q : List ℕ) (D : ℕ → Bool) : Prop :=
  ∀ s t : ℕ, (∀ K ∈ Q, (s = K ↔ t = K)) → D s = D t

end TranslationInterface117

section CompositionReceipts

/-- ORDER-MODE COMPOSITION RECEIPT: `decF ∘ T` is degree-indexed computable
    by C3 (`computableInPolyTime_iff_exists_polyDeg`). -/
theorem fieldPredicate_comp_orderTranslation_polyTime
    {k k' : ℕ} (P : FieldPredicate117 k') (tr : OrderTranslation117 k k' P) :
    ComputableInPolyTime (fun x : CNF ℕ × ℕ => P.decF (tr.T x))
      (encProd encCNF encNat) encBool := by
  exact (computableInPolyDeg_imp_polyTime P.hdec).comp
    (computableInPolyDeg_imp_polyTime tr.hT)

/-- TIE-MODE COMPOSITION RECEIPT. -/
theorem fieldPredicate_comp_tieTranslation_polyTime
    {k k' : ℕ} (P : FieldPredicate117 k') (ttr : TieTranslation117 k k' P) :
    ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => P.decF (ttr.TT x))
      (encProd encCNF encCNF) encBool := by
  exact (computableInPolyDeg_imp_polyTime P.hdec).comp
    (computableInPolyDeg_imp_polyTime ttr.hTT)

/-- IDENTITY TRANSLATION RECEIPT on `CNF ℕ × ℕ` (order mode). -/
theorem exists_polyDeg_identity_cnf_nat :
    ∃ k₀ : ℕ, ComputableInPolyDeg k₀ (fun x : CNF ℕ × ℕ => x)
      (encProd encCNF encNat) (encProd encCNF encNat) := by
  exact (computableInPolyTime_iff_exists_polyDeg).1
    (ComputableInPolyTime.id' :
      ComputableInPolyTime (fun x : CNF ℕ × ℕ => x)
        (encProd encCNF encNat) (encProd encCNF encNat))

/-- IDENTITY TRANSLATION RECEIPT on `CNF ℕ × CNF ℕ` (tie mode). -/
theorem exists_polyDeg_identity_cnf_pair :
    ∃ k₀ : ℕ, ComputableInPolyDeg k₀ (fun x : CNF ℕ × CNF ℕ => x)
      (encProd encCNF encCNF) (encProd encCNF encCNF) := by
  exact (computableInPolyTime_iff_exists_polyDeg).1
    (ComputableInPolyTime.id' :
      ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => x)
        (encProd encCNF encCNF) (encProd encCNF encCNF))

end CompositionReceipts

section FixedPointTheorems

/-- THE ORDER FIXED POINT: an order-mode interface *is* `OrderPredicate110`,
    whose ordinary-term body already contains the degree-`k` deterministic
    comparator `q ≤ SharpSAT C`. No order step is manufactured for free. -/
theorem orderBond117_imp_orderPredicate
    {k k' : ℕ} (P : FieldPredicate117 k') (tr : OrderTranslation117 k k' P)
    (hb : OrderBond117 P tr) :
    OrderPredicate110 := by
  have hcomp := fieldPredicate_comp_orderTranslation_polyTime P tr
  obtain ⟨d, hd⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hcomp
  refine ⟨d, fun x => P.decF (tr.T x), hd, ?_⟩
  intro C q
  exact (P.hcorr (tr.T (C, q))).trans (hb C q)

/-- CONVERSE ORDER FIXED POINT: `OrderPredicate110` builds an order-mode
    interface on the identity translation, so the interface adds no strength. -/
theorem orderPredicate_imp_orderBond117 (hOrd : OrderPredicate110) :
    ∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr := by
  obtain ⟨k', D, hDdeg, hDcorr⟩ := hOrd
  let P : FieldPredicate117 k' :=
    { α := CNF ℕ × ℕ
      encF := encProd encCNF encNat
      F := fun x => x.2 ≤ SharpSAT x.1
      decF := D
      hdec := hDdeg
      hcorr := fun x => hDcorr x.1 x.2 }
  obtain ⟨k₀, hk₀⟩ := exists_polyDeg_identity_cnf_nat
  let tr : OrderTranslation117 k₀ k' P :=
    { T := fun x => x
      hT := hk₀ }
  exact ⟨k₀, k', P, tr, fun C q => Iff.rfl⟩

/-- EXACT ORDER FIXED-POINT EQUIVALENCE (unconditional, no named atom assumed). -/
theorem orderBond117_iff_orderPredicate :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr) ↔ OrderPredicate110 :=
  ⟨fun ⟨_, _, P, tr, hb⟩ => orderBond117_imp_orderPredicate P tr hb,
    orderPredicate_imp_orderBond117⟩

/-- THE TIE-ONLY FIXED POINT: a tie-mode interface is *exactly* `EQMemP48`
    (exact equality of `#SAT`, strictly weaker than order). -/
theorem tieBond117_imp_EQMemP48
    {k k' : ℕ} (P : FieldPredicate117 k') (ttr : TieTranslation117 k k' P)
    (hb : TieBond117 P ttr) :
    EQMemP48 := by
  have hcomp := fieldPredicate_comp_tieTranslation_polyTime P ttr
  obtain ⟨d, hd⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hcomp
  refine ⟨d, fun x : CNF ℕ × CNF ℕ => P.decF (ttr.TT x), hd, ?_⟩
  intro C C'
  exact (P.hcorr (ttr.TT (C, C'))).trans (hb C C')

/-- CONVERSE TIE FIXED POINT: `EQMemP48` builds a tie-mode interface on the
    identity translation. -/
theorem eqMemP48_imp_tieBond117 (hEQ : EQMemP48) :
    ∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ ttr : TieTranslation117 k k' P,
      TieBond117 P ttr := by
  obtain ⟨k', E, hEdeg, hEcorr⟩ := hEQ
  let P : FieldPredicate117 k' :=
    { α := CNF ℕ × CNF ℕ
      encF := encProd encCNF encCNF
      F := fun x => SharpSAT x.1 = SharpSAT x.2
      decF := E
      hdec := hEdeg
      hcorr := fun x => hEcorr x.1 x.2 }
  obtain ⟨k₀, hk₀⟩ := exists_polyDeg_identity_cnf_pair
  let ttr : TieTranslation117 k₀ k' P :=
    { TT := fun x => x
      hTT := hk₀ }
  exact ⟨k₀, k', P, ttr, fun C C' => Iff.rfl⟩

/-- EXACT TIE FIXED-POINT EQUIVALENCE. -/
theorem tieBond117_iff_EQMemP48 :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ ttr : TieTranslation117 k k' P,
      TieBond117 P ttr) ↔ EQMemP48 :=
  ⟨fun ⟨_, _, P, ttr, hb⟩ => tieBond117_imp_EQMemP48 P ttr hb,
    eqMemP48_imp_tieBond117⟩

/-- CANONICAL FIELD-NATIVE TIE INTERFACE from `CanonicalFingerprint103`:
    a degree-`k` integer scalar injective on `#SAT` supplies tie mode ONLY,
    because `F(z, z') := z = z'` has no monotonicity requirement. -/
theorem canonicalFingerprint103_imp_tieBond117 {k : ℕ}
    (h : CanonicalFingerprint103 k) :
    ∃ dT : ℕ, ∃ dF : ℕ, ∃ (P : FieldPredicate117 dF),
      ∃ ttr : TieTranslation117 dT dF P, TieBond117 P ttr := by
  obtain ⟨score, p, hscore, _, hcorr⟩ := h
  obtain ⟨dF, hEqDeg⟩ := (computableInPolyTime_iff_exists_polyDeg).1
    (by fun_prop : ComputableInPolyTime (fun z : ℤ × ℤ => decide (z.1 = z.2))
      (encProd encIntBin encIntBin) encBool)
  let P : FieldPredicate117 dF :=
    { α := ℤ × ℤ
      encF := encProd encIntBin encIntBin
      F := fun z => z.1 = z.2
      decF := fun z => decide (z.1 = z.2)
      hdec := hEqDeg
      hcorr := fun z => by rw [decide_eq_true_eq] }
  have hfst : ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => score x.1)
      (encProd encCNF encCNF) encIntBin :=
    (computableInPolyDeg_imp_polyTime hscore).comp
      (ComputableInPolyTime.fst encCNF encCNF)
  have hsnd : ComputableInPolyTime (fun x : CNF ℕ × CNF ℕ => score x.2)
      (encProd encCNF encCNF) encIntBin :=
    (computableInPolyDeg_imp_polyTime hscore).comp
      (ComputableInPolyTime.snd encCNF encCNF)
  obtain ⟨dT, hPairDeg⟩ := (computableInPolyTime_iff_exists_polyDeg).1 (hfst.prod hsnd)
  let ttr : TieTranslation117 dT dF P :=
    { TT := fun x => (score x.1, score x.2)
      hTT := hPairDeg }
  refine ⟨dT, dF, P, ttr, ?_⟩
  intro C C'
  dsimp only [P, ttr]
  exact hcorr C C'

/-- FIXED-POINT CASCADE: order-mode interface ⇒ `OrderPredicate110` ⇒
    `PPEqP43` ⇒ `PPSubsetPCeqP48` ⇒ `thresholdComparisonEQ49`. -/
theorem orderBond117_iff_pPEqP43 :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr) ↔ PPEqP43 :=
  orderBond117_iff_orderPredicate.trans orderPredicate110_iff_pPEqP43

theorem orderBond117_imp_pPSubsetPCeqP48 :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr) → PPSubsetPCeqP48 :=
  fun h => b_PP_bridge_110 (orderBond117_iff_pPEqP43.mp h)

theorem orderBond117_imp_thresholdComparisonEQ49 :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr) → thresholdComparisonEQ49 :=
  fun h => pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110.mp
    (orderBond117_imp_pPSubsetPCeqP48 h)

/-- CONDITIONAL FIXED POINT (the exact no-free-lunch statement): under
    `EQMemP48` alone (i.e. tie mode already available), an order-mode
    interface exists iff the unpaid named bridge `thresholdComparisonEQ49`
    is already available. Order is never obtained from tie-only bonds
    without paying the named comparison step. -/
theorem eqMemP48_iff_orderBond117_thresholdComparisonEQ49 (hEQ : EQMemP48) :
    (∃ k k' : ℕ, ∃ (P : FieldPredicate117 k'), ∃ tr : OrderTranslation117 k k' P,
      OrderBond117 P tr) ↔ thresholdComparisonEQ49 := by
  rw [orderBond117_iff_pPEqP43]
  exact (pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48 hEQ).trans
    pPSubsetPCeqP48_iff_thresholdComparisonEQ49_110

end FixedPointTheorems

section AdversaryAndPricing

/-- THE TIE-QUERY DECIDER of a tie-mode interface along the parsimonious
    constant-CNF ladder `r` (`SharpSAT (r K) = K`): it tests the finite list
    `Q` of exact tie targets `K` through the field's own degree-`k'` evaluator. -/
def tieQueryDecider117 {k k' : ℕ} (P : FieldPredicate117 k')
    (ttr : TieTranslation117 k k' P) (r : ℕ → CNF ℕ) (Q : List ℕ) (s : ℕ) : Bool :=
  (Q.map (fun K => P.decF (ttr.TT (r s, r K)))).any id

/-- THE TIE-QUERY DECIDER HAS AN EXACT EQUALITY-ONLY PROFILE on `Q`,
    kernel-checked from the tie bond and `SharpSAT (r K) = K`. -/
theorem tieQueryDecider117_profile {k k' : ℕ} (P : FieldPredicate117 k')
    (ttr : TieTranslation117 k k' P) (r : ℕ → CNF ℕ)
    (hr : ∀ K : ℕ, SharpSAT (r K) = K) (hb : TieBond117 P ttr)
    (Q : List ℕ) :
    EqualityOnlyProfile117 Q (tieQueryDecider117 P ttr r Q) := by
  intro s t hst
  unfold tieQueryDecider117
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

/-- TYPED NO-DERIVATION THEOREM (the exact finite obstruction behind
    `CROSSES = 0`): from ANY field-native tie-only bond, a decider restricted
    to `Q.length` exact equality targets cannot decide the halving predicate
    `lo + 2^(j-1) ≤ s` on `[lo, lo + 2^j)` once `Q.length + 2 ≤ 2^(j-1)`.
    With fixed degree `k` (C3), `Q.length` grows polynomially in the input
    length while `2^(j-1)` at `j = Θ(n)` grows exponentially (Theorem 58.2). -/
theorem tieQueryDecider117_adversary_no_halving {k k' : ℕ}
    (P : FieldPredicate117 k') (ttr : TieTranslation117 k k' P)
    (r : ℕ → CNF ℕ) (hr : ∀ K : ℕ, SharpSAT (r K) = K) (hb : TieBond117 P ttr)
    {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ) (hcard : Q.length + 2 ≤ 2 ^ (j - 1)) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (tieQueryDecider117 P ttr r Q x = true ↔ lo + 2 ^ (j - 1) ≤ x)) := by
  exact eqOnly_adversary_no_halving hj Q hcard
    (tieQueryDecider117 P ttr r Q) (tieQueryDecider117_profile P ttr r hr hb Q)

/-- SEPARATE-CURRENCY PRICING RECEIPT: `[bits]` and `[actions]` are distinct
    fields and do not admit an exchange rate (Fig 12 :125-126). -/
theorem price117_currencies_do_not_add (p q : Price117)
    (hb : p.bits ≤ q.bits) (ha : q.actions < p.actions) : p ≠ q := by
  intro heq
  subst q
  omega

/-- FIXED-DEGREE BUDGET vs THEOREM 58.2 FULL-READ FLOOR: any degree-`k`
    budget `c * (n+1)^k` that is strictly below `2^n` cannot meet the
    `N = 2^n` full-read floor in `[actions]`. -/
theorem polyDeg_budget_below_fullReadFloor117 (k c n : ℕ)
    (h : c * (n + 1) ^ k < 2 ^ n) :
    ¬ ∃ pr : Price117, pr.actions ≤ c * (n + 1) ^ k ∧ FullReadFloor117 n pr := by
  rintro ⟨pr, hpa, ⟨ha, _⟩⟩
  omega

end AdversaryAndPricing

section Calibration

#print axioms closureGamma117
#print axioms fieldPredicate_comp_orderTranslation_polyTime
#print axioms fieldPredicate_comp_tieTranslation_polyTime
#print axioms exists_polyDeg_identity_cnf_nat
#print axioms exists_polyDeg_identity_cnf_pair
#print axioms orderBond117_imp_orderPredicate
#print axioms orderPredicate_imp_orderBond117
#print axioms orderBond117_iff_orderPredicate
#print axioms tieBond117_imp_EQMemP48
#print axioms eqMemP48_imp_tieBond117
#print axioms tieBond117_iff_EQMemP48
#print axioms canonicalFingerprint103_imp_tieBond117
#print axioms orderBond117_iff_pPEqP43
#print axioms orderBond117_imp_pPSubsetPCeqP48
#print axioms orderBond117_imp_thresholdComparisonEQ49
#print axioms eqMemP48_iff_orderBond117_thresholdComparisonEQ49
#print axioms tieQueryDecider117_profile
#print axioms tieQueryDecider117_adversary_no_halving
#print axioms price117_currencies_do_not_add
#print axioms polyDeg_budget_below_fullReadFloor117

end Calibration

end FrontierBoundary117_b01
