/-
  ROOM counting_fiber_114 / BATCH 02 (REPAIRED + PRICE LEDGER) -- KERNEL-GRADED
  COUNTING-FIBER ANALOGUE OF
  `HasCircuitOfLevel.exists_solutionCount_eq` (constantterm/gln,
  ForMathlib/Circuit/WitnessCounting.lean) IN OUR OWN cslib-FRONTIER CURRENCY.

  MODE: grounded. Sole authored in-repo import: FrontierKernelSweep101_b10.
  [A] SLIDERULE / HOW TOLERANCE fixed in advance: 3 compile attempts x 180 s
      wall-clock per batch (2 batches declared before first compile) under
      lean-build-slot.ps1 -Owner counting-fiber-114; no re-widening;
      refusal_runtime_budget_114_b<nn> booked on overrun, no 4th compile.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] unbundle-vs-import are two independent moves when a compound residue is
      two named errors; neither move is collapsed into the other.
  [D] closure declared as a formal condition per room; the universe outside it
      is unclosed and a compound of infinity.

  SEMANTIC SOURCE PATTERN (NOT IMPORTABLE): given a bounded circuit deciding
  `p : (I -> Bool) x Omega -> Prop`, there exist a finite type A, a relation r,
  and an explicit bound card A <= size Omega + 1 + sigma s, with
  `forall x, solutionCount r (fun i _ => x i) =
     sum omega, propIndicator (p (x, omega))`; proof by an injective
  `run : Omega -> (A -> Bits ...)` plus `Fintype.sum_of_injective`. Semantic
  content: an exact, multiplicity-faithful, code-level counting transform with
  an explicit auxiliary-domain size bound (C3 MultiplicityFaithful +
  C14 CodeLevelNonBlackBox). It does NOT make the count polynomial-time
  computable.

  OUR CURRENCY: CNF Nat, SharpSAT, encCNF, encBits, encBool, encProd,
  ComputableInPolyDeg (FrontierTierC46 via b10), propIndicator114,
  bounded witness words BoundedWord114 m, auxiliary index cells
  AuxCell114 m with Fintype.card = 3*m+1, injective
  run114 : BoundedWord114 m -> (AuxCell114 m -> Bool), and the exact
  Fintype.sum_of_injective counting identity.

  ANTI-ALIAS RULE: every definition below is authored from the counting-fiber
  mechanism; NO def is an alias of ExactCertShape k, OrderPredicate110,
  PPSubsetPCeqP48, thresholdComparisonEQ49, SharpPSubsetFP40, HalfCertShape k,
  ValiantReceiptAbsence36 (hAbs), or PEqNP40 -> PPEqP43 (hPP). Neither hAbs
  nor hPP is inhabited or used as a hypothesis. No unconditional P = NP or
  P != NP claim. This room is an OUTWARD import candidate for the
  counting-fiber half of ExactCalibratedWitness103 only.
-/

import FrontierKernelSweep101_b10

namespace FrontierCountingFiber114_02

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
set_option linter.style.haveILetI false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for counting_fiber_114 b02. -/
def ClosureGamma114 : Prop :=
  FrontierKernelSweep101_10.ClosureGamma10110

/-- WITNESS OF ClosureGamma114: no hypothesis, no added constant. -/
theorem closureGamma114 : ClosureGamma114 :=
  FrontierKernelSweep101_10.closureGamma10110

end ClosureDeclaration

section CountingFiberMechanism

/-- Our own granularity-1 indicator: 1 when the witness predicate holds,
    0 otherwise. Field-native replacement for gln's `propIndicator`. -/
def propIndicator114 (P : Prop) [Decidable P] : ℕ :=
  if P then 1 else 0

/-- The finite AUXILIARY DOMAIN of index cells of a degree-`k` witness decider
    at witness-length budget `m`: a length marker `Fin (m+1)` plus a
    position/bit probe `(Fin m) x Bool`. This is authored from the
    counting-fiber probe mechanism, not from any named atom. -/
abbrev AuxCell114 (m : ℕ) : Type :=
  Fin (m + 1) ⊕ (Fin m × Bool)

/-- EXPLICIT AUXILIARY-DOMAIN SIZE BOUND: `card A = 3*m + 1`, polynomial in
    the witness-length budget `m = q.eval (encCNF C).length`. -/
theorem card_auxCell114 (m : ℕ) : Fintype.card (AuxCell114 m) = 3 * m + 1 := by
  simp only [AuxCell114, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

/-- The finite bounded witness space: words of length at most `m`, tagged by
    their exact length `l : Fin (m+1)` and carrying their bits on `Fin l.val`.
    Every word of `List Bool` of length `<= m` appears exactly once. -/
abbrev BoundedWord114 (m : ℕ) : Type :=
  Σ l : Fin (m + 1), Fin l.val → Bool

/-- The canonical list representative of a bounded witness word. -/
def wordOf114 (m : ℕ) (w : BoundedWord114 m) : List Bool :=
  List.ofFn w.2

/-- `wordOf114` is injective: length tag first, then bit values. -/
theorem wordOf114_injective (m : ℕ) : Function.Injective (wordOf114 m) := by
  rintro ⟨l, f⟩ ⟨l', g⟩ h
  have hlen : l.val = l'.val := by
    have hc := congrArg List.length h
    simpa only [wordOf114, List.length_ofFn] using hc
  have hll : l = l' := Fin.ext hlen
  subst l'
  congr 1
  funext i
  have hget := congrArg (fun w : List Bool => w.getD i.val false) h
  simpa only [wordOf114, List.getD_ofFn_of_lt f i.isLt false,
    List.getD_ofFn_of_lt g i.isLt false] using hget

/-- THE INJECTIVE RUN MAP of the counting-fiber transform:
    `run114 m : BoundedWord114 m -> (AuxCell114 m -> Bool)`.
    The length tag is recovered from the `Sum.inl` probes, and every bit of
    the witness is recovered from the `Sum.inr` probes. -/
def run114 (m : ℕ) (w : BoundedWord114 m) : AuxCell114 m → Bool
  | Sum.inl l => decide (w.1.val = l.val)
  | Sum.inr (j, b) =>
      if hj : j.val < w.1.val then decide (w.2 ⟨j.val, hj⟩ = b) else false

/-- INJECTIVITY OF `run114`: the exact kernel receipt that drives
    `Fintype.sum_of_injective`. -/
theorem run114_injective (m : ℕ) : Function.Injective (run114 m) := by
  rintro ⟨l, f⟩ ⟨l', g⟩ h
  have hlen : l.val = l'.val := by
    simpa [run114] using congrFun h (Sum.inl l')
  have hll : l = l' := Fin.ext hlen
  subst l'
  congr 1
  funext i
  have hj : i.val < m := lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l.isLt)
  let j : Fin m := ⟨i.val, hj⟩
  have hj' : j.val < l.val := i.isLt
  have hc := congrFun h (Sum.inr (j, f i))
  have hgi : g i = f i := by simpa [run114, j, hj'] using hc
  exact hgi.symm

/-- The exact finite-cardinality identity:
    `sum x, propIndicator114 (P x) = (Finset.univ.filter P).card`. -/
theorem sum_propIndicator_eq_card_filter {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (∑ x : α, propIndicator114 (P x)) = (Finset.univ.filter P).card := by
  classical
  simp only [propIndicator114]
  rw [← Finset.sum_filter]
  simp

/-- FIELD-NATIVE COUNT-FIBER INTERFACE (C3 MultiplicityFaithful +
    C14 CodeLevelNonBlackBox): a decidable witness predicate `p` on
    `(C, omega)` with witness length bounded by a polynomial `q` of the
    encoded input length, together with an explicit degree-`k`
    `ComputableInPolyDeg` decider `D` for `(C, omega)`. No count evaluator,
    no threshold comparator, no oracle, no `hAbs`/`hPP`. -/
def CountFiber114 (k : ℕ) (q : Polynomial ℕ) : Prop :=
  ∃ (p : CNF ℕ → List Bool → Prop) (D : CNF ℕ × List Bool → Bool),
    ComputableInPolyDeg k D (encProd encCNF encBits) encBool ∧
    (∀ C ω, D (C, ω) = true ↔ p C ω) ∧
    (∀ C ω, p C ω → ω.length ≤ q.eval (encCNF C).length)

/-- THE COUNTING RELATION built explicitly from `D` on auxiliary assignments
    `A -> Bool`: `r C y` iff `y` is the injective `run114` image of some
    bounded witness `w` accepted by `D`. Multiplicity-faithful at granularity 1
    by `run114_injective`. -/
def FiberRelation114 (D : CNF ℕ × List Bool → Bool) (m : ℕ) (C : CNF ℕ)
    (y : AuxCell114 m → Bool) : Prop :=
  ∃ w : BoundedWord114 m, run114 m w = y ∧ D (C, wordOf114 m w) = true

/-- THE KERNEL-GRADED ANALOGUE OF `exists_solutionCount_eq`, core form with
    explicit `p`, `D`, and size slice `m`. For every slice `m` there exist a
    finite type `A` (card `3*m+1`), a relation family `r` built from `D`, and
    the exact multiplicity-faithful count identity on every `C` whose
    polynomial witness bound `q.eval (encCNF C).length` fits in `m`.
    Proof mechanism: injective `run114` plus `Fintype.sum_of_injective`. -/
theorem exists_solutionCount_eq_114_core (k : ℕ) (q : Polynomial ℕ)
    (p : CNF ℕ → List Bool → Prop) (D : CNF ℕ × List Bool → Bool)
    (hDdeg : ComputableInPolyDeg k D (encProd encCNF encBits) encBool)
    (hDcorr : ∀ C ω, D (C, ω) = true ↔ p C ω)
    (hbound : ∀ C ω, p C ω → ω.length ≤ q.eval (encCNF C).length)
    (m : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (r : CNF ℕ → (A → Bool) → Prop),
      Fintype.card A = 3 * m + 1 ∧
      ∀ C : CNF ℕ, q.eval (encCNF C).length ≤ m →
        (Finset.univ.filter (r C)).card =
          ∑ w : BoundedWord114 m, propIndicator114 (p C (wordOf114 m w)) := by
  classical
  letI : DecidableEq (AuxCell114 m) := Classical.decEq _
  refine ⟨AuxCell114 m, inferInstance, FiberRelation114 D m, card_auxCell114 m, ?_⟩
  intro C hCm
  have hruninj : Function.Injective (run114 m) := run114_injective m
  have hrel : ∀ w : BoundedWord114 m,
      FiberRelation114 D m C (run114 m w) ↔ p C (wordOf114 m w) := by
    intro w
    constructor
    · rintro ⟨w', hw', hDw'⟩
      have hw_eq : w' = w := hruninj hw'
      subst w'
      exact (hDcorr C (wordOf114 m w)).1 hDw'
    · intro hpw
      exact ⟨w, rfl, (hDcorr C (wordOf114 m w)).2 hpw⟩
  have hsum := Fintype.sum_of_injective (run114 m) hruninj
    (fun w : BoundedWord114 m => propIndicator114 (FiberRelation114 D m C (run114 m w)))
    (fun y : (AuxCell114 m → Bool) => propIndicator114 (FiberRelation114 D m C y))
    (fun y hy => by
      unfold propIndicator114
      by_cases hry : FiberRelation114 D m C y
      · rcases hry with ⟨w, hw, _⟩
        exact False.elim (hy ⟨w, hw⟩)
      · simp [hry])
    (fun _ => rfl)
  calc
    (Finset.univ.filter (FiberRelation114 D m C)).card
        = ∑ y : (AuxCell114 m → Bool), propIndicator114 (FiberRelation114 D m C y) :=
          (sum_propIndicator_eq_card_filter (FiberRelation114 D m C)).symm
    _ = ∑ w : BoundedWord114 m,
          propIndicator114 (FiberRelation114 D m C (run114 m w)) := hsum.symm
    _ = ∑ w : BoundedWord114 m, propIndicator114 (p C (wordOf114 m w)) := by
      refine Finset.sum_congr rfl ?_
      intro w _
      by_cases hw : FiberRelation114 D m C (run114 m w)
      · have hp : p C (wordOf114 m w) := (hrel w).1 hw
        simp [propIndicator114, hw, hp]
      · have hp : ¬ p C (wordOf114 m w) := fun h => hw ((hrel w).2 h)
        simp [propIndicator114, hw, hp]

/-- PACKAGED FORM of the counting-fiber theorem: given `CountFiber114 k q`,
    the same `A`, `r` and exact count identity hold on every size slice `m`. -/
theorem exists_solutionCount_eq_114 {k : ℕ} {q : Polynomial ℕ}
    (h : CountFiber114 k q) (m : ℕ) :
    ∃ (p : CNF ℕ → List Bool → Prop) (A : Type) (_ : Fintype A)
      (r : CNF ℕ → (A → Bool) → Prop),
      Fintype.card A = 3 * m + 1 ∧
      ∀ C : CNF ℕ, q.eval (encCNF C).length ≤ m →
        (Finset.univ.filter (r C)).card =
          ∑ w : BoundedWord114 m, propIndicator114 (p C (wordOf114 m w)) := by
  obtain ⟨p, D, hDdeg, hDcorr, hbound⟩ := h
  exact ⟨p, exists_solutionCount_eq_114_core k q p D hDdeg hDcorr hbound m⟩

/-- AT-`C` COROLLARY: the auxiliary-domain bound is stated directly in terms
    of `q.eval (encCNF C).length`, matching the shape of gln's
    `card A <= size Omega + 1 + sigma s`. -/
theorem exists_solutionCount_eq_114_at {k : ℕ} {q : Polynomial ℕ}
    (h : CountFiber114 k q) (C : CNF ℕ) :
    ∃ (A : Type) (_ : Fintype A) (r : (A → Bool) → Prop)
      (p : CNF ℕ → List Bool → Prop),
      Fintype.card A = 3 * q.eval (encCNF C).length + 1 ∧
      (Finset.univ.filter r).card =
        ∑ w : BoundedWord114 (q.eval (encCNF C).length),
          propIndicator114 (p C (wordOf114 (q.eval (encCNF C).length) w)) := by
  obtain ⟨p, D, hDdeg, hDcorr, hbound⟩ := h
  let m := q.eval (encCNF C).length
  obtain ⟨A, inst, r, hcard, hid⟩ :=
    exists_solutionCount_eq_114_core k q p D hDdeg hDcorr hbound m
  exact ⟨A, inst, r C, p, hcard, hid C le_rfl⟩

end CountingFiberMechanism

section CanonicalSharpSATSpecialization

/-- CANONICAL SATISFYING-ASSIGNMENT WITNESS PREDICATE: `omega` is a canonical
    `#SAT` certificate of exact length `(encCNF C).length`, as in
    `SharpSAT.acceptCount_verifier`. -/
def satWitnessPred114 (C : CNF ℕ) (ω : List Bool) : Prop :=
  ω.length = (encCNF C).length ∧ SharpSAT.verifier (C, ω) = true

/-- THE CORRESPONDING CODE-LEVEL DECIDER for the canonical witness predicate. -/
def satDecider114 (x : CNF ℕ × List Bool) : Bool :=
  decide (x.2.length = (encCNF x.1).length) && SharpSAT.verifier x

theorem satDecider114_eq_true_iff (C : CNF ℕ) (ω : List Bool) :
    satDecider114 (C, ω) = true ↔ satWitnessPred114 C ω := by
  simp [satDecider114, satWitnessPred114]

/-- The canonical decider is polynomial-time in our substrate. -/
theorem satDecider114_polyTime :
    ComputableInPolyTime satDecider114 (encProd encCNF encBits) encBool := by
  fun_prop [satDecider114]

/-- UNCONDITIONAL INHABITATION of `CountFiber114` at `q = Polynomial.X`:
    the canonical `#SAT` counting verifier is a genuine code-level
    counting-fiber witness. This is NOT an exact-count evaluator. -/
theorem countFiber114_sat :
    ∃ k : ℕ, CountFiber114 k Polynomial.X := by
  obtain ⟨k, hk⟩ := (computableInPolyTime_iff_exists_polyDeg).1 satDecider114_polyTime
  refine ⟨k, satWitnessPred114, satDecider114, hk,
    satDecider114_eq_true_iff, ?_⟩
  intro C ω h
  have heq : ω.length = Polynomial.X.eval (encCNF C).length := by
    simpa using h.1
  exact le_of_eq heq

/-- EXACT LANDING ON `#SAT`: the sum over the finite bounded witness space
    equals `SharpSAT C` by `SharpSAT.acceptCount_verifier`, with zero
    additive slack and granularity 1. -/
theorem sum_satWitnessPred114 (C : CNF ℕ) :
    (∑ w : BoundedWord114 ((encCNF C).length),
        propIndicator114 (satWitnessPred114 C (wordOf114 ((encCNF C).length) w))) =
      SharpSAT C := by
  classical
  let m := (encCNF C).length
  change (∑ w : BoundedWord114 m,
    propIndicator114 (satWitnessPred114 C (wordOf114 m w))) = SharpSAT C
  rw [Fintype.sum_sigma]
  change (∑ l : Fin (m + 1), ∑ f : Fin l.val → Bool,
    propIndicator114 (satWitnessPred114 C (List.ofFn f))) = SharpSAT C
  have houter :
      (∑ l : Fin (m + 1), ∑ f : Fin l.val → Bool,
          propIndicator114 (satWitnessPred114 C (List.ofFn f))) =
        ∑ f : Fin m → Bool, propIndicator114 (satWitnessPred114 C (List.ofFn f)) := by
    refine Finset.sum_eq_single (Fin.last m) ?_ ?_
    · intro l _ hne
      have hlm : l.val ≠ m := by
        intro hlv
        apply hne
        exact Fin.ext (by simpa using hlv)
      apply Finset.sum_eq_zero
      intro f _
      have hf : ¬ satWitnessPred114 C (List.ofFn f) := by
        intro hp
        have hlen : (List.ofFn f).length = m := hp.1
        simp only [List.length_ofFn] at hlen
        exact hlm hlen
      simp [propIndicator114, hf]
    · intro hnot
      simp at hnot
  rw [houter]
  rw [← SharpSAT.acceptCount_verifier C]
  change (∑ f : Fin m → Bool, propIndicator114 (satWitnessPred114 C (List.ofFn f))) =
    (Finset.univ.filter fun f : Fin m → Bool =>
      SharpSAT.verifier (C, List.ofFn f) = true).card
  have hsimp :
      (∑ f : Fin m → Bool, propIndicator114 (satWitnessPred114 C (List.ofFn f))) =
      ∑ f : Fin m → Bool, propIndicator114 (SharpSAT.verifier (C, List.ofFn f) = true) := by
    refine Finset.sum_congr rfl ?_
    intro f _
    have hlen : (List.ofFn f).length = (encCNF C).length := by simp [m]
    simp [propIndicator114, satWitnessPred114, hlen]
  rw [hsimp, sum_propIndicator_eq_card_filter]

/-- SPECIALIZATION OF `exists_solutionCount_eq_114` TO `#SAT`: there exists a
    finite auxiliary domain `A` with `card A = 3 * (encCNF C).length + 1` and
    an explicitly built relation `r` whose exact solution count is
    `SharpSAT C`. No claim that this count is polynomial-time computable. -/
theorem exists_solutionCount_eq_114_sharpSAT (C : CNF ℕ) :
    ∃ (A : Type) (_ : Fintype A) (r : (A → Bool) → Prop),
      Fintype.card A = 3 * (encCNF C).length + 1 ∧
      (Finset.univ.filter r).card = SharpSAT C := by
  classical
  let m := (encCNF C).length
  letI : DecidableEq (AuxCell114 m) := Classical.decEq _
  obtain ⟨k₀, hk₀⟩ := (computableInPolyTime_iff_exists_polyDeg).1
    satDecider114_polyTime
  obtain ⟨A, inst, r, hcard, hid⟩ :=
    exists_solutionCount_eq_114_core k₀
      Polynomial.X satWitnessPred114 satDecider114 hk₀
      satDecider114_eq_true_iff
      (fun C ω h => le_of_eq (by simpa using h.1))
      m
  refine ⟨A, inst, r C, hcard, ?_⟩
  have hm : Polynomial.X.eval (encCNF C).length ≤ m := by simp [m]
  have hidC := hid C hm
  rw [hidC, sum_satWitnessPred114 C]

end CanonicalSharpSATSpecialization

section PriceAndNonBridgeLedger

/-- SEPARATE `[bits]` PRICE of the auxiliary domain: the index description of
    `A` costs `3*m+1` bits (cardinality of `AuxCell114 m`). This is NOT added
    to the `[actions]` price below (Fig 12 :125-126; room 66). -/
theorem fiberIndexBitsPrice114 (m : ℕ) :
    Fintype.card (AuxCell114 m) = 3 * m + 1 :=
  card_auxCell114 m

/-- SEPARATE `[actions]` PRICE of the solution space of the auxiliary
    assignment type `A -> Bool`: enumerating it costs `2^(3*m+1)` actions.
    No sum of currencies: `[bits]` and `[actions]` stay in distinct units. -/
theorem fiberSolutionActionsPrice114 (m : ℕ) :
    Fintype.card (AuxCell114 m → Bool) = 2 ^ (3 * m + 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, card_auxCell114 m]

/-- THEOREM 58.2 FULL-READ FLOOR against the canonical counting-fiber
    specialization: `unboundedSharpSAT101` produces `C` with `w < SharpSAT C`,
    while the auxiliary index price is only `3*(encCNF C).length + 1` bits and
    the solution-space price is `2^(3*(encCNF C).length + 1)` actions. The
    exact counting-fiber identity holds at this price but supplies NO
    deterministic degree-`k` evaluator for the resulting count. -/
theorem fiber_full_read_floor114 (w : ℕ) :
    ∃ C : CNF ℕ,
      w < SharpSAT C ∧
      Fintype.card (AuxCell114 (encCNF C).length) =
        3 * (encCNF C).length + 1 ∧
      Fintype.card (AuxCell114 (encCNF C).length → Bool) =
        2 ^ (3 * (encCNF C).length + 1) := by
  obtain ⟨C, hC⟩ := FrontierKernelSweep101_10.unboundedSharpSAT101 w
  exact ⟨C, hC, card_auxCell114 (encCNF C).length,
    fiberSolutionActionsPrice114 (encCNF C).length⟩

/-- EXPLICIT NON-BRIDGE LEDGER (kernel-checked price shape). Every theorem in
    this file is an equality of finite cardinalities or a degree-`k` decider
    certificate for a *witness predicate*, NOT for the resulting count.
    `OrderPredicate110`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`,
    `SharpPSubsetFP40`, `HalfCertShape k`, `hAbs : ValiantReceiptAbsence36`,
    and `hPP : PEqNP40 -> PPEqP43` are NEVER inhabited and NEVER used as
    hypotheses; no unconditional P = NP or P != NP claim is made. -/
theorem nonBridge_price114 (m : ℕ) :
    Fintype.card (AuxCell114 m) = 3 * m + 1 ∧
    Fintype.card (AuxCell114 m → Bool) = 2 ^ (3 * m + 1) :=
  ⟨card_auxCell114 m, fiberSolutionActionsPrice114 m⟩

end PriceAndNonBridgeLedger

section Calibration

#print axioms closureGamma114
#print axioms propIndicator114
#print axioms card_auxCell114
#print axioms wordOf114_injective
#print axioms run114_injective
#print axioms sum_propIndicator_eq_card_filter
#print axioms exists_solutionCount_eq_114_core
#print axioms exists_solutionCount_eq_114
#print axioms exists_solutionCount_eq_114_at
#print axioms satDecider114_eq_true_iff
#print axioms satDecider114_polyTime
#print axioms countFiber114_sat
#print axioms sum_satWitnessPred114
#print axioms exists_solutionCount_eq_114_sharpSAT
#print axioms fiberIndexBitsPrice114
#print axioms fiberSolutionActionsPrice114
#print axioms fiber_full_read_floor114
#print axioms nonBridge_price114

end Calibration

end FrontierCountingFiber114_02
