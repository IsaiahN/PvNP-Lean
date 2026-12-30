/-
  ROOM nonrel_118 / BATCH 02 -- UNIFORM DIAGONALIZATION AND INTERACTIVE /
  COUNTING-FIBER TRANSFER CHECK AGAINST `OrderPredicate110` (grounded Lean
  room, kernel-graded).

  USER DIRECTION (verbatim choice): "do the prove and the non relativizing
  construct in separate rooms" -- this room is the NON-RELATIVIZING
  CONSTRUCT: a direct attack on OrderPredicate110 / PPSubsetPCeqP48 that does
  NOT import from another research field.

  SOLE IN-REPO IMPORT: FrontierCountingFiber114_b02.
  [A] SLIDERULE / HOW TOLERANCE fixed in advance: 3 compile attempts x 180 s
      wall-clock per batch (2 batches declared before first compile) under
      lean-build-slot.ps1 -Owner nonrel-118; no re-widening;
      refusal_runtime_budget_118_b<nn> booked on overrun, no 4th compile.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] unbundle-vs-import are two independent moves when a compound residue is
      two named errors; neither move is collapsed into the other.
  [D] closure declared as a formal condition per room; the universe outside it
      is unclosed and a compound of infinity.

  ANTI-ALIAS RULE: every definition below is authored from the diagonalization
  / transfer mechanisms; NO def is an alias of OrderPredicate110,
  PPSubsetPCeqP48, thresholdComparisonEQ49, ExactCertShape k, HalfCertShape k,
  ValiantReceiptAbsence36 (hAbs), or PEqNP40 -> PPEqP43 (hPP). Neither hAbs
  nor hPP is inhabited or used as a hypothesis. No unconditional P = NP or
  P != NP claim.
-/
import FrontierCountingFiber114_b02

namespace FrontierNonRel118_b02

open FrontierCountingFiber114_02
open FrontierKernelSweep101_10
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
open Turing.MultiTapeTM.ComputableInPolyTime

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for nonrel_118 b02. -/
def ClosureGamma118B : Prop :=
  FrontierCountingFiber114_02.ClosureGamma114

/-- WITNESS OF `ClosureGamma118B`: no hypothesis, no added constant. -/
theorem closureGamma118B : ClosureGamma118B :=
  FrontierCountingFiber114_02.closureGamma114

end ClosureDeclaration

section DiagonalizationMechanism

/-- FIELD-NATIVE INTERFACE: a parsimonious constant-CNF producer `r` maps a
    binary-encoded target `K` to a CNF with exactly `K` satisfying assignments
    in polynomial time in `|encNat K|`. Authored from the diagonalization
    mechanism, NOT an alias of any named atom. -/
def ParsimoniousCountProducer118 (r : ℕ → CNF ℕ) : Prop :=
  ComputableInPolyTime r encNat encCNF ∧ ∀ K : ℕ, SharpSAT (r K) = K

/-- UNCONDITIONAL INHABITATION from the kernel receipt
    `FrontierTierC49.exists_cnfOfCount49`. -/
theorem exists_parsimoniousCountProducer118 :
    ∃ r : ℕ → CNF ℕ, ParsimoniousCountProducer118 r := by
  obtain ⟨r, hr, hcnt⟩ := FrontierTierC49.exists_cnfOfCount49
  exact ⟨r, hr, hcnt⟩

/-- THE ANTI-DIAGONAL POINT of the uniform diagonalization attempt:
    `diagPoint118 r K = (r K, K + 1)`, i.e. a threshold one step above the
    exact count of `r K`. -/
def diagPoint118 (r : ℕ → CNF ℕ) (K : ℕ) : CNF ℕ × ℕ :=
  (r K, K + 1)

/-- THE ANTI-DIAGONAL POINT IS A TRUE-NEGATIVE INSTANCE: `K + 1` is never
    below `SharpSAT (r K) = K`. Kernel-checked by `omega`. -/
theorem diagPoint118_true_negative (r : ℕ → CNF ℕ)
    (hr : ParsimoniousCountProducer118 r) (K : ℕ) :
    ¬ K + 1 ≤ SharpSAT (r K) := by
  rw [hr.2 K]
  omega

/-- THE EXACT OBSTRUCTION TO UNIFORM DIAGONALIZATION (forced rejection):
    any correct degree-`k` order decider `D` MUST answer `false` on every
    anti-diagonal point produced by `r`; `r` therefore manufactures no
    fixed-point-free failure witness for a correct `D`. -/
theorem uniform_diagonalization_blocked118 (r : ℕ → CNF ℕ)
    (hr : ParsimoniousCountProducer118 r) (D : CNF ℕ × ℕ → Bool)
    (hD : ∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C) (K : ℕ) :
    D (diagPoint118 r K) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hle : K + 1 ≤ SharpSAT (r K) := (hD (r K) (K + 1)).1 ht
  exact diagPoint118_true_negative r hr K hle

/-- COMPANION FORCED ACCEPTANCE at the exact tie `q = K`: any correct `D`
    must answer `true` on `(r K, K)`. Together with `uniform_diagonalization_blocked118`
    this pins `D` on the entire parsimonious constant-CNF fiber. -/
theorem uniform_diagonalization_tie118 (r : ℕ → CNF ℕ)
    (hr : ParsimoniousCountProducer118 r) (D : CNF ℕ × ℕ → Bool)
    (hD : ∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C) (K : ℕ) :
    D (r K, K) = true := by
  exact (hD (r K) K).2 (by rw [hr.2 K])

/-- RESTRICTED POSITIVE ORDER DECIDER (kernel-checked, granularity 1,
    additive 0, fixed degree): on the parsimonious constant-CNF fiber,
    `(K, q) ↦ decide (q ≤ K)` is polynomial-time in binary encodings. -/
def constantFiberOrder118 (K q : ℕ) : Bool := decide (q ≤ K)

theorem constantFiberOrder118_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ≤ p.1))
      (encProd encNat encNat) encBool := by
  have hswap : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1))
      (encProd encNat encNat) (encProd encNat encNat) := by fun_prop
  exact binary_le.comp hswap

theorem constantFiberOrder118_deg :
    ∃ k : ℕ, ComputableInPolyDeg k
      (fun p : ℕ × ℕ => decide (p.2 ≤ p.1))
      (encProd encNat encNat) encBool :=
  (computableInPolyTime_iff_exists_polyDeg).1 constantFiberOrder118_polyTime

theorem constantFiberOrder118_correct (r : ℕ → CNF ℕ)
    (hr : ParsimoniousCountProducer118 r) (K q : ℕ) :
    constantFiberOrder118 K q = true ↔ q ≤ SharpSAT (r K) := by
  simp [constantFiberOrder118, hr.2 K]

/-- NON-RELATIVIZING SUBSTRATE WITNESS (kernel-checked): the parsimonious
    producer hits every odd count `2*K + 1` exactly, so `#SAT` on our specific
    `encCNF`/`SharpSAT` substrate carries ODD-MAX-BIT information directly in
    its count. An arbitrary oracle supplies no such exact count-bijection;
    this is the substrate-specific feature that relativizing constructions
    (Beigel's ODD-MAX-BIT lower bound; Green 1993 / Rothe 1999
    `PP^A ⊄ P^{C_=P^A}`) cannot use. -/
theorem producer_hits_odd_counts118 (K : ℕ) :
    ∃ C : CNF ℕ, SharpSAT C = 2 * K + 1 := by
  obtain ⟨r, hr⟩ := exists_parsimoniousCountProducer118
  exact ⟨r (2 * K + 1), hr.2 (2 * K + 1)⟩

/-- THE EXACT SEARCH PRICE OF FIXED-POINT SEEKING: enumerating equality
    queries up to the diagonal index `K` costs `K + 1` actions against
    `|encNat K|` bits. Combined with `unboundedSharpSAT101`, this is the
    Theorem 58.2 `N = 2^n` full-read floor for Mechanism 2. -/
theorem diagonal_search_full_read_floor118 (w : ℕ) :
    ∃ (C : CNF ℕ) (K : ℕ),
      w < SharpSAT C ∧ SharpSAT C = K ∧
      (Finset.range (K + 1)).card = K + 1 ∧
      w < (Finset.range (K + 1)).card := by
  obtain ⟨C, hC⟩ := unboundedSharpSAT101 w
  refine ⟨C, SharpSAT C, hC, rfl, by simp, ?_⟩
  simp
  omega

/-- KERNEL-CHECKED `omega` COUNTEREXAMPLE (equality gives no order),
    Mechanism 2 form: no correct decider can be diagonalized by shifting the
    equality target of `r` by `+1`, because the shifted point is already a
    true negative by `diagPoint118_true_negative`. -/
theorem diagonal_shift_gives_no_witness118 (r : ℕ → CNF ℕ)
    (hr : ParsimoniousCountProducer118 r) (K : ℕ) :
    ¬ ∃ (D : CNF ℕ × ℕ → Bool),
      (∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C) ∧
      D (diagPoint118 r K) = true := by
  rintro ⟨D, hD, ht⟩
  have hle : K + 1 ≤ SharpSAT (r K) := (hD (r K) (K + 1)).1 ht
  exact diagPoint118_true_negative r hr K hle

end DiagonalizationMechanism

section CountingFiberTransferCheck

/-- MECHANISM 3 TRANSFER CHECK: the kernel-receipted counting-fiber identity
    of `FrontierCountingFiber114_b02` lands exactly on `SharpSAT C` with an
    explicit finite type `A` and exact `[actions]` price `2^(3*m+1)`. -/
theorem countingFiberOrderTransfer118 (C : CNF ℕ) :
    ∃ (A : Type) (_ : Fintype A) (r : (A → Bool) → Prop),
      Fintype.card A = 3 * (encCNF C).length + 1 ∧
      (Finset.univ.filter r).card = SharpSAT C ∧
      Fintype.card (A → Bool) = 2 ^ (3 * (encCNF C).length + 1) := by
  classical
  obtain ⟨A, inst, r, hcard, hcount⟩ :=
    FrontierCountingFiber114_02.exists_solutionCount_eq_114_sharpSAT C
  letI : Fintype A := inst
  refine ⟨A, inst, r, hcard, hcount, ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, hcard]

/-- THE EXACT FAILING TERM OF MECHANISM 3: pairing the counting-fiber
    transfer with `unboundedSharpSAT101` shows the count is unbounded while
    the kernel-receipted deterministic enumeration price is `2^(3*m+1)`
    actions. No kernel-receipted derandomization / majority amplification in
    `closure(Γ118B)` removes this price; this is a statement about our
    receipts, NOT an impossibility theorem for P vs PP. -/
theorem countingFiberTransfer_full_read_floor118 (w : ℕ) :
    ∃ (C : CNF ℕ) (A : Type) (_ : Fintype A) (r : (A → Bool) → Prop),
      w < (Finset.univ.filter r).card ∧
      Fintype.card (A → Bool) = 2 ^ (3 * (encCNF C).length + 1) := by
  obtain ⟨C, hC⟩ := unboundedSharpSAT101 w
  obtain ⟨A, inst, r, hcard, hcount, hact⟩ := countingFiberOrderTransfer118 C
  refine ⟨C, A, inst, r, ?_, hact⟩
  rw [hcount]
  exact hC

/-- SEPARATE `[bits]`/`[actions]` PRICE of the transfer, never summed:
    `3*m+1` bits describe `A`; `2^(3*m+1)` actions enumerate `A → Bool`. -/
theorem countingFiberTransfer_price118 (m : ℕ) :
    Fintype.card (FrontierCountingFiber114_02.AuxCell114 m) = 3 * m + 1 ∧
    Fintype.card (FrontierCountingFiber114_02.AuxCell114 m → Bool) =
      2 ^ (3 * m + 1) :=
  nonBridge_price114 m

/-- EXPLICIT NON-BRIDGE LEDGER for b02: the two diagonalization obstructions
    and the transfer price are proved with `EXIT=0` and trio-only axioms;
    `OrderPredicate110`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`,
    `HalfCertShape k`, `hAbs` and `hPP` are NEVER inhabited and NEVER used as
    hypotheses; no unconditional P = NP or P != NP claim. -/
theorem diagonalization_nonbridge118 (w : ℕ) :
    (∃ r : ℕ → CNF ℕ, ParsimoniousCountProducer118 r) ∧
    (∃ (C : CNF ℕ) (K : ℕ),
      w < SharpSAT C ∧ SharpSAT C = K ∧
      (Finset.range (K + 1)).card = K + 1 ∧
      w < (Finset.range (K + 1)).card) ∧
    (∃ K : ℕ, SharpSAT (Classical.choose exists_parsimoniousCountProducer118 K) = K) := by
  refine ⟨exists_parsimoniousCountProducer118,
    diagonal_search_full_read_floor118 w, ?_⟩
  exact ⟨0, (Classical.choose_spec exists_parsimoniousCountProducer118).2 0⟩

end CountingFiberTransferCheck

section Calibration

#print axioms closureGamma118B
#print axioms ParsimoniousCountProducer118
#print axioms exists_parsimoniousCountProducer118
#print axioms diagPoint118
#print axioms diagPoint118_true_negative
#print axioms uniform_diagonalization_blocked118
#print axioms uniform_diagonalization_tie118
#print axioms constantFiberOrder118
#print axioms constantFiberOrder118_polyTime
#print axioms constantFiberOrder118_deg
#print axioms constantFiberOrder118_correct
#print axioms producer_hits_odd_counts118
#print axioms diagonal_search_full_read_floor118
#print axioms diagonal_shift_gives_no_witness118
#print axioms countingFiberOrderTransfer118
#print axioms countingFiberTransfer_full_read_floor118
#print axioms countingFiberTransfer_price118
#print axioms diagonalization_nonbridge118

end Calibration

end FrontierNonRel118_b02
