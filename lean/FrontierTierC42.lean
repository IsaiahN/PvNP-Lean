/-
  Tier C (PARALLEL ROOM 1/3 — Arora–Barak Lemma 17.7, nontrivial direction
  `PP = P ⇒ #P = FP`). MODE: grounded. User word: "proceed and use as many
  rooms as needed to multithread or parallelize."

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC up to
  `FrontierTierC41` + TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma42`, witnessed by `closureGamma42`. No `hAbs` or
  `MissingSharpCountToPNeNP40` hypothesis is introduced or inhabited.

  SINGLE QUESTION: Over cslib's `PP`, `SharpP`, `GapP`, `ComputableInPolyTime`
  definitions, prove the nontrivial direction of Arora–Barak Lemma 17.7
  (PDF p.345 of `Computational complexity_ a modern approach.pdf`):
  `PP = P → #P = FP`, in cslib's exact encoding-indexed class-equality form.

  VERDICT: DISCHARGED (kernel-checked, constructive). The proof uses cslib's
  existing `GapP`/`PP` closure machinery: `setOf_le_mem_PP` puts the threshold
  language `{(a,k) | k ≤ f a}` in `PP (encProd enc encNat)` for every
  `f ∈ SharpP enc`; the encoding-uniform hypothesis `PEqPP42` turns it into a
  Boolean polynomial-time decider `D`; and a deterministic polynomial-time
  binary search (`searchStep`, `ComputableInPolyTime.iterateWith_spec`,
  `BinarySearch.fst_iterate_step`) recovers `f a` bit by bit in `FP enc`.
  This is the formal version of the textbook's `M_N + M` majority test
  `N + #M(x) ≥ 2^m`: `setOf_le_mem_PP` is cslib's `GapP`-closure receipt for
  that test, with `N` supplied by the query rather than hardcoded per input.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: the `PP = P` hypothesis is
  taken in the same encoding-uniform form as `PEqNP40` in `FrontierTierC40`
  (`∀ {β} (encβ), PP encβ = P encβ`), so that it applies at the pair encoding
  `encProd enc encNat` where the threshold language lives. The strictly
  pointwise single-encoding statement `∀ enc, PP enc = P enc → SharpP enc = FP enc`
  is BOOKED as `PointwisePPToSharpP42` and NOT claimed: the constructive search
  requires the collapse at `encProd enc encNat`, not merely at `enc`. No
  refusal is re-widened, no sliderule moved. Monty-Hall fractional coverage
  ([B]) is search only, not a proof obligation. Two independent moves ([C]):
  (1) import the existing `GapP`/`PP` threshold receipt; (2) build the missing
  binary-search-to-FP bridge named `BinarySearchUnderPP42`. Closure is a formal
  condition per room ([D]); the unclosed universe outside `closure(Γ)` is not
  asserted. NO `native_decide`, NO `sorry`/`admit`/`axiom`, NO unconditional
  P=NP/P!=NP claim, NO other file edited.
-/
import FrontierTierC41
import CslibFrontier.Computability.Complexity.Classes.Oracle.PP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace FrontierTierC

namespace TierC42

open FrontierTierC.TierC40
open FrontierTierC.TierC41
open Cslib.Complexity
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC41`, Tier B CLOSED at `3a4d9136`, and the pinned
    cslib-frontier revision. Declared as a formal condition per room; the
    universe outside it is unclosed. -/
def ClosureGamma42 : Prop :=
  TierC41.ClosureGamma41

/-- WITNESS OF `ClosureGamma42`: no hypothesis, no added axiom. -/
theorem closureGamma42 : ClosureGamma42 :=
  TierC41.closureGamma41

end ClosureDeclaration

section ClassEqualityStatements

variable {α : Type}

/-- `FP enc` in cslib's exact effect terms: natural-valued functions with
    binary (`encNat`) output computable in polynomial time on `enc`-encoded
    instances. -/
def FP (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ComputableInPolyTime f enc encNat}

/-- `PP = P` uniformly over encodings, in cslib's exact class-equality form
    (the same convention as `PEqNP40` in `FrontierTierC40`). -/
def PEqPP42 : Prop :=
  ∀ {β : Type} (encβ : β ↪ List Bool), PP encβ = P encβ

/-- `#P = FP` uniformly over encodings, in cslib's exact class-equality form:
    reverse inclusion is `mem_SharpP_of_polyTime`, forward inclusion is the
    binary-search theorem below. -/
def SharpPEqFP42 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), SharpP enc = FP enc

/-- REFUSAL BOOKED ([A]), NOT CLAIMED: the strictly pointwise single-encoding
    implication with only `PP enc = P enc` as hypothesis. The threshold
    language of the binary search lives at `encProd enc encNat`; the uniform
    hypothesis `PEqPP42` is exactly what makes that decider available. -/
def PointwisePPToSharpP42 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), PP enc = P enc → SharpP enc = FP enc

end ClassEqualityStatements

section BinarySearchUnderPP42

variable {α : Type} (enc : α ↪ List Bool)

/-- THE NAMED MISSING BRIDGE (tierc_44 inventory §7, B2): a deterministic
    binary search over a polynomial-time threshold decider recovers any
    `#P` function in `FP` at the same instance encoding. -/
def BinarySearchUnderPP42 : Prop :=
  ∀ {f : α → ℕ}, f ∈ SharpP enc →
    ({x : α × ℕ | x.2 ≤ f x.1} ∈ P (encProd enc encNat) →
      ComputableInPolyTime f enc encNat)

/-- One deterministic binary-search round, driven by a Boolean threshold
    decider `D (a, k) = true ↔ k ≤ f a`. On state `(lo, j)` with `j > 0`, it
    tests `lo + 2 ^ (j - 1) ≤ f a` and halves the interval. -/
def searchStep (D : α × ℕ → Bool) (a : α) (s : ℕ × ℕ) : ℕ × ℕ :=
  if decide (s.2 ≤ 0) then s
  else
    let j := s.2 - 1
    let k := s.1 + 2 ^ j
    if D (a, k) then (k, j) else (s.1, j)

/-- `searchStep` agrees exactly with cslib's pure `BinarySearch.step` when the
    Boolean oracle answers the threshold question. -/
theorem searchStep_eq_binaryStep {D : α × ℕ → Bool} {f : α → ℕ}
    (hD : ∀ a k, D (a, k) = true ↔ k ≤ f a) (a : α) :
    searchStep D a = BinarySearch.step (f a) := by
  funext s
  by_cases h0 : s.2 = 0
  · simp [searchStep, BinarySearch.step, h0]
  · have h0le : ¬ s.2 ≤ 0 := by omega
    by_cases hle : s.1 + 2 ^ (s.2 - 1) ≤ f a
    · have hDtrue : D (a, s.1 + 2 ^ (s.2 - 1)) = true := (hD a _).2 hle
      simp [searchStep, BinarySearch.step, h0, h0le, hDtrue, hle]
    · have hDfalse : D (a, s.1 + 2 ^ (s.2 - 1)) = false :=
        Bool.eq_false_iff.mpr (fun ht => hle ((hD a _).1 ht))
      simp [searchStep, BinarySearch.step, h0, h0le, hDfalse, hle]

/-- DISCHARGED BRIDGE: cslib's `setOf_le_mem_PP` (built from `GapP` closure and
    `mem_PP_iff_exists_GapP`) supplies the majority/threshold language; a
    polynomial-time decider for it yields `f ∈ FP enc` by binary search. -/
theorem sharpP_mem_FP_of_threshold_mem_P {f : α → ℕ} (hf : f ∈ SharpP enc)
    (hTh : {x : α × ℕ | x.2 ≤ f x.1} ∈ P (encProd enc encNat)) :
    ComputableInPolyTime f enc encNat := by
  classical
  obtain ⟨D, hDpt, hDcorrect⟩ := mem_P.mp hTh
  have hD : ∀ a k, D (a, k) = true ↔ k ≤ f a := fun a k => (hDcorrect (a, k)).symm
  obtain ⟨r, hr⟩ := SharpP.exists_le_two_pow hf
  let N : α → ℕ := fun a => r.eval (enc a).length + 1
  let S : (ℕ × ℕ) ↪ List Bool := encProd encNat encUnary
  let jm1 : α × (ℕ × ℕ) → ℕ := fun p => p.2.2 - 1
  let kfun : α × (ℕ × ℕ) → ℕ := fun p => p.2.1 + 2 ^ (p.2.2 - 1)
  let size : α → ℕ := fun a => (r.eval (enc a).length + 1) * 4 + 2
  have hrUnary : ComputableInPolyTime (fun a : α => r.eval (enc a).length)
      enc encUnary := by fun_prop
  have hN : ComputableInPolyTime N enc encUnary :=
    ComputableInPolyTime.unary_add' hrUnary (ComputableInPolyTime.const 1)
  have hp_snd : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2)
      (encProd enc S) S :=
    ComputableInPolyTime.snd enc S
  have hp_j : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.2)
      (encProd enc S) encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp hp_snd
  have hp_lo : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.1)
      (encProd enc S) encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp hp_snd
  have hp_a : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.1)
      (encProd enc S) enc :=
    ComputableInPolyTime.fst enc S
  have hj0 : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => decide (p.2.2 ≤ 0))
      (encProd enc S) encBool :=
    ComputableInPolyTime.unary_le' hp_j (ComputableInPolyTime.const 0)
  have hjm1 : ComputableInPolyTime jm1 (encProd enc S) encUnary :=
    ComputableInPolyTime.unary_sub' hp_j (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => 2 ^ (p.2.2 - 1))
      (encProd enc S) encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.binary_two_pow.comp hjm1
  have hk : ComputableInPolyTime kfun (encProd enc S) encNat :=
    ComputableInPolyTime.binary_add' hp_lo hpow
  have hMk : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => (p.1, kfun p))
      (encProd enc S) (encProd enc encNat) :=
    hp_a.prod hk
  have hDquery : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => D (p.1, kfun p))
      (encProd enc S) encBool :=
    hDpt.comp hMk
  have hstay : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2) (encProd enc S) S :=
    hp_snd
  have hup : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => (kfun p, jm1 p))
      (encProd enc S) S :=
    hk.prod hjm1
  have hdown : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => (p.2.1, jm1 p))
      (encProd enc S) S :=
    hp_lo.prod hjm1
  have hstep : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => searchStep D p.1 p.2) (encProd enc S) S := by
    change ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) =>
        if decide (p.2.2 ≤ 0) then p.2
        else if D (p.1, p.2.1 + 2 ^ (p.2.2 - 1)) then
          (p.2.1 + 2 ^ (p.2.2 - 1), p.2.2 - 1)
        else (p.2.1, p.2.2 - 1))
      (encProd enc S) S
    exact hj0.ite' hstay (hDquery.ite' hup hdown)
  have hinit : ComputableInPolyTime (fun a : α => (0, N a)) enc S :=
    (ComputableInPolyTime.const 0).prod hN
  have hrPoly : PolyBounded (fun a => (enc a).length)
      (fun a => r.eval (enc a).length) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval r)
      (PolyBounded.self : PolyBounded (fun a => (enc a).length) (fun a => (enc a).length))
  have hsize : PolyBounded (fun a => (enc a).length) size := by
    dsimp only [size]
    exact (((hrPoly.add (PolyBounded.const 1)).mul (PolyBounded.const 4)).add
      (PolyBounded.const 2))
  let Inv : α → ℕ → ℕ × ℕ → Prop := fun a i s =>
    s.2 = N a - i ∧ s.1 ≤ f a ∧ f a < s.1 + 2 ^ s.2
  have hbase : ∀ a, Inv a 0 (0, N a) := by
    intro a
    refine ⟨by simp [N], Nat.zero_le _, ?_⟩
    simpa only [N, Nat.zero_add] using
      (hr a).trans_lt (Nat.pow_lt_pow_right (by norm_num : (1 : ℕ) < 2)
        (Nat.lt_succ_self _))
  have hpreserve : ∀ a i s, i < N a → Inv a i s →
      Inv a (i + 1) (searchStep D a s) := by
    intro a i s hi hInv
    obtain ⟨hs2, hlo, hhi⟩ := hInv
    have hs2pos : 0 < s.2 := by omega
    have hs2ne : s.2 ≠ 0 := by omega
    have hstep_s : searchStep D a s =
        (if D (a, s.1 + 2 ^ (s.2 - 1)) then
          (s.1 + 2 ^ (s.2 - 1), s.2 - 1)
        else (s.1, s.2 - 1)) := by
      simp [searchStep, hs2ne]
    have hpow_two : 2 ^ s.2 = 2 ^ (s.2 - 1) + 2 ^ (s.2 - 1) := by
      have hs2succ : s.2 = (s.2 - 1) + 1 := by omega
      conv_lhs => rw [hs2succ, pow_succ]
      omega
    dsimp only [Inv]
    by_cases hle : s.1 + 2 ^ (s.2 - 1) ≤ f a
    · have hDtrue : D (a, s.1 + 2 ^ (s.2 - 1)) = true := (hD a _).2 hle
      rw [hstep_s]
      simp only [hDtrue, ↓reduceIte]
      refine ⟨?_, hle, ?_⟩
      · omega
      · rw [hpow_two] at hhi
        omega
    · have hDfalse : D (a, s.1 + 2 ^ (s.2 - 1)) = false :=
        Bool.eq_false_iff.mpr (fun ht => hle ((hD a _).1 ht))
      rw [hstep_s]
      simp only [hDfalse, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, hlo, ?_⟩
      · omega
      · omega
  have hbound : ∀ a i s, i ≤ N a → Inv a i s → (S s).length ≤ size a := by
    intro a i s hi hInv
    obtain ⟨hs2, hlo, _⟩ := hInv
    simp only [N] at hs2
    have hs1size : (encNat s.1).length ≤ r.eval (enc a).length + 1 := by
      rw [length_encNat_eq_size]
      apply Nat.size_le.mpr
      have hltR : f a < 2 ^ (r.eval (enc a).length + 1) :=
        (hr a).trans_lt (Nat.pow_lt_pow_right (by norm_num : (1 : ℕ) < 2)
          (Nat.lt_succ_self _))
      exact lt_of_le_of_lt hlo hltR
    have hs2le : s.2 ≤ r.eval (enc a).length + 1 := by omega
    simp only [S, size]
    rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hiter : ComputableInPolyTime
      (fun a : α => (searchStep D a)^[N a] (0, N a)) enc S := by
    have h := ComputableInPolyTime.iterateWith_spec
      (encIn := enc) (encState := S)
      (π := α) (encPar := enc) (par := id)
      (count := N) (init := fun a : α => (0, N a)) (step := searchStep D)
      (ComputableInPolyTime.id' : ComputableInPolyTime (fun a : α => a) enc enc)
      hN hinit hstep Inv hbase hpreserve (size := size) hsize hbound
    simpa only [Function.comp_def, id_eq] using h.1
  have hloop : ComputableInPolyTime
      (fun a : α => ((searchStep D a)^[N a] (0, N a)).1) enc encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp hiter
  have hfinal : ∀ a, ((searchStep D a)^[N a] (0, N a)).1 = f a := by
    intro a
    have hstep_eq : searchStep D a = BinarySearch.step (f a) :=
      searchStep_eq_binaryStep hD a
    rw [hstep_eq]
    exact BinarySearch.fst_iterate_step (F := f a) (N := N a)
      ((hr a).trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  exact hloop.of_enc_eq (fun a => by rw [hfinal a])

/-- COROLLARY (the named bridge discharged): `setOf_le_mem_PP` supplies the
    threshold language in `PP (encProd enc encNat)`; under `P` at that encoding,
    `sharpP_mem_FP_of_threshold_mem_P` gives the FP algorithm. -/
theorem binarySearchUnderPP42_holds : BinarySearchUnderPP42 enc := by
  intro f hf hTh
  exact sharpP_mem_FP_of_threshold_mem_P enc hf hTh

/-- THE MAIN THEOREM (pair-encoding form): `PP = P` at the pair encoding
    `encProd enc encNat` collapses `#P enc` to `FP enc`. -/
theorem pp_eq_p_pair_imp_sharpP_eq_FP42
    (hPair : PP (encProd enc encNat) = P (encProd enc encNat)) :
    SharpP enc = FP enc := by
  apply Set.Subset.antisymm
  · intro f hf
    have hTh : {x : α × ℕ | x.2 ≤ f x.1} ∈ P (encProd enc encNat) := by
      rw [← hPair]
      exact setOf_le_mem_PP hf
    exact sharpP_mem_FP_of_threshold_mem_P enc hf hTh
  · intro f hf
    exact mem_SharpP_of_polyTime hf

/-- ARORA–BARAK LEMMA 17.7, NONTRIVIAL DIRECTION (`PP = P ⇒ #P = FP`), in
    cslib's exact encoding-uniform class-equality form. -/
theorem pp_eq_p_imp_sharpP_eq_FP42 (hPP : PEqPP42) : SharpPEqFP42 := by
  intro α enc
  exact pp_eq_p_pair_imp_sharpP_eq_FP42 enc (hPP (encProd enc encNat))

/-- POINTWISE-IN-`enc` COROLLARY under the uniform hypothesis: for every
    encoding `enc`, `PP = P → SharpP enc = FP enc`. -/
theorem pp_eq_p_imp_sharpP_eq_FP_enc42 (hPP : PEqPP42) {α : Type}
    (enc : α ↪ List Bool) : SharpP enc = FP enc :=
  pp_eq_p_imp_sharpP_eq_FP42 hPP enc

end BinarySearchUnderPP42

section Calibration

#print axioms closureGamma42
#print axioms searchStep_eq_binaryStep
#print axioms sharpP_mem_FP_of_threshold_mem_P
#print axioms binarySearchUnderPP42_holds
#print axioms pp_eq_p_pair_imp_sharpP_eq_FP42
#print axioms pp_eq_p_imp_sharpP_eq_FP42
#print axioms pp_eq_p_imp_sharpP_eq_FP_enc42

end Calibration

end TierC42

end FrontierTierC
