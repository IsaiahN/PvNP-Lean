/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC31 - attempt TierC30Sharp G:
  genuine #P-hardness of the satCircuit exhibit relative to the faithful
  class for the satCircuit exhibit (Valiant #P-completeness + #P not in FP,
  external and un-inhabited here; minimal remaining step is exactly the
  joint TierC30Joint G), Tier C last residue.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  TierC31Sharp G := not G satCircuit (proved iff to TierC30Sharp G),
  plus the identification/joint packages TierC31ID G / TierC31Joint G
  (proved iff to their TierC30 counterparts, never inhabited here).
  Everything else is discharged, including genuinely new in-file
  discharges at this loop, not a bare relabel.

  WHY THE FIELD STAYS OPEN (same as TierC15-TierC30): genuine #P-hardness
  packages (1) monotone-#3SAT is #P-complete (Valiant, cited via Mint56
  CnfCountingReductionChain) and (2) #P-complete not in FP, i.e. exactly
  not G satCircuit for genuine FP G. Neither is in-file mathematics.

  WHAT IS NEW IN THIS LOOP:
  0. EXACT LEVEL n=12: triples summing to 12 are (0,1,11),(0,2,10),
     (0,3,9),(0,4,8),(0,5,7),(1,2,9),(1,3,8),(1,4,7),(1,5,6),(2,3,7),
     (2,4,6),(3,4,5), so satCircuit 12 = 1376 (accProb 12 = 43/128),
     plus the strictly increasing chain 252<463<798<1376 at levels 9-12.
  1. EXACT REJECTED COUNT AT LEVEL 12: complement count 2720
     (4096 - 1376); complement-probability law, double-complement
     involution, and both-sides non-vacuity replayed from TierC30.
  WHAT IS DISCHARGED HERE (uniform relabel of TierC30): the cited chain
  as written (identity witness, vacuous calibration retained), hardness
  witness (sharp -> tied hardness -> circuit-count hardness -> trichotomy),
  honesty wiring, joint separation shape, three-way factorization,
  reflection iff (1<=K), calibration at the empty class, refutation of
  the Mint56 absolute exact-arm field at the exhibit.
  THE ONE NAMED SUB-FIELD: TierC31Sharp G := not G satCircuit. External,
  never inhabited here. No P=NP/P!=NP claim. No FrontierB3bMint file edited.
-/

import FrontierTierC30

namespace FrontierTierC

namespace TierC31

open FrontierTierC.TierC30
open FrontierTierC.TierC29
open FrontierTierC.TierC28
open FrontierTierC.TierC27
open FrontierTierC.TierC15
open FrontierTierC.TierC13
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section HardnessWitness

/-- THE ONE NAMED SUB-FIELD (never inhabited here): genuine #P-hardness
    of the candidate family relative to the external genuine-FP class
    `G` — `G` does not compute `satCircuit`. External mathematics
    (monotone-#3SAT counting is #P-complete; #P-complete families do not
    lie in FP); relabeled from TierC31/TierC30/TierC29/TierC28/TierC23/
    TierC22/TierC21/TierC20/TierC19/TierC17/TierC15. -/
def TierC31Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC31ID`. -/
def TierC31ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC30ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step:
    the joint `TierC30Joint G` itself (see `joint31_iff_joint30`). -/
def TierC31Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC30Joint G

/-- RELABEL IS EXACT: the TierC31 field is the TierC30 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp31_iff_sharp30 (G : (Nat → ℝ) → Prop) :
    TierC31Sharp G ↔ TierC30Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC30 package. -/
theorem id31_iff_id30 (G : (Nat → ℝ) → Prop) :
    TierC31ID G ↔ TierC30ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC30 counterpart). -/
theorem joint31_iff_joint30 (G : (Nat → ℝ) → Prop) :
    TierC31Joint G ↔ TierC30Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC31CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC31ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC30ID G ∧ TierC31CompletenessField ∧ TierC30Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint31_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC31Joint G) : TierC31ThreeWay G :=
  ⟨hJoint.1, TierC30.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay31_imp_joint (G : (Nat → ℝ) → Prop)
    (hThree : TierC31ThreeWay G) : TierC31Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint31_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC31Joint G ↔ TierC31ThreeWay G :=
  ⟨joint31_imp_threeWay G, threeWay31_imp_joint G⟩

end Decomp

section ExactLevel12

/-- The 12 explicit clause disjunctions at level 12, as a Prop: the triples
    of distinct coordinates summing to `12`. -/
def clausesProp12 (x : Cube 12) : Prop :=
  (x 0 = true ∨ x 1 = true ∨ x 11 = true) ∧
  (x 0 = true ∨ x 2 = true ∨ x 10 = true) ∧
  (x 0 = true ∨ x 3 = true ∨ x 9 = true) ∧
  (x 0 = true ∨ x 4 = true ∨ x 8 = true) ∧
  (x 0 = true ∨ x 5 = true ∨ x 7 = true) ∧
  (x 1 = true ∨ x 2 = true ∨ x 9 = true) ∧
  (x 1 = true ∨ x 3 = true ∨ x 8 = true) ∧
  (x 1 = true ∨ x 4 = true ∨ x 7 = true) ∧
  (x 1 = true ∨ x 5 = true ∨ x 6 = true) ∧
  (x 2 = true ∨ x 3 = true ∨ x 7 = true) ∧
  (x 2 = true ∨ x 4 = true ∨ x 6 = true) ∧
  (x 3 = true ∨ x 4 = true ∨ x 5 = true)

/-- The Boolean form of the explicit 12-clause conjunction (computable,
    unlike the `∀`-form's kernel cost). -/
def clausesPred12 (x : Cube 12) : Bool :=
  (x 0 || x 1 || x 11) && (x 0 || x 2 || x 10) && (x 0 || x 3 || x 9) &&
  (x 0 || x 4 || x 8) && (x 0 || x 5 || x 7) && (x 1 || x 2 || x 9) &&
  (x 1 || x 3 || x 8) && (x 1 || x 4 || x 7) && (x 1 || x 5 || x 6) &&
  (x 2 || x 3 || x 7) && (x 2 || x 4 || x 6) && (x 3 || x 4 || x 5)

/-- The Bool predicate is true exactly when the explicit Prop holds. -/
theorem clausesPred12_eq_true_iff (x : Cube 12) :
    clausesPred12 x = true ↔ clausesProp12 x := by
  simp only [clausesPred12, clausesProp12, Bool.and_eq_true, Bool.or_eq_true,
    and_assoc, or_assoc]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- The `∀`-form of `satPred 12` is exactly the explicit 12-clause
    conjunction. The reverse direction splits the bounded values into
    the 24 concrete cases (12 ordered triples, 12 arithmetic
    contradictions); each closing step is small. -/
theorem satPred_twelve_iff (x : Cube 12) :
    (∀ i j k : Fin 12, i.val < j.val → j.val < k.val →
      i.val + j.val + k.val = 12 →
      (x i = true ∨ x j = true ∨ x k = true)) ↔ clausesProp12 x := by
  constructor
  · intro h
    unfold clausesProp12
    refine ⟨h 0 1 11 ?_ ?_ ?_, h 0 2 10 ?_ ?_ ?_, h 0 3 9 ?_ ?_ ?_,
      h 0 4 8 ?_ ?_ ?_, h 0 5 7 ?_ ?_ ?_, h 1 2 9 ?_ ?_ ?_,
      h 1 3 8 ?_ ?_ ?_, h 1 4 7 ?_ ?_ ?_, h 1 5 6 ?_ ?_ ?_,
      h 2 3 7 ?_ ?_ ?_, h 2 4 6 ?_ ?_ ?_, h 3 4 5 ?_ ?_ ?_⟩ <;> decide
  · intro h i j k hij hjk hsum
    unfold clausesProp12 at h
    have hkl := k.isLt
    have hi : i.val ≤ 3 := by omega
    have hj : j.val ≤ 5 := by omega
    interval_cases hI : i.val <;> interval_cases hJ : j.val <;>
      (have hkval : k.val = 12 - i.val - j.val := by omega
       (first
        | (exfalso; omega)
        | (rw [show x i = x ⟨i.val, i.isLt⟩ from congrArg x rfl,
              show x j = x ⟨j.val, j.isLt⟩ from congrArg x rfl,
              show x k = x ⟨k.val, k.isLt⟩ from congrArg x rfl]
           simp only [hI, hJ, hkval]
           (first
            | exact h.1
            | exact h.2.1
            | exact h.2.2.1
            | exact h.2.2.2.1
            | exact h.2.2.2.2.1
            | exact h.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.2.2.2.2.1
            | exact h.2.2.2.2.2.2.2.2.2.2.2))))

/-- Pointwise, `satPred 12` is the explicit-clause predicate. -/
theorem satPred_twelve_eq (x : Cube 12) : satPred 12 x = clausesPred12 x := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    rw [clausesPred12_eq_true_iff]
    apply Iff.mp (satPred_twelve_iff x)
    simpa [satPred] using h
  · intro h
    simpa [satPred] using
      Iff.mpr (satPred_twelve_iff x) (Iff.mp (clausesPred12_eq_true_iff x) h)
def cubeSplitEquiv (n : Nat) : (Fin (n + 1) → Bool) ≃ (Bool × (Fin n → Bool)) where
  toFun := fun x => (x 0, Fin.tail x)
  invFun := fun p => Fin.cons p.1 p.2
  left_inv := fun x => Fin.cons_self_tail x
  right_inv := fun p => by
    obtain ⟨b, y⟩ := p
    simp [Fin.cons_zero, Fin.tail_cons]

/-- Fiber split of the brute-force count along the first coordinate:
    no kernel enumeration of the big cube is needed, only the general
    `Fintype.sum_equiv` reindexing and a product sum. -/
theorem bruteAccept_split (n : Nat) (C : Cube (n + 1) → Bool) :
    bruteAccept C =
      bruteAccept (fun y => C (Fin.cons false y)) +
        bruteAccept (fun y => C (Fin.cons true y)) := by
  unfold bruteAccept
  rw [Fintype.sum_equiv (cubeSplitEquiv n) (fun x => if C x then 1 else 0)
    (fun p => if C (Fin.cons p.1 p.2) then 1 else 0)]
  · rw [Fintype.sum_prod_type]
    rw [show (Finset.univ : Finset Bool) = {false, true} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  · intro x
    show (if C x then 1 else 0) = (if C (Fin.cons (x 0) (Fin.tail x)) then 1 else 0)
    rw [Fin.cons_self_tail]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- The recursive count: peel one coordinate at a time until cube 0.
    Its kernel evaluation does only single-point checks, never the big
    cube enumeration (which hits the recursion limit even for
    `Fintype.card (Cube 12) = 4096` by `decide`). -/
def countDown : (n : Nat) → (Cube n → Bool) → Nat
  | 0, C => bruteAccept C
  | n + 1, C => countDown n (fun y => C (Fin.cons false y)) +
                  countDown n (fun y => C (Fin.cons true y))

/-- The fiber-split count agrees with the brute-force count at every level. -/
theorem bruteAccept_eq_countDown : ∀ (n : Nat) (C : Cube n → Bool),
    bruteAccept C = countDown n C := by
  intro n
  induction n with
  | zero => intro C; rfl
  | succ k ih =>
    intro C
    rw [bruteAccept_split k C]
    show bruteAccept (fun y => C (Fin.cons false y)) +
        bruteAccept (fun y => C (Fin.cons true y)) =
      countDown k (fun y => C (Fin.cons false y)) +
        countDown k (fun y => C (Fin.cons true y))
    rw [ih, ih]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- NEW DISCHARGE AT TIER31: the explicit-clause count at level 12 is
    `1376` of the `4096` cube points, via the fiber-split recursion
    (`countDown` on the cheap literal predicate). -/
theorem bruteAccept_clausesPred_twelve31 : bruteAccept (clausesPred12) = 1376 := by
  rw [bruteAccept_eq_countDown 12 (clausesPred12)]
  decide

/-- Hence `bruteAccept (satPred 12) = 1376` (transfer by pointwise
    equality). -/
theorem bruteAccept_satPred_twelve31 : bruteAccept (satPred 12) = 1376 := by
  have hsum : bruteAccept (clausesPred12) = 1376 := bruteAccept_clausesPred_twelve31
  rw [← hsum]
  unfold bruteAccept
  apply Finset.sum_congr rfl
  intro x _
  rw [satPred_twelve_eq x]

/-- Hence `satCircuit 12 = 1376`. -/
theorem satCircuit_twelve31 : satCircuit 12 = 1376 := by
  show ((bruteAccept (satPred 12) : ℕ) : ℝ) = 1376
  rw [bruteAccept_satPred_twelve31]
  norm_num

/-- … and the exact normalized value at level 11 (re-derived): `accProb 11 = 399/1024`. -/
theorem accProb_sat_eleven31 :
    FrontierB3bMint.Mint56.accProb 11 (satPred 11) = 399 / 1024 :=
  TierC30.accProb_sat_eleven30

/-- … and at level 12: `accProb 12 = 1376/4096 = 43/128`. -/
theorem accProb_sat_twelve31 :
    FrontierB3bMint.Mint56.accProb 12 (satPred 12) = 43 / 128 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_twelve31]
  norm_num

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- NEW DISCHARGE AT TIER31: exact rejected count at level 12 — the
    complement count is `4096 - 1376 = 2720`, via the fiber-split
    recursion on the explicit clauses. -/
theorem bruteAccept_rejected_clausesPred_twelve31 :
    bruteAccept (fun x => !(clausesPred12 x)) = 2720 := by
  rw [bruteAccept_eq_countDown 12 (fun x => !(clausesPred12 x))]
  decide

theorem bruteAccept_rejected_twelve31 :
    bruteAccept (fun x => !satPred 12 x) = 2720 := by
  have hsum : bruteAccept (fun x => !(clausesPred12 x)) = 2720 :=
    bruteAccept_rejected_clausesPred_twelve31
  rw [← hsum]
  unfold bruteAccept
  apply Finset.sum_congr rfl
  intro x _
  simp only [satPred_twelve_eq]

/-- The exact small-level chain is strictly increasing through level 12. -/
theorem satCircuit_chain_increasing31 :
    satCircuit 9 < satCircuit 10 ∧ satCircuit 10 < satCircuit 11 ∧
      satCircuit 11 < satCircuit 12 := by
  rw [satCircuit_nine28, satCircuit_ten29, TierC30.satCircuit_eleven30, satCircuit_twelve31]
  norm_num

end ExactLevel12

section Complement

/-- Complement counting replayed (TierC30 `TierC30.bruteAccept_complement28`):
    accepted and rejected assignments partition the cube. -/
theorem bruteAccept_complement31 (n : Nat) :
    bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n :=
  TierC30.bruteAccept_complement28 n

/-- The complement mass in ℝ replayed (TierC30 `TierC30.satCircuit_complement28`). -/
theorem satCircuit_complement31 (n : Nat) :
    ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ) = (2 : ℝ) ^ n - satCircuit n :=
  TierC30.satCircuit_complement28 n

/-- For `n ≥ 3` the rejected set is nonempty replayed (TierC30
    `TierC30.complement_pos28`): the candidate is non-vacuous on both sides. -/
theorem complement_pos31 {n : Nat} (hn : 3 ≤ n) :
    0 < bruteAccept (fun x => !satPred n x) :=
  TierC30.complement_pos28 hn

/-- The accepted set is likewise nonempty replayed (TierC30 `TierC30.accept_pos28`). -/
theorem accept_pos31 (n : Nat) : 0 < bruteAccept (satPred n) :=
  TierC30.accept_pos28 n

/-- The candidate is not the full-cube function replayed (TierC30
    `TierC30.satCircuit_ne_fullCube28`). -/
theorem satCircuit_ne_fullCube31 :
    satCircuit ≠ fun n => (2 : ℝ) ^ n :=
  TierC30.satCircuit_ne_fullCube28

/-- Exact rejected counts at levels 5 and 6 replayed (TierC30). -/
theorem bruteAccept_rejected_five31 :
    bruteAccept (fun x => !satPred 5 x) = 7 :=
  TierC30.bruteAccept_rejected_five28

theorem bruteAccept_rejected_six31 :
    bruteAccept (fun x => !satPred 6 x) = 19 :=
  TierC30.bruteAccept_rejected_six28

/-- Exact rejected counts at levels 7 and 8 replayed (TierC30). -/
theorem bruteAccept_rejected_seven31 :
    bruteAccept (fun x => !satPred 7 x) = 46 :=
  TierC30.bruteAccept_rejected_seven29

theorem bruteAccept_rejected_eight31 :
    bruteAccept (fun x => !satPred 8 x) = 107 :=
  TierC30.bruteAccept_rejected_eight29

/-- Exact rejected count at level 9 replayed (TierC30). -/
theorem bruteAccept_rejected_nine31 :
    bruteAccept (fun x => !satPred 9 x) = 260 :=
  TierC30.bruteAccept_rejected_nine29

/-- Exact rejected count at level 10 replayed (TierC30). -/
theorem bruteAccept_rejected_ten31 :
    bruteAccept (fun x => !satPred 10 x) = 561 :=
  TierC30.bruteAccept_rejected_ten30

/-- Exact rejected count at level 11 replayed (TierC30). -/
theorem bruteAccept_rejected_eleven31 :
    bruteAccept (fun x => !satPred 11 x) = 1250 :=
  TierC30.bruteAccept_rejected_eleven30

/-- The complement-probability law replayed (TierC30
    `TierC30.accProb_complement_add28`). -/
theorem accProb_complement_add31 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      + FrontierB3bMint.Mint56.accProb n (satPred n) = 1 :=
  TierC30.accProb_complement_add28 n

/-- Corollary replayed (TierC30 `TierC30.accProb_rejected28`). -/
theorem accProb_rejected31 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      = 1 - FrontierB3bMint.Mint56.accProb n (satPred n) :=
  TierC30.accProb_rejected28 n

/-- Double complement is the identity replayed (TierC30
    `TierC30.bruteAccept_double_complement28`). -/
theorem bruteAccept_double_complement31 (n : Nat) :
    bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n) :=
  TierC30.bruteAccept_double_complement28 n

end Complement

section AntiMonotone

/-- The rejected set is downward-closed replayed (TierC30
    `TierC30.satPred_false_mono28`). -/
theorem satPred_false_mono31 {n : Nat} {x y : Cube n}
    (hxy : ∀ i, x i = true → y i = true) (hy : satPred n y = false) :
    satPred n x = false :=
  TierC30.satPred_false_mono28 hxy hy

/-- The all-false assignment is the bottom of the downward-closed
    rejected family replayed (TierC30 `TierC30.satPred_allFalse28`). -/
theorem satPred_allFalse31 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false :=
  TierC30.satPred_allFalse28 hn

end AntiMonotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC30 `TierC30.sharp28_imp_neq`, replayed): non-membership is
    presentation-independent. -/
theorem sharp31_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC31Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC30.sharp28_imp_neq G hSharp est hEst

/-- SUBCLASS HEREDITY (TierC30 `TierC30.sharp28_imp_subclass`, replayed):
    sharpness is downward hereditary. -/
theorem sharp31_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC31Sharp G) :
    TierC31Sharp G' :=
  TierC30.sharp28_imp_subclass G G' hsub hSharp

/-- HEREDITY IS EXACT (TierC30 `TierC30.sharp28_iff_all_subclasses`, replayed). -/
theorem sharp31_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC31Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC31Sharp G' :=
  TierC30.sharp28_iff_all_subclasses G

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC30):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC31Sharp G`. -/
theorem cnfChain_inhabited31 : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC30.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC31 field)
    gives tied hardness of the candidate. -/
theorem sharp31_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC31Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC30.sharp28_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp31_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC31Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC30.sharp28_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp31_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC31Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC30.sharp28_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat31 (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC31Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC30.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat31 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC31Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC30.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC30): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp31_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC31Sharp G :=
  TierC30.tiedHardness_imp_sharp28_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp31_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC31Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC30.sharp28_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest31 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC30.runtimeHonest28 G

/-- HONESTY from the identification: `TierC31ID G` forces binary-runtime
    adequacy (TierC30 `TierC30.id28_imp_adequate`). -/
theorem id31_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC31ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC30.id28_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id31_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC31ID G) :
    G TierC4.admCircuit :=
  TierC30.id28_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id31_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC31ID G) :
    G TierC12.expEst :=
  TierC30.id28_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest31 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC30.bitProgClass_honest28

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC31Sharp G`. -/
theorem satCircuit_bitLenPoly31 : TierC4.BitLenPoly satCircuit :=
  TierC30.satCircuit_bitLenPoly28

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le31 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC30.satCircuit_bitLen_le28 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat31 (G : (Nat → ℝ) → Prop) (hJoint : TierC31Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC30.joint_separation_sat28 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. The minimal remaining step is exactly `TierC30Joint G`. -/
theorem joint_trichotomy_sat31 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC30Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC30.joint_trichotomy_sat28 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp31_imp_neq`). -/
theorem joint_imp_neq31 (G : (Nat → ℝ) → Prop) (hJoint : TierC31Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp31_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`. -/
theorem joint_imp_subclass_sharp31 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC31Joint G) :
    TierC31Sharp G' :=
  sharp31_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC30, replayed). -/
theorem sharp31_empty : TierC31Sharp TierC5.PEmpty :=
  TierC30.sharp28_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC30, replayed). -/
theorem tiedHardness_empty31_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC30.tiedHardness_empty28_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id31_empty : ¬ TierC31ID TierC5.PEmpty :=
  TierC30.not_id28_empty

theorem not_joint31_empty : ¬ TierC31Joint TierC5.PEmpty :=
  TierC30.not_joint28_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC30): the field is false for every estimator, so it
    cannot be the hardness face; `TierC31Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat31 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC30.not_exactCountingIsHardField_sat28

/-- Vacuous-Prop calibration retained (replayed): the TierC30 identity
    witness for `CnfCountingReductionChain` discharges the cited Prop
    as written without establishing any #P content. -/
theorem chain_witness_calibration31 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  cnfChain_inhabited31

/-- Verdict record for TierC31: candidate + output-size discharges +
    small-level exact values (0,2,3,4,5,6) + complement partition +
    both-sides non-vacuity + anti-monotonicity + subclass heredity +
    refutation of the absolute Mint56 exact-arm field + discharged
    chain witness + conditional hardness wiring (sharp → tied hardness
    → circuit-count hardness → trichotomy) + honesty wiring +
    reflection + three-way factorization + joint separation shape. -/
theorem tierc31_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC31Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      (∀ n, 0 < satCircuit n) ∧
      satCircuit ≠ (fun _ : Nat => (0 : ℝ)) ∧
      satCircuit ≠ (fun n => (2 : ℝ) ^ n) ∧
      (∀ {n : Nat}, n < 3 → satCircuit n = (2 : ℝ) ^ n) ∧
      (∀ n, 0 < FrontierB3bMint.Mint56.accProb n (satPred n) ∧
        FrontierB3bMint.Mint56.accProb n (satPred n) ≤ 1) ∧
      (TierC31Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC31Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC31Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC31Joint G ↔ TierC31ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) ∧
      (satCircuit 3 = 7 ∧ satCircuit 4 = 14 ∧ satCircuit 5 = 25 ∧ satCircuit 6 = 45) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (satPred n) = 1 ↔ n < 3) ∧
      (∀ n, bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n) ∧
      (∀ {n : Nat}, 3 ≤ n → 0 < bruteAccept (fun x => !satPred n x)) ∧
      (satCircuit 7 = 82) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
        + FrontierB3bMint.Mint56.accProb n (satPred n) = 1) ∧
      (∀ n, bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n)) ∧
      (∀ n, FrontierB3bMint.Mint56.SingleSampleVarianceLE n (satPred n)) ∧
      (satCircuit 8 = 149) ∧
      (FrontierB3bMint.Mint56.accProb 8 (satPred 8) = 149 / 256) ∧
      (bruteAccept (fun x => !satPred 7 x) = 46 ∧ bruteAccept (fun x => !satPred 8 x) = 107) ∧
      (satCircuit 9 = 252) ∧
      (FrontierB3bMint.Mint56.accProb 9 (satPred 9) = 63 / 128) ∧
      (bruteAccept (fun x => !satPred 9 x) = 260) ∧
      (satCircuit 10 = 463) ∧
      (FrontierB3bMint.Mint56.accProb 10 (satPred 10) = 463 / 1024) ∧
      (bruteAccept (fun x => !satPred 10 x) = 561) ∧
      (satCircuit 11 = 798) ∧
      (FrontierB3bMint.Mint56.accProb 11 (satPred 11) = 399 / 1024) ∧
      (bruteAccept (fun x => !satPred 11 x) = 1250) ∧
      (satCircuit 12 = 1376) ∧
      (FrontierB3bMint.Mint56.accProb 12 (satPred 12) = 43 / 128) ∧
      (bruteAccept (fun x => !satPred 12 x) = 2720) :=
  ⟨satCircuit_bitLenPoly31, TierC15.sat_ne_admCircuit, TierC24.satCircuit_pos24,
   TierC24.satCircuit_ne_zero24, satCircuit_ne_fullCube31,
   fun hn => TierC24.satCircuit_lt_three24 hn,
   fun n => ⟨TierC24.accProb_sat_pos24 n, TierC24.accProb_sat_le_one24 n⟩,
   sharp31_iff_all_subclasses G, not_exactCountingIsHardField_sat31,
   id31_imp_adm G hJoint.1,
   sharp31_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat31 K ε G hJoint hRand hDet,
   sharp31_iff_tiedHardness_sat K hK G, cnfChain_inhabited31,
   joint31_iff_threeWay G, joint_imp_neq31 G hJoint,
     ⟨TierC24.satCircuit_three24, TierC24.satCircuit_four24,
      satCircuit_five26, satCircuit_six26⟩,
     fun n => TierC24.accProb_sat_eq_one_iff24 n,
     fun n => bruteAccept_complement31 n,
     fun hn => complement_pos31 hn, satCircuit_seven26,
      fun n => accProb_complement_add31 n,
      fun n => bruteAccept_double_complement31 n,
      fun n => TierC24.variance_sat24 n,
      satCircuit_eight27, accProb_sat_eight28,
      ⟨bruteAccept_rejected_seven31, bruteAccept_rejected_eight31⟩,
      satCircuit_nine28, accProb_sat_nine28, bruteAccept_rejected_nine31,
      satCircuit_ten29, accProb_sat_ten29, bruteAccept_rejected_ten31,
      TierC30.satCircuit_eleven30, TierC30.accProb_sat_eleven30,
      TierC30.bruteAccept_rejected_eleven30,
      satCircuit_twelve31, accProb_sat_twelve31, bruteAccept_rejected_twelve31⟩

#print axioms cnfChain_inhabited31
#print axioms sharp31_iff_sharp30
#print axioms id31_iff_id30
#print axioms joint31_iff_joint30
#print axioms joint31_imp_threeWay
#print axioms threeWay31_imp_joint
#print axioms joint31_iff_threeWay
#print axioms clausesPred12_eq_true_iff
#print axioms satPred_twelve_iff
#print axioms satPred_twelve_eq
#print axioms bruteAccept_eq_countDown
#print axioms bruteAccept_clausesPred_twelve31
#print axioms bruteAccept_satPred_twelve31
#print axioms satCircuit_twelve31
#print axioms accProb_sat_eleven31
#print axioms accProb_sat_twelve31
#print axioms bruteAccept_rejected_clausesPred_twelve31
#print axioms bruteAccept_rejected_twelve31
#print axioms satCircuit_chain_increasing31
#print axioms bruteAccept_complement31
#print axioms satCircuit_complement31
#print axioms complement_pos31
#print axioms accept_pos31
#print axioms satCircuit_ne_fullCube31
#print axioms bruteAccept_rejected_five31
#print axioms bruteAccept_rejected_six31
#print axioms bruteAccept_rejected_seven31
#print axioms bruteAccept_rejected_eight31
#print axioms bruteAccept_rejected_nine31
#print axioms bruteAccept_rejected_ten31
#print axioms bruteAccept_rejected_eleven31
#print axioms accProb_complement_add31
#print axioms accProb_rejected31
#print axioms bruteAccept_double_complement31
#print axioms satPred_false_mono31
#print axioms satPred_allFalse31
#print axioms sharp31_imp_neq
#print axioms sharp31_imp_subclass
#print axioms sharp31_iff_all_subclasses
#print axioms sharp31_imp_tiedHardness_sat
#print axioms sharp31_imp_circuitCountTiedHardness_sat
#print axioms sharp31_imp_genuine_instance_sat
#print axioms consume_all_sat31
#print axioms trichotomy_sat31
#print axioms tiedHardness_imp_sharp31_sat
#print axioms sharp31_iff_tiedHardness_sat
#print axioms runtimeHonest31
#print axioms id31_imp_adequate
#print axioms id31_imp_adm
#print axioms id31_imp_exp
#print axioms bitProgClass_honest31
#print axioms satCircuit_bitLenPoly31
#print axioms satCircuit_bitLen_le31
#print axioms joint_separation_sat31
#print axioms joint_trichotomy_sat31
#print axioms joint_imp_neq31
#print axioms joint_imp_subclass_sharp31
#print axioms sharp31_empty
#print axioms tiedHardness_empty31_sat
#print axioms not_id31_empty
#print axioms not_joint31_empty
#print axioms not_exactCountingIsHardField_sat31
#print axioms chain_witness_calibration31
#print axioms tierc31_verdict

end Calibration

end TierC31

end FrontierTierC
