import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QCensusGenProbe5: the FULLY-CHOICE-FREE step chain's measurement.
The probe4 result: beq_iff_eq over List Bool (the LawfulBEq chain) is
classical on this toolchain, but the Bool-conditioned step is choice-free.
This probe measures the hand-rolled Bool row-equality (beqB/rowEqB) + the
Bool row-membership (rowMemB2) + their structural bridges + the step -
zero instance touches anywhere. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-! #### the hand-rolled Bool equality (zero instances) -/

/-- The Bool equality defun (hand-rolled; no LawfulBEq touch). -/
def beqB (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false

theorem beqB_true (a b : Bool) (h : beqB a b = true) : a = b := by
  cases a with
  | true =>
      cases b with
      | true => rfl
      | false => exact absurd h (by simp [beqB])
  | false =>
      cases b with
      | true => exact absurd h (by simp [beqB])
      | false => rfl

theorem beqB_self (a : Bool) : beqB a a = true := by cases a <;> rfl

/-! #### the hand-rolled row equality -/

/-- The rows' Bool equality defun (hand-rolled; element-wise over beqB). -/
def rowEqB : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => beqB a b && rowEqB as bs

theorem rowEqB_true (r y : List Bool) (h : rowEqB r y = true) : r = y := by
  revert h y
  induction r with
  | nil =>
      intro y h
      cases y with
      | nil => rfl
      | cons b bs => simp only [rowEqB] at h; simp at h
  | cons a as ih =>
      intro y h
      cases y with
      | nil => simp only [rowEqB] at h; simp at h
      | cons b bs =>
          simp only [rowEqB, Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          rw [beqB_true a b h1, ih bs h2]

theorem rowEqB_refl (l : List Bool) : rowEqB l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [rowEqB, beqB_self, ih, Bool.true_and]

theorem rowEqB_of_eq (r y : List Bool) (h : r = y) : rowEqB r y = true := by
  rw [h]
  exact rowEqB_refl y

/-! #### the hand-rolled Bool row-membership -/

/-- The rows' Bool membership defun (over rowEqB; computable throughout). -/
def rowMemB2 (r : List Bool) : List (List Bool) → Bool
  | [] => false
  | y :: ys => rowEqB r y || rowMemB2 r ys

/-- The bridge: the Bool defun's true is membership. -/
theorem rowMemB2_true (r : List Bool) (l : List (List Bool)) (h : rowMemB2 r l = true) :
    r ∈ l := by
  induction l with
  | nil => simp only [rowMemB2] at h; simp at h
  | cons y ys ih =>
      simp only [rowMemB2, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [rowEqB_true r y h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- The bridge: membership is the Bool defun's true. -/
theorem rowMemB2_of_mem (r : List Bool) (l : List (List Bool)) (h : r ∈ l) :
    rowMemB2 r l = true := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with he | hys
      · rw [he]
        simp only [rowMemB2, rowEqB_refl, Bool.true_or]
      · simp only [rowMemB2, Bool.or_eq_true]
        exact Or.inr (ih hys)

/-! #### the step over the Bool condition -/

/-- The step's Bool-conditioned shape (computable decidability only). -/
def stepB2 (prev : List (List Bool)) (r : List Bool) : List (List Bool) :=
  if rowMemB2 r prev then prev else prev ++ [r]

/-- The step's membership. -/
theorem stepB2_mem_of (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepB2 l r := by
  simp only [stepB2]
  split
  · next h =>
      rcases hx with hm | he
      · exact hm
      · rw [he]
        exact rowMemB2_true r l h
  · rcases hx with hm | he
    · exact List.mem_append.mpr (Or.inl hm)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-- The step's soundness. -/
theorem stepB2_sound (l : List (List Bool)) (r x : List Bool)
    (hm : x ∈ stepB2 l r) : x ∈ l ∨ x = r := by
  simp only [stepB2] at hm
  split at hm
  · exact Or.inl hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (List.mem_singleton.mp hm)

#print axioms beqB_true
#print axioms rowEqB_true
#print axioms rowEqB_refl
#print axioms rowEqB_of_eq
#print axioms rowMemB2_true
#print axioms rowMemB2_of_mem
#print axioms stepB2_mem_of
#print axioms stepB2_sound

end B5Q
