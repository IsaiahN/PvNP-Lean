import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QCensusGenProbe4: the CHOICE-FREE step route's measurement. The
probe3 result: the Prop-membership decidability for List (List Bool)
(List.instDecidableMemOfLawfulBEq) elaborates CLASSICALLY in this closure
- any by_cases/if_pos/decide on it pulls Classical.choice. This probe
measures the Bool-defun route: a hand-rolled Bool row-membership
(rowMemB), its two bridges to List.Mem, and a step built on the Bool
condition (the ite over a Bool carries computable Bool decidability).
NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-! #### the LawfulBEq touch-point (the == on List Bool) -/

theorem lawfProbe (r y : List Bool) (h : (r == y) = true) : r = y := beq_iff_eq.mp h
theorem lawfMprProbe (r y : List Bool) (h : r = y) : (r == y) = true := beq_iff_eq.mpr h

/-! #### the hand-rolled Bool row-membership -/

/-- The rows' Bool membership defun (computable throughout; the == is the
element-level BEq over Bool, whose decidability is computational). -/
def rowMemB (r : List Bool) : List (List Bool) → Bool
  | [] => false
  | y :: ys => (r == y) || rowMemB r ys

/-- The bridge: the Bool defun's true is membership. -/
theorem rowMemB_true (r : List Bool) (l : List (List Bool)) (h : rowMemB r l = true) :
    r ∈ l := by
  induction l with
  | nil => simp only [rowMemB] at h; exact absurd h (by simp)
  | cons y ys ih =>
      simp only [rowMemB, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · rw [h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- The bridge: membership is the Bool defun's true. -/
theorem rowMemB_of_mem (r : List Bool) (l : List (List Bool)) (h : r ∈ l) :
    rowMemB r l = true := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with he | hys
      · simp only [rowMemB, he, beq_self_eq_true, Bool.true_or]
      · simp only [rowMemB, Bool.or_eq_true]
        exact Or.inr (ih hys)

/-! #### the step built on the Bool condition (no Prop-decidability) -/

/-- The step's Bool-conditioned shape (the ite's condition is a Bool -
its decidability is computable Bool decidability). -/
def stepB (prev : List (List Bool)) (r : List Bool) : List (List Bool) :=
  if rowMemB r prev then prev else prev ++ [r]

/-- The step's membership (the same shape as the mint's lemma). -/
theorem stepB_mem_of (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepB l r := by
  simp only [stepB]
  split
  · next h =>
      rcases hx with hm | he
      · exact hm
      · rw [he]
        exact rowMemB_of_mem r l h
  · rcases hx with hm | he
    · exact List.mem_append.mpr (Or.inl hm)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-- The step's soundness. -/
theorem stepB_sound (l : List (List Bool)) (r x : List Bool)
    (hm : x ∈ stepB l r) : x ∈ l ∨ x = r := by
  simp only [stepB] at hm
  split at hm
  · exact Or.inl hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (List.mem_singleton.mp hm)

#print axioms lawfProbe
#print axioms lawfMprProbe
#print axioms rowMemB_true
#print axioms rowMemB_of_mem
#print axioms stepB_mem_of
#print axioms stepB_sound

end B5Q
