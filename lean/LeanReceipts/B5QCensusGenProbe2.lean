import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QCensusGenProbe2: the CLASSICAL-SOURCE bisect for the mint's step
lemmas (which tactic pulls Classical.choice on this toolchain: split vs
by_cases vs the ite-instance casesOn vs simp-only unfolding). Native
#evals: none. Theorems: four variants of the same step lemma, each with a
#print axioms line. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The step's body, inlined (the mint's censusGenStep's shape). -/
def stepBody (prev : List (List Bool)) (r : List Bool) : List (List Bool) :=
  if r ∈ prev then prev else prev ++ [r]

/-- The Bool-conditioned variant (no ite at the Prop level). -/
def stepBodyMem (prev : List (List Bool)) (r : List Bool) : Bool :=
  decide (r ∈ prev)

def stepBodyMatch (prev : List (List Bool)) (r : List Bool) : List (List Bool) :=
  match stepBodyMem prev r with
  | true => prev
  | false => prev ++ [r]

/-! #### variant 1: the split tactic (the mint's current shape) -/

theorem variantSplit (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepBody l r := by
  simp only [stepBody]
  split
  · next h =>
      rcases hx with hm | he
      · exact hm
      · rw [he]
        exact h
  · rcases hx with hm | he
    · exact List.mem_append.mpr (Or.inl hm)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-! #### variant 2: by_cases on the condition -/

theorem variantByCases (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepBody l r := by
  simp only [stepBody]
  by_cases hc : r ∈ l
  · rw [if_pos hc]
    rcases hx with hm | he
    · exact hm
    · rw [he]
      exact hc
  · rw [if_neg hc]
    rcases hx with hm | he
    · exact List.mem_append.mpr (Or.inl hm)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-! #### variant 3: cases on the Decidable instance (the ite's own) -/

theorem variantCasesInst (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepBody l r := by
  simp only [stepBody]
  cases hdec : instDecidableEqListBool → (r ∈ l) with
  | _ => sorry

/-! #### variant 4: the Bool-match def (no ite) -/

theorem variantMatch (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ stepBodyMatch l r := by
  cases hb : stepBodyMem l r with
  | true =>
      have hmem : r ∈ l := of_decide_eq_true hb
      rw [stepBodyMatch, hb]
      rcases hx with hm | he
      · exact hm
      · rw [he]
        exact hmem
  | false =>
      rw [stepBodyMatch, hb]
      rcases hx with hm | he
      · exact List.mem_append.mpr (Or.inl hm)
      · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-! #### variant 5: simp-only unfolding only (no case split at all) -/

theorem variantSimpOnly (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : (x ∈ stepBody l r) = (x ∈ l ∨ x = r) := by
  simp only [stepBody, List.mem_append, List.mem_singleton]

#print axioms variantSplit
#print axioms variantByCases
#print axioms variantMatch
#print axioms variantSimpOnly

end B5Q
