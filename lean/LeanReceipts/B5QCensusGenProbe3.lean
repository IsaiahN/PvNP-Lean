import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QCensusGenProbe3: the CLASSICAL-INSTANCE bisect. The probe2 result:
every variant of the step lemma carries Classical.choice - so the source
is not a tactic but the ENVIRONMENT: which Decidable instance does
`r ∈ (l : List (List Bool))` resolve to in this import closure, and which
minimal touch of it pulls Classical.choice? NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-! #### the pure-core baselines -/

theorem baseInl (l l' : List (List Bool)) (x : List Bool) (h : x ∈ l) :
    x ∈ l ++ l' := List.mem_append.mpr (Or.inl h)

theorem baseTriv : True := trivial

theorem baseBool (b : Bool) : b = true ∨ b = false :=
  match b with | true => Or.inl rfl | false => Or.inr rfl

/-! #### the instance touch-points -/

-- the membership's Decidable instance, made explicit
set_option pp.explicit true in
#check fun (l : List (List Bool)) (r : List Bool) =>
  (inferInstance : Decidable (r ∈ l))

-- the DecidableEq (List Bool) instance, made explicit
set_option pp.explicit true in
#check fun (l1 l2 : List Bool) => (inferInstance : Decidable (l1 = l2))

-- a bare by_cases on a List-Bool membership
theorem instByCases (l : List (List Bool)) (r : List Bool) : True := by
  by_cases hc : r ∈ l
  · trivial
  · trivial

-- the if's instance, as an ite equation only (no case analysis)
theorem instIfPos (l : List (List Bool)) (r : List Bool) (h : r ∈ l) :
    (if r ∈ l then l else l ++ [r]) = l := if_pos h

-- decide over the membership
theorem instDecide (l : List (List Bool)) (r : List Bool) (h : decide (r ∈ l) = true) :
    r ∈ l := of_decide_eq_true h

#print axioms baseInl
#print axioms baseTriv
#print axioms baseBool
#print axioms instByCases
#print axioms instIfPos
#print axioms instDecide

end B5Q
