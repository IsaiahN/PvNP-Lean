import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5o
import LeanReceipts.Block5j
import LeanReceipts.Block5v
import LeanReceipts.Block5u
import Mathlib.Tactic

namespace B5XProbe

open B5H B5O B5V B5U B5J

-- the two Inhabited MidRich instances (B5O + B5V) coexist: probe a defaulting use
#check (inferInstance : Inhabited MidRich)

-- core-list lemma availability probes
#check @List.any_eq_true
#check @List.all_cons
#check @List.any_cons
#check @beq_iff_eq
#check @List.mem_of_elem_eq_true
#check @List.mem_map
#check @List.mem_append
#check @List.length_map

-- B5J's enumeration + B5V's identity, reachable
#check @B5J.inputsList
#check @B5J.mem_inputsList
#check @B5V.dag_function_identity
#check @B5V.orEvalR
#check @B5V.padding_closure
#check @B5V.reachLeafList_mem
#check @B5V.reachLeafList_length
#check @B5H.updF
#check @patIdx_lt

-- a tiny MidRich literal + eval decide
def g1 : MidRich := MidRich.mk [0, 1] [false, true, true, false] (by decide) (by decide)
example : midEvalR g1 [true, false, false, false] = true := by decide

-- Inhabited-dependent atIdx use (ambiguity probe)
theorem probe_atIdx_mem {α : Type} [Inhabited α] :
    ∀ (l : List α) (k : Nat), k < l.length → atIdx l k ∈ l := by
  intro l
  induction l with
  | nil => intro k h; exact absurd h (Nat.not_lt_zero k)
  | cons x xs ih =>
    intro k h
    cases k with
    | zero => exact List.mem_cons_self ..
    | succ k' =>
      have h' : k' < xs.length := by
        have hz : k' + 1 < (x :: xs).length := h
        simp [List.length_cons] at hz
        omega
      exact List.mem_cons_of_mem _ (ih k' h')

end B5XProbe
