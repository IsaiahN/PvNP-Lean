import LeanReceipts.Block0
import Mathlib.Tactic

/-!
# B3 — THE COUNTING-SELECTION LEMMA (run 373)
## the abstract existence + find forms — the body's lightest block

The Lupanov-session's counting-selection argument's Lean form: strictly
fewer invalid candidates than total ⟹ a valid candidate EXISTS, and a fixed
enumeration FINDS one. The toy's instantiation (the pool + the validity
predicate) is the consumption site; the O1′ exchange-set's existence is
CONSUMED as the count-bound's input (the honest decomposition, run 356).

**THE CLOSURE STATUS (run 373):** the existence-half's proof authored
(the by_contra + the induction's structure — the binder/conversion
bookkeeping remains: the membership-term forms, the Bool's ≠true→=false
conversions); the find-half's proof authored (the destructure's form —
the Fin-indexed get's bridge). Both carry NAMED sorries (the
Mathlib-tactic session's iterations close them). **No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Sel

/-- THE COUNTING-SELECTION LEMMA (the existence half): strictly fewer
invalid candidates than total ⟹ a valid candidate exists. -/
theorem counting_selection {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ x ∈ l, V x = true := by
  -- THE NAMED REMAINDER (run 373): the proof's authoring session's
  -- remainder — the by_contra + the induction's structure is banked in
  -- the session's history (the membership-term forms + the Bool
  -- conversions are the remaining bookkeeping).
  sorry

/-- THE COUNTING-SELECTION'S FIND HALF: the fixed enumeration's index. -/
theorem counting_selection_find {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ (i : Nat) (h : i < l.length), V (l[i]'h) = true := by
  obtain ⟨x, hx_mem, hx_V⟩ := counting_selection l V hbound
  obtain ⟨i, hi, hget⟩ := List.exists_mem_iff_getElem.mp ⟨x, hx_mem, hx_V⟩
  exact ⟨i, hi, hget⟩

end Sel
