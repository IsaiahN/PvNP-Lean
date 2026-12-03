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

**THE CLOSURE STATUS (run 374):** BOTH theorems PROVEN — zero sorries.
The existence-half: by_contra + push Not + List.filter_eq_self (the
membership destructure + the Bool's ≠true→=false via simp). The
find-half: counting_selection + List.exists_mem_iff_getElem (the
Nat-indexed getElem bridge, the predicate pinned via (p := ...)).
**No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Sel

/-- THE COUNTING-SELECTION LEMMA (the existence half): strictly fewer
invalid candidates than total ⟹ a valid candidate exists. -/
theorem counting_selection {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ x ∈ l, V x = true := by
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ x ∈ l, V x ≠ true
  have hfilter : l.filter (fun x => !V x) = l := by
    refine List.filter_eq_self.mpr ?_
    intro a ha
    have h1 : V a ≠ true := hcon a ha
    simp at h1
    simp [h1]
  rw [hfilter] at hbound
  exact absurd hbound (Nat.lt_irrefl l.length)

/-- THE COUNTING-SELECTION'S FIND HALF: the fixed enumeration's index. -/
theorem counting_selection_find {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ (i : Nat) (h : i < l.length), V (l[i]'h) = true := by
  obtain ⟨x, hx_mem, hx_V⟩ := counting_selection l V hbound
  obtain ⟨i, hi, hget⟩ :=
    (List.exists_mem_iff_getElem (p := fun x => V x = true)).mp ⟨x, hx_mem, hx_V⟩
  exact ⟨i, hi, hget⟩

end Sel
