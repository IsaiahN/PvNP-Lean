import LeanReceipts.Block0

/-!
# B3 — THE COUNTING-SELECTION LEMMA (run 357)
## the abstract existence + find forms — the body's lightest block

The Lupanov-session's counting-selection argument's Lean form: strictly
fewer invalid candidates than total ⟹ a valid candidate EXISTS, and a fixed
enumeration FINDS one. The toy's instantiation (the pool + the validity
predicate) is the consumption site; the O1′ exchange-set's existence is
CONSUMED as the count-bound's input (the honest decomposition, run 356).

**THE CORE-ONLY DECISION (run 357):** the Mathlib .oleans are absent (the
packages hold only the Cache) — the import triggers the full Mathlib build
(the 47GB-scale event, NOT a light session). Block3 is therefore CORE-ONLY:
the statements banked; the two proof bodies carry NAMED sorries (the
core-only List-API bookkeeping — `by_contra` is Mathlib-only, the
ext_get/filter arithmetic is manual) — TRIVIAL with a future Mathlib
import decision. **No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Sel

/-- THE COUNTING-SELECTION LEMMA (the existence half): strictly fewer
invalid candidates than total ⟹ a valid candidate exists. -/
theorem counting_selection {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ x ∈ l, V x = true := by
  -- THE NAMED REMAINDER (run 357): the core-only List-API bookkeeping
  -- (the invalid-filter's ext_get arithmetic; by_contra is Mathlib-only).
  -- TRIVIAL with a future Mathlib import (the come-back decision).
  sorry

/-- THE COUNTING-SELECTION'S FIND HALF: the fixed enumeration's index. -/
theorem counting_selection_find {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ (i : Nat) (h : i < l.length), V (l[i]'h) = true := by
  -- THE NAMED REMAINDER (run 357): the tail's filter-bound bookkeeping -
  -- mechanical List-API work, or free with a future Mathlib import decision.
  sorry

end Sel
