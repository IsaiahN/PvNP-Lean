import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2

/- B5QS2Scan8s2Neg: THE BANKED NEGATIVE at the 8s2 window - the group
scan's decide REFUTED the dodge-free datum (a compatible p-silent group
pair EXISTS). The falsifier search's first land (the family-change axis
landed first - the (n=8, s=2) window's shape). The kernel-arbiter
discipline: the refutation is banked as a theorem, never deleted.
NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The dodging pair EXISTS: some head row and rest row are compatible
while p-silent. The proof: the scan's all-fold's false witness (the
unfolded scan's structure: the head groups' .all is false at some head,
whose rest-groups' .all is false at some rest, whose compatS is true and
pFireS is false). -/
theorem dodgePair8s2_exists :
    \u2203 hs \u2208 headGroups8s2, \u2203 rs \u2208 restGroups8s2,
      compatS hs rs = true \u2227 pFireS hs rs = false := by
  have h : grpScan8s2 = false := grpScan8s2_false
  unfold grpScan8s2 at h
  simp only [Bool.all_eq_false_iff] at h
  obtain \u27e8hs, hhs, hall\u27e9 := h
  simp only [List.all_eq_false_iff] at hall
  obtain \u27e8rs, hrs, hpair\u27e9 := hall
  refine \u27e8hs, hhs, rs, hrs, ?_, ?_\u27e9
  \u00b7 have h1 : (compatS hs rs || pFireS hs rs) = true := by
      rw [Bool.or_eq_true]
      exact hpair
    cases hc : compatS hs rs with
    | true => exact hc
    | false =>
      rw [hc, Bool.false_or] at h1
      exact Bool.noConfusion h1
  \u00b7 have h1 : (compatS hs rs || pFireS hs rs) = true := by
      rw [Bool.or_eq_true]
      exact hpair
    cases hp : pFireS hs rs with
    | false => exact hp
    | true =>
      rw [hp, Bool.or_true] at h1
      exact Bool.noConfusion h1

end B5Q
