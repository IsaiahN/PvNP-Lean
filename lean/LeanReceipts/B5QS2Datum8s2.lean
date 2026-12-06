import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.Block5q

/- B5QS2Datum8s2: the 8s2 window's datum - THE READING CORRECTED, the
counterexample banked. THE FINDING (kernel-checked): the banked vacuity
route is FALSE at this rung. The banked l1 resistance (resist8s2_l1 = true:
every census gate classifies every cert8s2 point at its label) plus the
OR-monotonicity make EVERY census-product pair (head, 2-gate rest)
cert-correct on cert8s2 - the cert-correct class is NONEMPTY, so the
banked F8s2idx = [] (F8s2_len = 0) cannot be the cert-correct class at
this rung. And 149 census gates are silent at p8, so a cert-correct pair
that is ALSO silent at p8 exists - the exhibit (atG censusClass8 0,
restOf8s2 (1, 2)): cert-correct AND p8-silent, so it does NOT err at the
entering point - ProdDodgeFree8s2 (as declared in Block5q) is REFUTED.
The datum's hypothesis-form (F8s2idx = [] -> ProdDodgeFree8s2) is
unprovable: the empty list certifies nothing about the semantic class
without the enumeration's exactness, and the semantic class is nonempty
and non-dodge-free. The kernel is the arbiter: the exhibit is banked as
theorems, nothing deleted. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- cert8s2's point count (the 15-point entering certificate). -/
theorem cert8s2_len15 : cert8s2.length = 15 := by decide

/-- The banked l1 resistance's truth, decided locally (the theorem lives in
the unimported B5QDefsPart5; the decide is the 298 x 15 slot check). -/
theorem resist8s2_l1_true_here : resist8s2_l1 = true := by decide

/-- THE CENSUS GATES\' 15-POINT CORRECTNESS (the extraction from the banked
resist8s2_l1_true): every census gate classifies every cert point at its
label - the single-gate resistance at this rung, lifted to the pointwise
form the OR-monotonicity consumes. -/
theorem census_gate_correct (i : Nat) (hi : i < censusClass8.length)
    (a : List Bool) (ha : a ∈ cert8s2) :
    midEvalR (atG censusClass8 i) a = satOfBits a := by
  have h1 : ((List.range censusClass8.length).all (fun i =>
      (List.range 15).all (fun k =>
        midEvalR (atG censusClass8 i) (cert8s2.getD k []) == atB certLab8s2 k))) = true :=
    resist8s2_l1_true_here
  have hk : cert8s2.idxOf a < 15 := by
    have h := List.idxOf_lt_length_of_mem ha
    rw [cert8s2_len15] at h
    exact h
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  have h3 := List.all_eq_true.mp h2 (cert8s2.idxOf a) (List.mem_range.mpr hk)
  have hget : cert8s2.getD (cert8s2.idxOf a) [] = a := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha),
      List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)]
  have h4 := beq_iff_eq.mp h3
  rw [hget, certLab8s2_at (cert8s2.idxOf a) hk, hget] at h4
  exact h4

/-- The exhibit\'s three gates are silent at p8 (the probe\'s decided
slots - the first three census gates). -/
theorem gate_silent0 : midEvalR (atG censusClass8 0) p8 = false := by decide
theorem gate_silent1 : midEvalR (atG censusClass8 1) p8 = false := by decide
theorem gate_silent2 : midEvalR (atG censusClass8 2) p8 = false := by decide

/-- The exhibit head\'s membership. -/
theorem census_mem_0 : atG censusClass8 0 ∈ censusClass8 :=
  getD_mem censusClass8 G0 0 (by rw [census8_len]; decide)

/-- The exhibit rest\'s membership: restOf8s2 (1, 2) is in the emitted rest
class (the flatMap+map construction\'s index-pair completeness). -/
theorem restClass8s2_mem_12 : restOf8s2 (1, 2) ∈ restClass8s2 := by
  rw [restClass8s2]
  exact List.mem_flatMap_of_mem (List.mem_range.mpr (by rw [census8_len]; decide))
    (List.mem_map.mpr ⟨2, List.mem_range.mpr (by rw [census8_len]; decide), rfl⟩)

/-- The two-gate rest\'s evaluation (the OR over its two census gates). -/
theorem evalRich_restOf8s2 (i j : Nat) (a : List Bool) :
    evalRich (restOf8s2 (i, j)) a =
      (midEvalR (atG censusClass8 i) a || midEvalR (atG censusClass8 j) a) := by
  unfold restOf8s2
  simp only [evalRich_mk, List.any_cons, List.any_nil, Bool.or_false]

/-- THE EXHIBIT\'S CERT-CORRECTNESS (the OR-monotonicity, kernel-checked):
the pair (atG censusClass8 0, restOf8s2 (1, 2)) defeats cert8s2 - all
three of its census gates are cert-correct singles, so their OR is. -/
theorem dodge8s2_exhibit_defeats :
    B5F.defeats3 cert8s2 (pairCirc (atG censusClass8 0) (restOf8s2 (1, 2))) := by
  intro a ha
  have h0 := census_gate_correct 0 (by rw [census8_len]; decide) a ha
  have h1 := census_gate_correct 1 (by rw [census8_len]; decide) a ha
  have h2 := census_gate_correct 2 (by rw [census8_len]; decide) a ha
  show evalRich (pairCirc (atG censusClass8 0) (restOf8s2 (1, 2))) a = _
  rw [B5F.evalRich_pairCirc, evalRich_restOf8s2, h0, h1, h2]
  simp

/-- THE EXHIBIT\'S P8-SILENCE: the pair evaluates to false at the entering
point - exactly satOfBits p8 (the OFF label). -/
theorem dodge8s2_exhibit_p8 :
    evalRich (pairCirc (atG censusClass8 0) (restOf8s2 (1, 2))) p8 = satOfBits p8 := by
  rw [B5F.evalRich_pairCirc, evalRich_restOf8s2,
    gate_silent0, gate_silent1, gate_silent2, p8_off]
  simp

/-- THE EXHIBIT PAIR\'S SIZE (the richSize-2 rest). -/
theorem dodge8s2_exhibit_size :
    richSize (restOf8s2 (1, 2)) = 2 := rfl

/-- THE CERT-CORRECT CLASS IS NONEMPTY AT THIS RUNG (the bank\'s F8s2idx = []
reading refuted): the exhibit pair is a cert-correct census-product pair. -/
theorem certCorrectPair8s2_exists :
    ∃ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass8 ∧ rest ∈ restClass8s2 ∧
      richSize rest = 2 ∧ B5F.defeats3 cert8s2 (pairCirc g rest) :=
  ⟨atG censusClass8 0, restOf8s2 (1, 2), census_mem_0, restClass8s2_mem_12,
    dodge8s2_exhibit_size, dodge8s2_exhibit_defeats⟩

/-- THE DODGING EXHIBIT at n = 8 s = 2: the full hypothesis-satisfying pair
whose conclusion FAILS - cert-correct AND silent at the entering point. -/
theorem dodge8s2_exhibit :
    ∃ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass8 ∧ rest ∈ restClass8s2 ∧
      richSize rest = 2 ∧ B5F.defeats3 cert8s2 (pairCirc g rest) ∧
      evalRich (pairCirc g rest) p8 = satOfBits p8 :=
  ⟨atG censusClass8 0, restOf8s2 (1, 2), census_mem_0, restClass8s2_mem_12,
    dodge8s2_exhibit_size, dodge8s2_exhibit_defeats, dodge8s2_exhibit_p8⟩

/-- THE DATUM REFUTED (the kernel\'s verdict): ProdDodgeFree8s2 - every
cert-correct census-product pair errs at the entering point - is FALSE at
this rung. The vacuity route\'s premise (the cert-correct class empty) is
contradicted by the kernel-checked resist8s2_l1_true + the
OR-monotonicity; the datum\'s honest form here is the NEGATIVE. -/
theorem ProdDodgeFree8s2_refuted : ¬ ProdDodgeFree8s2 := by
  intro hd
  obtain ⟨g, rest, hg, hr, hs, hcorr, herr⟩ := dodge8s2_exhibit
  exact absurd herr (hd g rest hg hr hs hcorr)

end B5Q
