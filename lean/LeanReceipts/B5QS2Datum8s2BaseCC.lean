import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QS2Datum8s2BaseC0
import LeanReceipts.B5QS2Datum8s2BaseCR1
import LeanReceipts.B5QS2Datum8s2BaseCR1b
import LeanReceipts.B5QS2Datum8s2BaseCR1c
import LeanReceipts.B5QS2Datum8s2BaseCR1d1a
import LeanReceipts.B5QS2Datum8s2BaseCR1d1b
import LeanReceipts.B5QS2Datum8s2BaseCR1d1c
import LeanReceipts.B5QS2Datum8s2BaseCR1d1d
import LeanReceipts.B5QS2Datum8s2BaseCR2

/- B5QS2Datum8s2BaseCC: the LADDER's chain (the chunked recovery's
dedup layer, the structural glue). The two hand lemmas (the bounded
take-decomposition and the removal-list congruence), then the takeEq
chain: (orPairs8s2.take a_n).eraseDups = the banked bank's first j_n
rows, each step composed STRUCTURALLY from the previous chain theorem
and the rung decide (NO decide in the chain itself), landing the bank's
kernel check restRows8s2D_eq with the killed statement's exact form.
NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The element shift under drop: (l.drop m)[n] = l[m + n]. -/
theorem b5q_getElem_drop {alpha : Type} {l : List alpha} {m n : Nat}
    (h : n < (l.drop m).length) : (l.drop m)[n] = l[m + n] := by
  induction m generalizing l n with
  | zero => simp
  | succ m ih =>
    match l with
    | [] => simp at h
    | a :: t =>
      rw [List.drop_cons, List.getElem_cons_succ]
      exact ih (by simpa using h)

/-- The bounded take-decomposition: l.take (m + n) = l.take m ++ (l.drop m).take n. -/
theorem b5q_take_add {alpha : Type} {l : List alpha} {m n : Nat}
    (h : m + n <= l.length) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : m + n <= l.length := by omega
    rw [show m + (n + 1) = (m + n) + 1 from by omega,
        List.take_succ_eq_append_getElem (by omega : m + n < l.length), ih h']
    rw [List.take_succ_eq_append_getElem (a := (l.drop m)) (by
      rw [List.length_drop]
      omega)]
    rw [List.append_assoc]
    congr 1
    exact b5q_getElem_drop (by
      rw [List.length_drop]
      omega)

/-- The removal-list congruence: removeAll only sees the removal list's
membership, so same-membership removal lists act identically. -/
theorem b5q_removeAll_congr {alpha : Type} [BEq alpha] [LawfulBEq alpha]
    (l l1 l2 : List alpha) (h : forall x, x ∈ l1 ↔ x ∈ l2) :
    l.removeAll l1 = l.removeAll l2 := by
  simp only [removeAll]
  refine List.filter_congr (fun x _ => ?_)
  have hq : l1.elem x = l2.elem x := by
    cases hb : l1.elem x with
    | true =>
      rw [hb, show l2.elem x = true from (List.elem_iff).mpr (h x ((List.elem_iff).mp hb))]
    | false =>
      have hnl : ¬ (x ∈ l1) := by
        intro hm
        rw [(List.elem_iff).mpr hm] at hb
        exact Bool.noConfusion hb
      cases hb2 : l2.elem x with
      | true => exact absurd ((h x).mpr ((List.elem_iff).mp hb2)) hnl
      | false => rw [hb2]
  rw [hq]


/-- The chain's base: the empty prefix. -/
theorem baseTakeEq_0 : (orPairs8s2.take 0).eraseDups = restRows8s2D.take 0 := by simp


/-- The chain's step 1: the first 2000 literal rows dedup to the bank's first 333 rows. -/
theorem baseTakeEq_1 : (orPairs8s2.take 2000).eraseDups = restRows8s2D.take 333 := by
  have hdec : orPairs8s2.take 2000 = orPairs8s2.take 0 ++ (orPairs8s2.drop 0).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 0) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_0]
  have hmem : forall x, x ∈ orPairs8s2.take 0 ↔ x ∈ restRows8s2D.take 0 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_0]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_0]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_1]
  exact (b5q_take_add (l := restRows8s2D) (m := 0) (n := 333 - 0)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 2: the first 4000 literal rows dedup to the bank's first 639 rows. -/
theorem baseTakeEq_2 : (orPairs8s2.take 4000).eraseDups = restRows8s2D.take 639 := by
  have hdec : orPairs8s2.take 4000 = orPairs8s2.take 2000 ++ (orPairs8s2.drop 2000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 2000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_1]
  have hmem : forall x, x ∈ orPairs8s2.take 2000 ↔ x ∈ restRows8s2D.take 333 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_1]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_1]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_2]
  exact (b5q_take_add (l := restRows8s2D) (m := 333) (n := 639 - 333)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 3: the first 6000 literal rows dedup to the bank's first 828 rows. -/
theorem baseTakeEq_3 : (orPairs8s2.take 6000).eraseDups = restRows8s2D.take 828 := by
  have hdec : orPairs8s2.take 6000 = orPairs8s2.take 4000 ++ (orPairs8s2.drop 4000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 4000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_2]
  have hmem : forall x, x ∈ orPairs8s2.take 4000 ↔ x ∈ restRows8s2D.take 639 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_2]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_2]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_3]
  exact (b5q_take_add (l := restRows8s2D) (m := 639) (n := 828 - 639)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 4: the first 8000 literal rows dedup to the bank's first 972 rows. -/
theorem baseTakeEq_4 : (orPairs8s2.take 8000).eraseDups = restRows8s2D.take 972 := by
  have hdec : orPairs8s2.take 8000 = orPairs8s2.take 6000 ++ (orPairs8s2.drop 6000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 6000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_3]
  have hmem : forall x, x ∈ orPairs8s2.take 6000 ↔ x ∈ restRows8s2D.take 828 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_3]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_3]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_4]
  exact (b5q_take_add (l := restRows8s2D) (m := 828) (n := 972 - 828)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 5: the first 10000 literal rows dedup to the bank's first 1056 rows. -/
theorem baseTakeEq_5 : (orPairs8s2.take 10000).eraseDups = restRows8s2D.take 1056 := by
  have hdec : orPairs8s2.take 10000 = orPairs8s2.take 8000 ++ (orPairs8s2.drop 8000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 8000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_4]
  have hmem : forall x, x ∈ orPairs8s2.take 8000 ↔ x ∈ restRows8s2D.take 972 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_4]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_4]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_5]
  exact (b5q_take_add (l := restRows8s2D) (m := 972) (n := 1056 - 972)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 6: the first 12000 literal rows dedup to the bank's first 1118 rows. -/
theorem baseTakeEq_6 : (orPairs8s2.take 12000).eraseDups = restRows8s2D.take 1118 := by
  have hdec : orPairs8s2.take 12000 = orPairs8s2.take 10000 ++ (orPairs8s2.drop 10000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 10000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_5]
  have hmem : forall x, x ∈ orPairs8s2.take 10000 ↔ x ∈ restRows8s2D.take 1056 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_5]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_5]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_6]
  exact (b5q_take_add (l := restRows8s2D) (m := 1056) (n := 1118 - 1056)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 7: the first 14000 literal rows dedup to the bank's first 1201 rows. -/
theorem baseTakeEq_7 : (orPairs8s2.take 14000).eraseDups = restRows8s2D.take 1201 := by
  have hdec : orPairs8s2.take 14000 = orPairs8s2.take 12000 ++ (orPairs8s2.drop 12000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 12000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_6]
  have hmem : forall x, x ∈ orPairs8s2.take 12000 ↔ x ∈ restRows8s2D.take 1118 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_6]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_6]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_7]
  exact (b5q_take_add (l := restRows8s2D) (m := 1118) (n := 1201 - 1118)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 8: the first 16000 literal rows dedup to the bank's first 1212 rows. -/
theorem baseTakeEq_8 : (orPairs8s2.take 16000).eraseDups = restRows8s2D.take 1212 := by
  have hdec : orPairs8s2.take 16000 = orPairs8s2.take 14000 ++ (orPairs8s2.drop 14000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 14000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_7]
  have hmem : forall x, x ∈ orPairs8s2.take 14000 ↔ x ∈ restRows8s2D.take 1201 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_7]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_7]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_8]
  exact (b5q_take_add (l := restRows8s2D) (m := 1201) (n := 1212 - 1201)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 9: the first 18000 literal rows dedup to the bank's first 1252 rows. -/
theorem baseTakeEq_9 : (orPairs8s2.take 18000).eraseDups = restRows8s2D.take 1252 := by
  have hdec : orPairs8s2.take 18000 = orPairs8s2.take 16000 ++ (orPairs8s2.drop 16000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 16000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_8]
  have hmem : forall x, x ∈ orPairs8s2.take 16000 ↔ x ∈ restRows8s2D.take 1212 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_8]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_8]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_9]
  exact (b5q_take_add (l := restRows8s2D) (m := 1212) (n := 1252 - 1212)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 10: the first 20000 literal rows dedup to the bank's first 1283 rows. -/
theorem baseTakeEq_10 : (orPairs8s2.take 20000).eraseDups = restRows8s2D.take 1283 := by
  have hdec : orPairs8s2.take 20000 = orPairs8s2.take 18000 ++ (orPairs8s2.drop 18000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 18000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_9]
  have hmem : forall x, x ∈ orPairs8s2.take 18000 ↔ x ∈ restRows8s2D.take 1252 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_9]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_9]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_10]
  exact (b5q_take_add (l := restRows8s2D) (m := 1252) (n := 1283 - 1252)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 11: the first 22000 literal rows dedup to the bank's first 1295 rows. -/
theorem baseTakeEq_11 : (orPairs8s2.take 22000).eraseDups = restRows8s2D.take 1295 := by
  have hdec : orPairs8s2.take 22000 = orPairs8s2.take 20000 ++ (orPairs8s2.drop 20000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 20000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_10]
  have hmem : forall x, x ∈ orPairs8s2.take 20000 ↔ x ∈ restRows8s2D.take 1283 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_10]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_10]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_11]
  exact (b5q_take_add (l := restRows8s2D) (m := 1283) (n := 1295 - 1283)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 12: the first 24000 literal rows dedup to the bank's first 1382 rows. -/
theorem baseTakeEq_12 : (orPairs8s2.take 24000).eraseDups = restRows8s2D.take 1382 := by
  have hdec : orPairs8s2.take 24000 = orPairs8s2.take 22000 ++ (orPairs8s2.drop 22000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 22000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_11]
  have hmem : forall x, x ∈ orPairs8s2.take 22000 ↔ x ∈ restRows8s2D.take 1295 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_11]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_11]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_12]
  exact (b5q_take_add (l := restRows8s2D) (m := 1295) (n := 1382 - 1295)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 13: the first 26000 literal rows dedup to the bank's first 1426 rows. -/
theorem baseTakeEq_13 : (orPairs8s2.take 26000).eraseDups = restRows8s2D.take 1426 := by
  have hdec : orPairs8s2.take 26000 = orPairs8s2.take 24000 ++ (orPairs8s2.drop 24000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 24000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_12]
  have hmem : forall x, x ∈ orPairs8s2.take 24000 ↔ x ∈ restRows8s2D.take 1382 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_12]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_12]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_13]
  exact (b5q_take_add (l := restRows8s2D) (m := 1382) (n := 1426 - 1382)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 14: the first 28000 literal rows dedup to the bank's first 1451 rows. -/
theorem baseTakeEq_14 : (orPairs8s2.take 28000).eraseDups = restRows8s2D.take 1451 := by
  have hdec : orPairs8s2.take 28000 = orPairs8s2.take 26000 ++ (orPairs8s2.drop 26000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 26000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_13]
  have hmem : forall x, x ∈ orPairs8s2.take 26000 ↔ x ∈ restRows8s2D.take 1426 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_13]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_13]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_14]
  exact (b5q_take_add (l := restRows8s2D) (m := 1426) (n := 1451 - 1426)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 15: the first 30000 literal rows dedup to the bank's first 1495 rows. -/
theorem baseTakeEq_15 : (orPairs8s2.take 30000).eraseDups = restRows8s2D.take 1495 := by
  have hdec : orPairs8s2.take 30000 = orPairs8s2.take 28000 ++ (orPairs8s2.drop 28000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 28000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_14]
  have hmem : forall x, x ∈ orPairs8s2.take 28000 ↔ x ∈ restRows8s2D.take 1451 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_14]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_14]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_15]
  exact (b5q_take_add (l := restRows8s2D) (m := 1451) (n := 1495 - 1451)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 16: the first 32000 literal rows dedup to the bank's first 1524 rows. -/
theorem baseTakeEq_16 : (orPairs8s2.take 32000).eraseDups = restRows8s2D.take 1524 := by
  have hdec : orPairs8s2.take 32000 = orPairs8s2.take 30000 ++ (orPairs8s2.drop 30000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 30000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_15]
  have hmem : forall x, x ∈ orPairs8s2.take 30000 ↔ x ∈ restRows8s2D.take 1495 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_15]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_15]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_16]
  exact (b5q_take_add (l := restRows8s2D) (m := 1495) (n := 1524 - 1495)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 17: the first 34000 literal rows dedup to the bank's first 1537 rows. -/
theorem baseTakeEq_17 : (orPairs8s2.take 34000).eraseDups = restRows8s2D.take 1537 := by
  have hdec : orPairs8s2.take 34000 = orPairs8s2.take 32000 ++ (orPairs8s2.drop 32000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 32000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_16]
  have hmem : forall x, x ∈ orPairs8s2.take 32000 ↔ x ∈ restRows8s2D.take 1524 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_16]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_16]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_17]
  exact (b5q_take_add (l := restRows8s2D) (m := 1524) (n := 1537 - 1524)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 18: the first 36000 literal rows dedup to the bank's first 1552 rows. -/
theorem baseTakeEq_18 : (orPairs8s2.take 36000).eraseDups = restRows8s2D.take 1552 := by
  have hdec : orPairs8s2.take 36000 = orPairs8s2.take 34000 ++ (orPairs8s2.drop 34000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 34000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_17]
  have hmem : forall x, x ∈ orPairs8s2.take 34000 ↔ x ∈ restRows8s2D.take 1537 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_17]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_17]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_18]
  exact (b5q_take_add (l := restRows8s2D) (m := 1537) (n := 1552 - 1537)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 19: the first 38000 literal rows dedup to the bank's first 1590 rows. -/
theorem baseTakeEq_19 : (orPairs8s2.take 38000).eraseDups = restRows8s2D.take 1590 := by
  have hdec : orPairs8s2.take 38000 = orPairs8s2.take 36000 ++ (orPairs8s2.drop 36000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 36000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_18]
  have hmem : forall x, x ∈ orPairs8s2.take 36000 ↔ x ∈ restRows8s2D.take 1552 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_18]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_18]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_19]
  exact (b5q_take_add (l := restRows8s2D) (m := 1552) (n := 1590 - 1552)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 20: the first 40000 literal rows dedup to the bank's first 1627 rows. -/
theorem baseTakeEq_20 : (orPairs8s2.take 40000).eraseDups = restRows8s2D.take 1627 := by
  have hdec : orPairs8s2.take 40000 = orPairs8s2.take 38000 ++ (orPairs8s2.drop 38000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 38000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_19]
  have hmem : forall x, x ∈ orPairs8s2.take 38000 ↔ x ∈ restRows8s2D.take 1590 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_19]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_19]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_20]
  exact (b5q_take_add (l := restRows8s2D) (m := 1590) (n := 1627 - 1590)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 21: the first 42000 literal rows dedup to the bank's first 1642 rows. -/
theorem baseTakeEq_21 : (orPairs8s2.take 42000).eraseDups = restRows8s2D.take 1642 := by
  have hdec : orPairs8s2.take 42000 = orPairs8s2.take 40000 ++ (orPairs8s2.drop 40000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 40000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_20]
  have hmem : forall x, x ∈ orPairs8s2.take 40000 ↔ x ∈ restRows8s2D.take 1627 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_20]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_20]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_21]
  exact (b5q_take_add (l := restRows8s2D) (m := 1627) (n := 1642 - 1627)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 22: the first 44000 literal rows dedup to the bank's first 1663 rows. -/
theorem baseTakeEq_22 : (orPairs8s2.take 44000).eraseDups = restRows8s2D.take 1663 := by
  have hdec : orPairs8s2.take 44000 = orPairs8s2.take 42000 ++ (orPairs8s2.drop 42000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 42000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_21]
  have hmem : forall x, x ∈ orPairs8s2.take 42000 ↔ x ∈ restRows8s2D.take 1642 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_21]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_21]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_22]
  exact (b5q_take_add (l := restRows8s2D) (m := 1642) (n := 1663 - 1642)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 23: the first 46000 literal rows dedup to the bank's first 1673 rows. -/
theorem baseTakeEq_23 : (orPairs8s2.take 46000).eraseDups = restRows8s2D.take 1673 := by
  have hdec : orPairs8s2.take 46000 = orPairs8s2.take 44000 ++ (orPairs8s2.drop 44000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 44000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_22]
  have hmem : forall x, x ∈ orPairs8s2.take 44000 ↔ x ∈ restRows8s2D.take 1663 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_22]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_22]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_23]
  exact (b5q_take_add (l := restRows8s2D) (m := 1663) (n := 1673 - 1663)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 24: the first 48000 literal rows dedup to the bank's first 1675 rows. -/
theorem baseTakeEq_24 : (orPairs8s2.take 48000).eraseDups = restRows8s2D.take 1675 := by
  have hdec : orPairs8s2.take 48000 = orPairs8s2.take 46000 ++ (orPairs8s2.drop 46000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 46000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_23]
  have hmem : forall x, x ∈ orPairs8s2.take 46000 ↔ x ∈ restRows8s2D.take 1673 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_23]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_23]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_24]
  exact (b5q_take_add (l := restRows8s2D) (m := 1673) (n := 1675 - 1673)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 25: the first 50000 literal rows dedup to the bank's first 1676 rows. -/
theorem baseTakeEq_25 : (orPairs8s2.take 50000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 50000 = orPairs8s2.take 48000 ++ (orPairs8s2.drop 48000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 48000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_24]
  have hmem : forall x, x ∈ orPairs8s2.take 48000 ↔ x ∈ restRows8s2D.take 1675 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_24]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_24]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_25]
  exact (b5q_take_add (l := restRows8s2D) (m := 1675) (n := 1676 - 1675)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 26: the first 52000 literal rows dedup to the bank's first 1676 rows. -/
theorem baseTakeEq_26 : (orPairs8s2.take 52000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 52000 = orPairs8s2.take 50000 ++ (orPairs8s2.drop 50000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 50000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_25]
  have hmem : forall x, x ∈ orPairs8s2.take 50000 ↔ x ∈ restRows8s2D.take 1676 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_25]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_25]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_26]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 27: the first 54000 literal rows dedup to the bank's first 1676 rows. -/
theorem baseTakeEq_27 : (orPairs8s2.take 54000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 54000 = orPairs8s2.take 52000 ++ (orPairs8s2.drop 52000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 52000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_26]
  have hmem : forall x, x ∈ orPairs8s2.take 52000 ↔ x ∈ restRows8s2D.take 1676 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_26]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_26]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_27]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 28: the first 56000 literal rows dedup to the bank's first 1676 rows. -/
theorem baseTakeEq_28 : (orPairs8s2.take 56000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 56000 = orPairs8s2.take 54000 ++ (orPairs8s2.drop 54000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 54000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_27]
  have hmem : forall x, x ∈ orPairs8s2.take 54000 ↔ x ∈ restRows8s2D.take 1676 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_27]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_27]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_28]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 29: the first 58000 literal rows dedup to the bank's first 1676 rows. -/
theorem baseTakeEq_29 : (orPairs8s2.take 58000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 58000 = orPairs8s2.take 56000 ++ (orPairs8s2.drop 56000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 56000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_28]
  have hmem : forall x, x ∈ orPairs8s2.take 56000 ↔ x ∈ restRows8s2D.take 1676 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_28]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_28]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_29]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 30: the first 60000 literal rows dedup to the bank's first 1702 rows. -/
theorem baseTakeEq_30 : (orPairs8s2.take 60000).eraseDups = restRows8s2D.take 1702 := by
  have hdec : orPairs8s2.take 60000 = orPairs8s2.take 58000 ++ (orPairs8s2.drop 58000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 58000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_29]
  have hmem : forall x, x ∈ orPairs8s2.take 58000 ↔ x ∈ restRows8s2D.take 1676 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_29]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_29]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_30]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1702 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 31: the first 62000 literal rows dedup to the bank's first 1703 rows. -/
theorem baseTakeEq_31 : (orPairs8s2.take 62000).eraseDups = restRows8s2D.take 1703 := by
  have hdec : orPairs8s2.take 62000 = orPairs8s2.take 60000 ++ (orPairs8s2.drop 60000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 60000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_30]
  have hmem : forall x, x ∈ orPairs8s2.take 60000 ↔ x ∈ restRows8s2D.take 1702 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_30]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_30]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_31]
  exact (b5q_take_add (l := restRows8s2D) (m := 1702) (n := 1703 - 1702)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 32: the first 64000 literal rows dedup to the bank's first 1704 rows. -/
theorem baseTakeEq_32 : (orPairs8s2.take 64000).eraseDups = restRows8s2D.take 1704 := by
  have hdec : orPairs8s2.take 64000 = orPairs8s2.take 62000 ++ (orPairs8s2.drop 62000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 62000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_31]
  have hmem : forall x, x ∈ orPairs8s2.take 62000 ↔ x ∈ restRows8s2D.take 1703 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_31]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_31]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_32]
  exact (b5q_take_add (l := restRows8s2D) (m := 1703) (n := 1704 - 1703)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 33: the first 66000 literal rows dedup to the bank's first 1715 rows. -/
theorem baseTakeEq_33 : (orPairs8s2.take 66000).eraseDups = restRows8s2D.take 1715 := by
  have hdec : orPairs8s2.take 66000 = orPairs8s2.take 64000 ++ (orPairs8s2.drop 64000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 64000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_32]
  have hmem : forall x, x ∈ orPairs8s2.take 64000 ↔ x ∈ restRows8s2D.take 1704 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_32]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_32]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_33]
  exact (b5q_take_add (l := restRows8s2D) (m := 1704) (n := 1715 - 1704)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 34: the first 68000 literal rows dedup to the bank's first 1715 rows. -/
theorem baseTakeEq_34 : (orPairs8s2.take 68000).eraseDups = restRows8s2D.take 1715 := by
  have hdec : orPairs8s2.take 68000 = orPairs8s2.take 66000 ++ (orPairs8s2.drop 66000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 66000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_33]
  have hmem : forall x, x ∈ orPairs8s2.take 66000 ↔ x ∈ restRows8s2D.take 1715 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_33]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_33]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_34]
  exact (b5q_take_add (l := restRows8s2D) (m := 1715) (n := 1715 - 1715)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 35: the first 70000 literal rows dedup to the bank's first 1717 rows. -/
theorem baseTakeEq_35 : (orPairs8s2.take 70000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 70000 = orPairs8s2.take 68000 ++ (orPairs8s2.drop 68000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 68000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_34]
  have hmem : forall x, x ∈ orPairs8s2.take 68000 ↔ x ∈ restRows8s2D.take 1715 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_34]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_34]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_35]
  exact (b5q_take_add (l := restRows8s2D) (m := 1715) (n := 1717 - 1715)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 36: the first 72000 literal rows dedup to the bank's first 1717 rows. -/
theorem baseTakeEq_36 : (orPairs8s2.take 72000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 72000 = orPairs8s2.take 70000 ++ (orPairs8s2.drop 70000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 70000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_35]
  have hmem : forall x, x ∈ orPairs8s2.take 70000 ↔ x ∈ restRows8s2D.take 1717 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_35]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_35]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_36]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 37: the first 74000 literal rows dedup to the bank's first 1717 rows. -/
theorem baseTakeEq_37 : (orPairs8s2.take 74000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 74000 = orPairs8s2.take 72000 ++ (orPairs8s2.drop 72000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 72000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_36]
  have hmem : forall x, x ∈ orPairs8s2.take 72000 ↔ x ∈ restRows8s2D.take 1717 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_36]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_36]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_37]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 38: the first 76000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_38 : (orPairs8s2.take 76000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76000 = orPairs8s2.take 74000 ++ (orPairs8s2.drop 74000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 74000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_37]
  have hmem : forall x, x ∈ orPairs8s2.take 74000 ↔ x ∈ restRows8s2D.take 1717 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_37]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_37]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_38]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1720 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 39: the first 78000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_39 : (orPairs8s2.take 78000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78000 = orPairs8s2.take 76000 ++ (orPairs8s2.drop 76000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 76000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_38]
  have hmem : forall x, x ∈ orPairs8s2.take 76000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_38]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_38]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_39]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 40: the first 80000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_40 : (orPairs8s2.take 80000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 80000 = orPairs8s2.take 78000 ++ (orPairs8s2.drop 78000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 78000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_39]
  have hmem : forall x, x ∈ orPairs8s2.take 78000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_39]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_39]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_40]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 41: the first 82000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_41 : (orPairs8s2.take 82000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 82000 = orPairs8s2.take 80000 ++ (orPairs8s2.drop 80000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 80000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_40]
  have hmem : forall x, x ∈ orPairs8s2.take 80000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_40]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_40]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_41]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 42: the first 84000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_42 : (orPairs8s2.take 84000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 84000 = orPairs8s2.take 82000 ++ (orPairs8s2.drop 82000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 82000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_41]
  have hmem : forall x, x ∈ orPairs8s2.take 82000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_41]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_41]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_42]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 43: the first 86000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_43 : (orPairs8s2.take 86000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 86000 = orPairs8s2.take 84000 ++ (orPairs8s2.drop 84000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 84000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_42]
  have hmem : forall x, x ∈ orPairs8s2.take 84000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_42]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_42]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_43]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 44: the first 88000 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_44 : (orPairs8s2.take 88000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 88000 = orPairs8s2.take 86000 ++ (orPairs8s2.drop 86000).take 2000 :=
    b5q_take_add (l := orPairs8s2) (m := 86000) (n := 2000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_43]
  have hmem : forall x, x ∈ orPairs8s2.take 86000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_43]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_43]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_44]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step 45: the first 88804 literal rows dedup to the bank's first 1720 rows. -/
theorem baseTakeEq_45 : (orPairs8s2.take 88804).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 88804 = orPairs8s2.take 88000 ++ (orPairs8s2.drop 88000).take 804 :=
    b5q_take_add (l := orPairs8s2) (m := 88000) (n := 804) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_44]
  have hmem : forall x, x ∈ orPairs8s2.take 88000 ↔ x ∈ restRows8s2D.take 1720 := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_44]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_44]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_45]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- THE BANK'S KERNEL CHECK (the LADDER's landing - no whole-dedup
decide anywhere: 45 bounded rung decides + this structural chain). -/
theorem restRows8s2D_eq : orPairs8s2.eraseDups = restRows8s2D := by
  have htake : orPairs8s2.take 88804 = orPairs8s2 := by
    rw [show 88804 = orPairs8s2.length from orPairs8s2_length.symm]
    exact List.take_length
  have htake2 : restRows8s2D.take 1720 = restRows8s2D := by
    rw [show 1720 = restRows8s2D.length from restRows8s2D_len.symm]
    exact List.take_length
  rw [← htake, ← htake2]
  exact baseTakeEq_45

end B5Q
