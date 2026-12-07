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
import LeanReceipts.B5QS2Datum8s2BaseCR1d1a
import LeanReceipts.BaseCTailBisect
import LeanReceipts.B5QS2Datum8s2BaseCSs2
import LeanReceipts.B5QS2Datum8s2BaseCSs3
import LeanReceipts.B5QS2Datum8s2BaseCSs4
import LeanReceipts.B5QS2Datum8s2BaseCSs5
import LeanReceipts.B5QS2Datum8s2BaseCSs6
import LeanReceipts.B5QS2Datum8s2BaseCSs7
import LeanReceipts.B5QS2Datum8s2BaseCSs8
import LeanReceipts.B5QS2Datum8s2BaseCSs9
import LeanReceipts.B5QS2Datum8s2BaseCSs10
import LeanReceipts.B5QS2Datum8s2BaseCSs11
import LeanReceipts.B5QS2Datum8s2BaseCSs12
import LeanReceipts.B5QS2Datum8s2BaseCSs13
import LeanReceipts.B5QS2Datum8s2BaseCSs14
import LeanReceipts.B5QS2Datum8s2BaseCSs15
import LeanReceipts.B5QS2Datum8s2BaseCSs16
import LeanReceipts.B5QS2Datum8s2BaseCSs17
import LeanReceipts.B5QS2Datum8s2BaseCSs18
import LeanReceipts.B5QS2Datum8s2BaseCSs19
import LeanReceipts.B5QS2Datum8s2BaseCSs20
import LeanReceipts.B5QS2Datum8s2BaseCSs21
import LeanReceipts.B5QS2Datum8s2BaseCSs22
import LeanReceipts.B5QS2Datum8s2BaseCSs23
import LeanReceipts.B5QS2Datum8s2BaseCSs24
import LeanReceipts.B5QS2Datum8s2BaseCSs25
import LeanReceipts.B5QS2Datum8s2BaseCSs26
import LeanReceipts.B5QS2Datum8s2BaseCSs27
import LeanReceipts.B5QS2Datum8s2BaseCSs28
import LeanReceipts.B5QS2Datum8s2BaseCSs29
import LeanReceipts.B5QS2Datum8s2BaseCR2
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


/-- The chain's step at [0, 4000). -/
theorem baseTakeEq_2 : (orPairs8s2.take 4000).eraseDups = restRows8s2D.take 639 := by
  have hdec : orPairs8s2.take 4000 = orPairs8s2.take 0 ++ (orPairs8s2.drop 0).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 0) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_1]
  have hmem : forall x, x ? orPairs8s2.take 0 ? x ? restRows8s2D.take 0 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_1]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_1]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_2]
  exact (b5q_take_add (l := restRows8s2D) (m := 0) (n := 639 - 0)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [2000, 6000). -/
theorem baseTakeEq_3 : (orPairs8s2.take 6000).eraseDups = restRows8s2D.take 828 := by
  have hdec : orPairs8s2.take 6000 = orPairs8s2.take 2000 ++ (orPairs8s2.drop 2000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 2000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_2]
  have hmem : forall x, x ? orPairs8s2.take 2000 ? x ? restRows8s2D.take 333 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_2]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_2]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_3]
  exact (b5q_take_add (l := restRows8s2D) (m := 333) (n := 828 - 333)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [4000, 8000). -/
theorem baseTakeEq_4 : (orPairs8s2.take 8000).eraseDups = restRows8s2D.take 972 := by
  have hdec : orPairs8s2.take 8000 = orPairs8s2.take 4000 ++ (orPairs8s2.drop 4000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 4000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_3]
  have hmem : forall x, x ? orPairs8s2.take 4000 ? x ? restRows8s2D.take 639 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_3]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_3]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_4]
  exact (b5q_take_add (l := restRows8s2D) (m := 639) (n := 972 - 639)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [6000, 10000). -/
theorem baseTakeEq_5 : (orPairs8s2.take 10000).eraseDups = restRows8s2D.take 1056 := by
  have hdec : orPairs8s2.take 10000 = orPairs8s2.take 6000 ++ (orPairs8s2.drop 6000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 6000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_4]
  have hmem : forall x, x ? orPairs8s2.take 6000 ? x ? restRows8s2D.take 828 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_4]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_4]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_5]
  exact (b5q_take_add (l := restRows8s2D) (m := 828) (n := 1056 - 828)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [8000, 12000). -/
theorem baseTakeEq_6 : (orPairs8s2.take 12000).eraseDups = restRows8s2D.take 1118 := by
  have hdec : orPairs8s2.take 12000 = orPairs8s2.take 8000 ++ (orPairs8s2.drop 8000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 8000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_5]
  have hmem : forall x, x ? orPairs8s2.take 8000 ? x ? restRows8s2D.take 972 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_5]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_5]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_6]
  exact (b5q_take_add (l := restRows8s2D) (m := 972) (n := 1118 - 972)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [10000, 14000). -/
theorem baseTakeEq_7 : (orPairs8s2.take 14000).eraseDups = restRows8s2D.take 1201 := by
  have hdec : orPairs8s2.take 14000 = orPairs8s2.take 10000 ++ (orPairs8s2.drop 10000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 10000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_6]
  have hmem : forall x, x ? orPairs8s2.take 10000 ? x ? restRows8s2D.take 1056 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_6]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_6]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_7]
  exact (b5q_take_add (l := restRows8s2D) (m := 1056) (n := 1201 - 1056)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [12000, 16000). -/
theorem baseTakeEq_8 : (orPairs8s2.take 16000).eraseDups = restRows8s2D.take 1212 := by
  have hdec : orPairs8s2.take 16000 = orPairs8s2.take 12000 ++ (orPairs8s2.drop 12000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 12000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_7]
  have hmem : forall x, x ? orPairs8s2.take 12000 ? x ? restRows8s2D.take 1118 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_7]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_7]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_8]
  exact (b5q_take_add (l := restRows8s2D) (m := 1118) (n := 1212 - 1118)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [14000, 18000). -/
theorem baseTakeEq_9 : (orPairs8s2.take 18000).eraseDups = restRows8s2D.take 1252 := by
  have hdec : orPairs8s2.take 18000 = orPairs8s2.take 14000 ++ (orPairs8s2.drop 14000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 14000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_8]
  have hmem : forall x, x ? orPairs8s2.take 14000 ? x ? restRows8s2D.take 1201 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_8]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_8]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_9]
  exact (b5q_take_add (l := restRows8s2D) (m := 1201) (n := 1252 - 1201)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [16000, 20000). -/
theorem baseTakeEq_10 : (orPairs8s2.take 20000).eraseDups = restRows8s2D.take 1283 := by
  have hdec : orPairs8s2.take 20000 = orPairs8s2.take 16000 ++ (orPairs8s2.drop 16000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 16000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_9]
  have hmem : forall x, x ? orPairs8s2.take 16000 ? x ? restRows8s2D.take 1212 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_9]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_9]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_10]
  exact (b5q_take_add (l := restRows8s2D) (m := 1212) (n := 1283 - 1212)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [18000, 22000). -/
theorem baseTakeEq_11 : (orPairs8s2.take 22000).eraseDups = restRows8s2D.take 1295 := by
  have hdec : orPairs8s2.take 22000 = orPairs8s2.take 18000 ++ (orPairs8s2.drop 18000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 18000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_10]
  have hmem : forall x, x ? orPairs8s2.take 18000 ? x ? restRows8s2D.take 1252 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_10]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_10]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_11]
  exact (b5q_take_add (l := restRows8s2D) (m := 1252) (n := 1295 - 1252)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [20000, 24000). -/
theorem baseTakeEq_12 : (orPairs8s2.take 24000).eraseDups = restRows8s2D.take 1382 := by
  have hdec : orPairs8s2.take 24000 = orPairs8s2.take 20000 ++ (orPairs8s2.drop 20000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 20000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_11]
  have hmem : forall x, x ? orPairs8s2.take 20000 ? x ? restRows8s2D.take 1283 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_11]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_11]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_12]
  exact (b5q_take_add (l := restRows8s2D) (m := 1283) (n := 1382 - 1283)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [22000, 26000). -/
theorem baseTakeEq_13 : (orPairs8s2.take 26000).eraseDups = restRows8s2D.take 1426 := by
  have hdec : orPairs8s2.take 26000 = orPairs8s2.take 22000 ++ (orPairs8s2.drop 22000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 22000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_12]
  have hmem : forall x, x ? orPairs8s2.take 22000 ? x ? restRows8s2D.take 1295 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_12]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_12]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_13]
  exact (b5q_take_add (l := restRows8s2D) (m := 1295) (n := 1426 - 1295)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [24000, 28000). -/
theorem baseTakeEq_14 : (orPairs8s2.take 28000).eraseDups = restRows8s2D.take 1451 := by
  have hdec : orPairs8s2.take 28000 = orPairs8s2.take 24000 ++ (orPairs8s2.drop 24000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 24000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_13]
  have hmem : forall x, x ? orPairs8s2.take 24000 ? x ? restRows8s2D.take 1382 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_13]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_13]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_14]
  exact (b5q_take_add (l := restRows8s2D) (m := 1382) (n := 1451 - 1382)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [26000, 30000). -/
theorem baseTakeEq_15 : (orPairs8s2.take 30000).eraseDups = restRows8s2D.take 1495 := by
  have hdec : orPairs8s2.take 30000 = orPairs8s2.take 26000 ++ (orPairs8s2.drop 26000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 26000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_14]
  have hmem : forall x, x ? orPairs8s2.take 26000 ? x ? restRows8s2D.take 1426 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_14]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_14]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_15]
  exact (b5q_take_add (l := restRows8s2D) (m := 1426) (n := 1495 - 1426)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [28000, 32000). -/
theorem baseTakeEq_16 : (orPairs8s2.take 32000).eraseDups = restRows8s2D.take 1524 := by
  have hdec : orPairs8s2.take 32000 = orPairs8s2.take 28000 ++ (orPairs8s2.drop 28000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 28000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_15]
  have hmem : forall x, x ? orPairs8s2.take 28000 ? x ? restRows8s2D.take 1451 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_15]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_15]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_16]
  exact (b5q_take_add (l := restRows8s2D) (m := 1451) (n := 1524 - 1451)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [30000, 34000). -/
theorem baseTakeEq_17 : (orPairs8s2.take 34000).eraseDups = restRows8s2D.take 1537 := by
  have hdec : orPairs8s2.take 34000 = orPairs8s2.take 30000 ++ (orPairs8s2.drop 30000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 30000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_16]
  have hmem : forall x, x ? orPairs8s2.take 30000 ? x ? restRows8s2D.take 1495 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_16]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_16]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_17]
  exact (b5q_take_add (l := restRows8s2D) (m := 1495) (n := 1537 - 1495)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [32000, 36000). -/
theorem baseTakeEq_18 : (orPairs8s2.take 36000).eraseDups = restRows8s2D.take 1552 := by
  have hdec : orPairs8s2.take 36000 = orPairs8s2.take 32000 ++ (orPairs8s2.drop 32000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 32000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_17]
  have hmem : forall x, x ? orPairs8s2.take 32000 ? x ? restRows8s2D.take 1524 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_17]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_17]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_18]
  exact (b5q_take_add (l := restRows8s2D) (m := 1524) (n := 1552 - 1524)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [34000, 38000). -/
theorem baseTakeEq_19 : (orPairs8s2.take 38000).eraseDups = restRows8s2D.take 1590 := by
  have hdec : orPairs8s2.take 38000 = orPairs8s2.take 34000 ++ (orPairs8s2.drop 34000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 34000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_18]
  have hmem : forall x, x ? orPairs8s2.take 34000 ? x ? restRows8s2D.take 1537 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_18]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_18]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_19]
  exact (b5q_take_add (l := restRows8s2D) (m := 1537) (n := 1590 - 1537)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [36000, 40000). -/
theorem baseTakeEq_20 : (orPairs8s2.take 40000).eraseDups = restRows8s2D.take 1627 := by
  have hdec : orPairs8s2.take 40000 = orPairs8s2.take 36000 ++ (orPairs8s2.drop 36000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 36000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_19]
  have hmem : forall x, x ? orPairs8s2.take 36000 ? x ? restRows8s2D.take 1552 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_19]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_19]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_20]
  exact (b5q_take_add (l := restRows8s2D) (m := 1552) (n := 1627 - 1552)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [38000, 42000). -/
theorem baseTakeEq_21 : (orPairs8s2.take 42000).eraseDups = restRows8s2D.take 1642 := by
  have hdec : orPairs8s2.take 42000 = orPairs8s2.take 38000 ++ (orPairs8s2.drop 38000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 38000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_20]
  have hmem : forall x, x ? orPairs8s2.take 38000 ? x ? restRows8s2D.take 1590 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_20]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_20]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_21]
  exact (b5q_take_add (l := restRows8s2D) (m := 1590) (n := 1642 - 1590)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [40000, 44000). -/
theorem baseTakeEq_22 : (orPairs8s2.take 44000).eraseDups = restRows8s2D.take 1663 := by
  have hdec : orPairs8s2.take 44000 = orPairs8s2.take 40000 ++ (orPairs8s2.drop 40000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 40000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_21]
  have hmem : forall x, x ? orPairs8s2.take 40000 ? x ? restRows8s2D.take 1627 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_21]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_21]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_22]
  exact (b5q_take_add (l := restRows8s2D) (m := 1627) (n := 1663 - 1627)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [42000, 46000). -/
theorem baseTakeEq_23 : (orPairs8s2.take 46000).eraseDups = restRows8s2D.take 1673 := by
  have hdec : orPairs8s2.take 46000 = orPairs8s2.take 42000 ++ (orPairs8s2.drop 42000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 42000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_22]
  have hmem : forall x, x ? orPairs8s2.take 42000 ? x ? restRows8s2D.take 1642 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_22]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_22]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_23]
  exact (b5q_take_add (l := restRows8s2D) (m := 1642) (n := 1673 - 1642)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [44000, 48000). -/
theorem baseTakeEq_24 : (orPairs8s2.take 48000).eraseDups = restRows8s2D.take 1675 := by
  have hdec : orPairs8s2.take 48000 = orPairs8s2.take 44000 ++ (orPairs8s2.drop 44000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 44000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_23]
  have hmem : forall x, x ? orPairs8s2.take 44000 ? x ? restRows8s2D.take 1663 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_23]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_23]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_24]
  exact (b5q_take_add (l := restRows8s2D) (m := 1663) (n := 1675 - 1663)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [46000, 50000). -/
theorem baseTakeEq_25 : (orPairs8s2.take 50000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 50000 = orPairs8s2.take 46000 ++ (orPairs8s2.drop 46000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 46000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_24]
  have hmem : forall x, x ? orPairs8s2.take 46000 ? x ? restRows8s2D.take 1673 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_24]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_24]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_25]
  exact (b5q_take_add (l := restRows8s2D) (m := 1673) (n := 1676 - 1673)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [48000, 52000). -/
theorem baseTakeEq_26 : (orPairs8s2.take 52000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 52000 = orPairs8s2.take 48000 ++ (orPairs8s2.drop 48000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 48000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_25]
  have hmem : forall x, x ? orPairs8s2.take 48000 ? x ? restRows8s2D.take 1675 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_25]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_25]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_26]
  exact (b5q_take_add (l := restRows8s2D) (m := 1675) (n := 1676 - 1675)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [50000, 54000). -/
theorem baseTakeEq_27 : (orPairs8s2.take 54000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 54000 = orPairs8s2.take 50000 ++ (orPairs8s2.drop 50000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 50000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_26]
  have hmem : forall x, x ? orPairs8s2.take 50000 ? x ? restRows8s2D.take 1676 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_26]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_26]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_27]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [52000, 56000). -/
theorem baseTakeEq_28 : (orPairs8s2.take 56000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 56000 = orPairs8s2.take 52000 ++ (orPairs8s2.drop 52000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 52000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_27]
  have hmem : forall x, x ? orPairs8s2.take 52000 ? x ? restRows8s2D.take 1676 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_27]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_27]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_28]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [54000, 58000). -/
theorem baseTakeEq_29 : (orPairs8s2.take 58000).eraseDups = restRows8s2D.take 1676 := by
  have hdec : orPairs8s2.take 58000 = orPairs8s2.take 54000 ++ (orPairs8s2.drop 54000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 54000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_28]
  have hmem : forall x, x ? orPairs8s2.take 54000 ? x ? restRows8s2D.take 1676 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_28]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_28]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_29]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1676 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [56000, 60000). -/
theorem baseTakeEq_30 : (orPairs8s2.take 60000).eraseDups = restRows8s2D.take 1702 := by
  have hdec : orPairs8s2.take 60000 = orPairs8s2.take 56000 ++ (orPairs8s2.drop 56000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 56000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_29]
  have hmem : forall x, x ? orPairs8s2.take 56000 ? x ? restRows8s2D.take 1676 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_29]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_29]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_30]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1702 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [58000, 62000). -/
theorem baseTakeEq_31 : (orPairs8s2.take 62000).eraseDups = restRows8s2D.take 1703 := by
  have hdec : orPairs8s2.take 62000 = orPairs8s2.take 58000 ++ (orPairs8s2.drop 58000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 58000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_30]
  have hmem : forall x, x ? orPairs8s2.take 58000 ? x ? restRows8s2D.take 1676 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_30]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_30]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_31]
  exact (b5q_take_add (l := restRows8s2D) (m := 1676) (n := 1703 - 1676)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [60000, 64000). -/
theorem baseTakeEq_32 : (orPairs8s2.take 64000).eraseDups = restRows8s2D.take 1704 := by
  have hdec : orPairs8s2.take 64000 = orPairs8s2.take 60000 ++ (orPairs8s2.drop 60000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 60000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_31]
  have hmem : forall x, x ? orPairs8s2.take 60000 ? x ? restRows8s2D.take 1702 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_31]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_31]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_32]
  exact (b5q_take_add (l := restRows8s2D) (m := 1702) (n := 1704 - 1702)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [62000, 66000). -/
theorem baseTakeEq_33 : (orPairs8s2.take 66000).eraseDups = restRows8s2D.take 1715 := by
  have hdec : orPairs8s2.take 66000 = orPairs8s2.take 62000 ++ (orPairs8s2.drop 62000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 62000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_32]
  have hmem : forall x, x ? orPairs8s2.take 62000 ? x ? restRows8s2D.take 1703 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_32]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_32]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_33]
  exact (b5q_take_add (l := restRows8s2D) (m := 1703) (n := 1715 - 1703)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [64000, 68000). -/
theorem baseTakeEq_34 : (orPairs8s2.take 68000).eraseDups = restRows8s2D.take 1715 := by
  have hdec : orPairs8s2.take 68000 = orPairs8s2.take 64000 ++ (orPairs8s2.drop 64000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 64000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_33]
  have hmem : forall x, x ? orPairs8s2.take 64000 ? x ? restRows8s2D.take 1704 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_33]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_33]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_34]
  exact (b5q_take_add (l := restRows8s2D) (m := 1704) (n := 1715 - 1704)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [66000, 70000). -/
theorem baseTakeEq_35 : (orPairs8s2.take 70000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 70000 = orPairs8s2.take 66000 ++ (orPairs8s2.drop 66000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 66000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_34]
  have hmem : forall x, x ? orPairs8s2.take 66000 ? x ? restRows8s2D.take 1715 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_34]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_34]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_35]
  exact (b5q_take_add (l := restRows8s2D) (m := 1715) (n := 1717 - 1715)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [68000, 72000). -/
theorem baseTakeEq_36 : (orPairs8s2.take 72000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 72000 = orPairs8s2.take 68000 ++ (orPairs8s2.drop 68000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 68000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_35]
  have hmem : forall x, x ? orPairs8s2.take 68000 ? x ? restRows8s2D.take 1715 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_35]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_35]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_36]
  exact (b5q_take_add (l := restRows8s2D) (m := 1715) (n := 1717 - 1715)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [70000, 74000). -/
theorem baseTakeEq_37 : (orPairs8s2.take 74000).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 74000 = orPairs8s2.take 70000 ++ (orPairs8s2.drop 70000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 70000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_36]
  have hmem : forall x, x ? orPairs8s2.take 70000 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_36]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_36]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_37]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [72000, 74200). -/
theorem baseTakeEqS_0 : (orPairs8s2.take 74200).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 74200 = orPairs8s2.take 72000 ++ (orPairs8s2.drop 72000).take 2200 :=
    b5q_take_add (l := orPairs8s2) (m := 72000) (n := 2200) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_37]
  have hmem : forall x, x ? orPairs8s2.take 72000 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_37]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_37]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [bisect_S0]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [74000, 74400). -/
theorem baseTakeEqS_1 : (orPairs8s2.take 74400).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 74400 = orPairs8s2.take 74000 ++ (orPairs8s2.drop 74000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 74000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_0]
  have hmem : forall x, x ? orPairs8s2.take 74000 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_0]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_0]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [bisect_S1]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [74200, 74600). -/
theorem baseTakeEqS_2 : (orPairs8s2.take 74600).eraseDups = restRows8s2D.take 1717 := by
  have hdec : orPairs8s2.take 74600 = orPairs8s2.take 74200 ++ (orPairs8s2.drop 74200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 74200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_1]
  have hmem : forall x, x ? orPairs8s2.take 74200 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_1]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_1]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_2]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1717 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [74400, 74800). -/
theorem baseTakeEqS_3 : (orPairs8s2.take 74800).eraseDups = restRows8s2D.take 1719 := by
  have hdec : orPairs8s2.take 74800 = orPairs8s2.take 74400 ++ (orPairs8s2.drop 74400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 74400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_2]
  have hmem : forall x, x ? orPairs8s2.take 74400 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_2]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_2]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_3]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1719 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [74600, 75000). -/
theorem baseTakeEqS_4 : (orPairs8s2.take 75000).eraseDups = restRows8s2D.take 1719 := by
  have hdec : orPairs8s2.take 75000 = orPairs8s2.take 74600 ++ (orPairs8s2.drop 74600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 74600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_3]
  have hmem : forall x, x ? orPairs8s2.take 74600 ? x ? restRows8s2D.take 1717 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_3]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_3]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_4]
  exact (b5q_take_add (l := restRows8s2D) (m := 1717) (n := 1719 - 1717)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [74800, 75200). -/
theorem baseTakeEqS_5 : (orPairs8s2.take 75200).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 75200 = orPairs8s2.take 74800 ++ (orPairs8s2.drop 74800).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 74800) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_4]
  have hmem : forall x, x ? orPairs8s2.take 74800 ? x ? restRows8s2D.take 1719 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_4]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_4]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_5]
  exact (b5q_take_add (l := restRows8s2D) (m := 1719) (n := 1720 - 1719)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [75000, 75400). -/
theorem baseTakeEqS_6 : (orPairs8s2.take 75400).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 75400 = orPairs8s2.take 75000 ++ (orPairs8s2.drop 75000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 75000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_5]
  have hmem : forall x, x ? orPairs8s2.take 75000 ? x ? restRows8s2D.take 1719 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_5]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_5]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_6]
  exact (b5q_take_add (l := restRows8s2D) (m := 1719) (n := 1720 - 1719)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [75200, 75600). -/
theorem baseTakeEqS_7 : (orPairs8s2.take 75600).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 75600 = orPairs8s2.take 75200 ++ (orPairs8s2.drop 75200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 75200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_6]
  have hmem : forall x, x ? orPairs8s2.take 75200 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_6]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_6]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_7]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [75400, 75800). -/
theorem baseTakeEqS_8 : (orPairs8s2.take 75800).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 75800 = orPairs8s2.take 75400 ++ (orPairs8s2.drop 75400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 75400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_7]
  have hmem : forall x, x ? orPairs8s2.take 75400 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_7]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_7]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_8]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [75600, 76000). -/
theorem baseTakeEqS_9 : (orPairs8s2.take 76000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76000 = orPairs8s2.take 75600 ++ (orPairs8s2.drop 75600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 75600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_8]
  have hmem : forall x, x ? orPairs8s2.take 75600 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_8]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_8]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_9]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [75800, 76200). -/
theorem baseTakeEqS_10 : (orPairs8s2.take 76200).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76200 = orPairs8s2.take 75800 ++ (orPairs8s2.drop 75800).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 75800) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_9]
  have hmem : forall x, x ? orPairs8s2.take 75800 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_9]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_9]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_10]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [76000, 76400). -/
theorem baseTakeEqS_11 : (orPairs8s2.take 76400).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76400 = orPairs8s2.take 76000 ++ (orPairs8s2.drop 76000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 76000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_10]
  have hmem : forall x, x ? orPairs8s2.take 76000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_10]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_10]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_11]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [76200, 76600). -/
theorem baseTakeEqS_12 : (orPairs8s2.take 76600).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76600 = orPairs8s2.take 76200 ++ (orPairs8s2.drop 76200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 76200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_11]
  have hmem : forall x, x ? orPairs8s2.take 76200 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_11]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_11]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_12]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [76400, 76800). -/
theorem baseTakeEqS_13 : (orPairs8s2.take 76800).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 76800 = orPairs8s2.take 76400 ++ (orPairs8s2.drop 76400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 76400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_12]
  have hmem : forall x, x ? orPairs8s2.take 76400 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_12]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_12]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_13]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [76600, 77000). -/
theorem baseTakeEqS_14 : (orPairs8s2.take 77000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 77000 = orPairs8s2.take 76600 ++ (orPairs8s2.drop 76600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 76600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_13]
  have hmem : forall x, x ? orPairs8s2.take 76600 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_13]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_13]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_14]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [76800, 77200). -/
theorem baseTakeEqS_15 : (orPairs8s2.take 77200).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 77200 = orPairs8s2.take 76800 ++ (orPairs8s2.drop 76800).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 76800) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_14]
  have hmem : forall x, x ? orPairs8s2.take 76800 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_14]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_14]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_15]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [77000, 77400). -/
theorem baseTakeEqS_16 : (orPairs8s2.take 77400).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 77400 = orPairs8s2.take 77000 ++ (orPairs8s2.drop 77000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 77000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_15]
  have hmem : forall x, x ? orPairs8s2.take 77000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_15]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_15]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_16]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [77200, 77600). -/
theorem baseTakeEqS_17 : (orPairs8s2.take 77600).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 77600 = orPairs8s2.take 77200 ++ (orPairs8s2.drop 77200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 77200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_16]
  have hmem : forall x, x ? orPairs8s2.take 77200 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_16]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_16]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_17]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [77400, 77800). -/
theorem baseTakeEqS_18 : (orPairs8s2.take 77800).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 77800 = orPairs8s2.take 77400 ++ (orPairs8s2.drop 77400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 77400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_17]
  have hmem : forall x, x ? orPairs8s2.take 77400 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_17]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_17]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_18]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [77600, 78000). -/
theorem baseTakeEqS_19 : (orPairs8s2.take 78000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78000 = orPairs8s2.take 77600 ++ (orPairs8s2.drop 77600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 77600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_18]
  have hmem : forall x, x ? orPairs8s2.take 77600 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_18]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_18]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_19]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [77800, 78200). -/
theorem baseTakeEqS_20 : (orPairs8s2.take 78200).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78200 = orPairs8s2.take 77800 ++ (orPairs8s2.drop 77800).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 77800) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_19]
  have hmem : forall x, x ? orPairs8s2.take 77800 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_19]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_19]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_20]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [78000, 78400). -/
theorem baseTakeEqS_21 : (orPairs8s2.take 78400).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78400 = orPairs8s2.take 78000 ++ (orPairs8s2.drop 78000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 78000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_20]
  have hmem : forall x, x ? orPairs8s2.take 78000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_20]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_20]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_21]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [78200, 78600). -/
theorem baseTakeEqS_22 : (orPairs8s2.take 78600).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78600 = orPairs8s2.take 78200 ++ (orPairs8s2.drop 78200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 78200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_21]
  have hmem : forall x, x ? orPairs8s2.take 78200 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_21]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_21]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_22]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [78400, 78800). -/
theorem baseTakeEqS_23 : (orPairs8s2.take 78800).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 78800 = orPairs8s2.take 78400 ++ (orPairs8s2.drop 78400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 78400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_22]
  have hmem : forall x, x ? orPairs8s2.take 78400 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_22]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_22]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_23]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [78600, 79000). -/
theorem baseTakeEqS_24 : (orPairs8s2.take 79000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 79000 = orPairs8s2.take 78600 ++ (orPairs8s2.drop 78600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 78600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_23]
  have hmem : forall x, x ? orPairs8s2.take 78600 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_23]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_23]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_24]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [78800, 79200). -/
theorem baseTakeEqS_25 : (orPairs8s2.take 79200).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 79200 = orPairs8s2.take 78800 ++ (orPairs8s2.drop 78800).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 78800) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_24]
  have hmem : forall x, x ? orPairs8s2.take 78800 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_24]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_24]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_25]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [79000, 79400). -/
theorem baseTakeEqS_26 : (orPairs8s2.take 79400).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 79400 = orPairs8s2.take 79000 ++ (orPairs8s2.drop 79000).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 79000) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_25]
  have hmem : forall x, x ? orPairs8s2.take 79000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_25]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_25]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_26]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [79200, 79600). -/
theorem baseTakeEqS_27 : (orPairs8s2.take 79600).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 79600 = orPairs8s2.take 79200 ++ (orPairs8s2.drop 79200).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 79200) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_26]
  have hmem : forall x, x ? orPairs8s2.take 79200 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_26]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_26]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_27]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [79400, 79800). -/
theorem baseTakeEqS_28 : (orPairs8s2.take 79800).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 79800 = orPairs8s2.take 79400 ++ (orPairs8s2.drop 79400).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 79400) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_27]
  have hmem : forall x, x ? orPairs8s2.take 79400 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_27]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_27]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_28]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [79600, 80000). -/
theorem baseTakeEqS_29 : (orPairs8s2.take 80000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 80000 = orPairs8s2.take 79600 ++ (orPairs8s2.drop 79600).take 400 :=
    b5q_take_add (l := orPairs8s2) (m := 79600) (n := 400) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_28]
  have hmem : forall x, x ? orPairs8s2.take 79600 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_28]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_28]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRungS_29]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [79800, 82000). -/
theorem baseTakeEq_41 : (orPairs8s2.take 82000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 82000 = orPairs8s2.take 79800 ++ (orPairs8s2.drop 79800).take 2200 :=
    b5q_take_add (l := orPairs8s2) (m := 79800) (n := 2200) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEqS_29]
  have hmem : forall x, x ? orPairs8s2.take 79800 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEqS_29]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEqS_29]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_41]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [80000, 84000). -/
theorem baseTakeEq_42 : (orPairs8s2.take 84000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 84000 = orPairs8s2.take 80000 ++ (orPairs8s2.drop 80000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 80000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_41]
  have hmem : forall x, x ? orPairs8s2.take 80000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_41]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_41]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_42]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [82000, 86000). -/
theorem baseTakeEq_43 : (orPairs8s2.take 86000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 86000 = orPairs8s2.take 82000 ++ (orPairs8s2.drop 82000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 82000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_42]
  have hmem : forall x, x ? orPairs8s2.take 82000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_42]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_42]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_43]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [84000, 88000). -/
theorem baseTakeEq_44 : (orPairs8s2.take 88000).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 88000 = orPairs8s2.take 84000 ++ (orPairs8s2.drop 84000).take 4000 :=
    b5q_take_add (l := orPairs8s2) (m := 84000) (n := 4000) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_43]
  have hmem : forall x, x ? orPairs8s2.take 84000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_43]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_43]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_44]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm


/-- The chain's step at [86000, 88804). -/
theorem baseTakeEq_45 : (orPairs8s2.take 88804).eraseDups = restRows8s2D.take 1720 := by
  have hdec : orPairs8s2.take 88804 = orPairs8s2.take 86000 ++ (orPairs8s2.drop 86000).take 2804 :=
    b5q_take_add (l := orPairs8s2) (m := 86000) (n := 2804) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_44]
  have hmem : forall x, x ? orPairs8s2.take 86000 ? x ? restRows8s2D.take 1720 := by
    intro x
    constructor
    ? intro hx
      rw [? baseTakeEq_44]
      exact List.mem_eraseDups.mpr hx
    ? intro hx
      rw [baseTakeEq_44]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_45]
  exact (b5q_take_add (l := restRows8s2D) (m := 1720) (n := 1720 - 1720)
    (by rw [restRows8s2D_len]; omega)).symm

/-- THE BANK'S KERNEL CHECK (the LADDER's landing - no whole-dedup
decide anywhere: the bounded rung decides + this structural chain). -/
theorem restRows8s2D_eq : orPairs8s2.eraseDups = restRows8s2D := by
  have htake : orPairs8s2.take 88804 = orPairs8s2 := by
    rw [show 88804 = orPairs8s2.length from orPairs8s2_length.symm]
    exact List.take_length
  have htake2 : restRows8s2D.take 1720 = restRows8s2D := by
    rw [show 1720 = restRows8s2D.length from restRows8s2D_len.symm]
    exact List.take_length
  rw [? htake, ? htake2]
  exact baseTakeEq_45

end B5Q
