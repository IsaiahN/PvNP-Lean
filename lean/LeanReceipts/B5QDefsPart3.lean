import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5f
import LeanReceipts.Block5j
import LeanReceipts.Block5l
import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDefsPart0
import LeanReceipts.B5QDefsPart1
import LeanReceipts.B5QDefsPart2

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem F6s3idx_c0_len : F6s3idx_c0.length = 2000 := by decide
theorem F6s3idx_c1_len : F6s3idx_c1.length = 2000 := by decide
theorem F6s3idx_c2_len : F6s3idx_c2.length = 2000 := by decide
theorem F6s3idx_c3_len : F6s3idx_c3.length = 2000 := by decide
theorem F6s3idx_c4_len : F6s3idx_c4.length = 2000 := by decide
theorem F6s3idx_c5_len : F6s3idx_c5.length = 2000 := by decide
theorem F6s3idx_c6_len : F6s3idx_c6.length = 2000 := by decide
theorem F6s3idx_c7_len : F6s3idx_c7.length = 2000 := by decide
theorem F6s3idx_c8_len : F6s3idx_c8.length = 2000 := by decide
theorem F6s3idx_c9_len : F6s3idx_c9.length = 2000 := by decide
theorem F6s3idx_c10_len : F6s3idx_c10.length = 2000 := by decide
theorem F6s3idx_c11_len : F6s3idx_c11.length = 2000 := by decide
theorem F6s3idx_c12_len : F6s3idx_c12.length = 2000 := by decide
theorem F6s3idx_c13_len : F6s3idx_c13.length = 2000 := by decide
theorem F6s3idx_c14_len : F6s3idx_c14.length = 2000 := by decide
theorem F6s3idx_c15_len : F6s3idx_c15.length = 2000 := by decide
theorem F6s3idx_c16_len : F6s3idx_c16.length = 2000 := by decide
theorem F6s3idx_c17_len : F6s3idx_c17.length = 2000 := by decide
theorem F6s3idx_c18_len : F6s3idx_c18.length = 2000 := by decide
theorem F6s3idx_c19_len : F6s3idx_c19.length = 2000 := by decide
theorem F6s3idx_c20_len : F6s3idx_c20.length = 2000 := by decide
theorem F6s3idx_c21_len : F6s3idx_c21.length = 2000 := by decide
theorem F6s3idx_c22_len : F6s3idx_c22.length = 2000 := by decide
theorem F6s3idx_c23_len : F6s3idx_c23.length = 792 := by decide

theorem F6s3_len : F6s3idx.length = 46792 := by
  rw [F6s3idx]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  rw [List.length_append]
  -- the sum: F6s3idx_c0.length + F6s3idx_c1.length + F6s3idx_c2.length + F6s3idx_c3.length + F6s3idx_c4.length + F6s3idx_c5.length + F6s3idx_c6.length + F6s3idx_c7.length + F6s3idx_c8.length + F6s3idx_c9.length + F6s3idx_c10.length + F6s3idx_c11.length + F6s3idx_c12.length + F6s3idx_c13.length + F6s3idx_c14.length + F6s3idx_c15.length + F6s3idx_c16.length + F6s3idx_c17.length + F6s3idx_c18.length + F6s3idx_c19.length + F6s3idx_c20.length + F6s3idx_c21.length + F6s3idx_c22.length + F6s3idx_c23.length
  rw [F6s3idx_c0_len]
  rw [F6s3idx_c1_len]
  rw [F6s3idx_c2_len]
  rw [F6s3idx_c3_len]
  rw [F6s3idx_c4_len]
  rw [F6s3idx_c5_len]
  rw [F6s3idx_c6_len]
  rw [F6s3idx_c7_len]
  rw [F6s3idx_c8_len]
  rw [F6s3idx_c9_len]
  rw [F6s3idx_c10_len]
  rw [F6s3idx_c11_len]
  rw [F6s3idx_c12_len]
  rw [F6s3idx_c13_len]
  rw [F6s3idx_c14_len]
  rw [F6s3idx_c15_len]
  rw [F6s3idx_c16_len]
  rw [F6s3idx_c17_len]
  rw [F6s3idx_c18_len]
  rw [F6s3idx_c19_len]
  rw [F6s3idx_c20_len]
  rw [F6s3idx_c21_len]
  rw [F6s3idx_c22_len]
  rw [F6s3idx_c23_len]
  -- the sum: F6s3idx_c0.length + F6s3idx_c1.length + F6s3idx_c2.length + F6s3idx_c3.length + F6s3idx_c4.length + F6s3idx_c5.length + F6s3idx_c6.length + F6s3idx_c7.length + F6s3idx_c8.length + F6s3idx_c9.length + F6s3idx_c10.length + F6s3idx_c11.length + F6s3idx_c12.length + F6s3idx_c13.length + F6s3idx_c14.length + F6s3idx_c15.length + F6s3idx_c16.length + F6s3idx_c17.length + F6s3idx_c18.length + F6s3idx_c19.length + F6s3idx_c20.length + F6s3idx_c21.length + F6s3idx_c22.length + F6s3idx_c23.length = 46792


/-- The n = 6 s = 3 rest class (the syntactic richSize-3 OR-circuits over the
census class — the quantifier's domain for the window lift; the instrument's
PADDED pool's class is its OR-function dedup, the banked padding closure). -/
def restOf6s3 (e : Nat × Nat × Nat) : Ac0Rich :=
  Ac0Rich.mk [atG censusClass6 e.1, atG censusClass6 e.2.1, atG censusClass6 e.2.2]

def restClass6s3 : List Ac0Rich :=
  (List.range censusClass6.length).flatMap (fun i =>
    (List.range censusClass6.length).flatMap (fun j =>
      (List.range censusClass6.length).map (fun k => restOf6s3 (i, j, k))))

/-- The emitted pairs' per-pair DATUM (b) at n = 6 s = 3, kernel-checked. -/

def F6s3_err : Bool := Fpairs6s3.all (fun pr =>
  evalRich (pairCirc pr.1 pr.2) p6 == true)

def F6s3_sound : Bool := Fpairs6s3.all (fun pr =>
  (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))

/-- **THE EMITTED (F)-CLASS at n = 8 s = 3** (40 pairs — the banked N,
reproduced; every pair errs at the entering point, dodge = 0). -/
def F8s3idx : List (Nat × Nat × Nat × Nat) :=
    [(14, 43, 200, 218), (14, 43, 196, 218), (43, 14, 196, 218), (43, 14, 200, 218), (43, 196, 218, 268), (43, 200, 218, 268), (43, 196, 218, 276), (43, 200, 218, 276), (43, 196, 218, 277), (43, 200, 218, 277), (43, 196, 218, 280), (43, 200, 218, 280), (196, 14, 43, 218), (196, 43, 218, 268), (196, 43, 218, 276), (196, 43, 218, 277), (196, 43, 218, 280), (200, 14, 43, 218), (200, 43, 218, 268), (200, 43, 218, 276), (200, 43, 218, 277), (200, 43, 218, 280), (218, 14, 43, 200), (218, 14, 43, 196), (218, 43, 200, 268), (218, 43, 196, 268), (218, 43, 200, 276), (218, 43, 196, 276), (218, 43, 200, 277), (218, 43, 196, 277), (218, 43, 200, 280), (218, 43, 196, 280), (268, 43, 200, 218), (268, 43, 196, 218), (276, 43, 200, 218), (276, 43, 196, 218), (277, 43, 200, 218), (277, 43, 196, 218), (280, 43, 200, 218), (280, 43, 196, 218)]

def Fhead8s3 (e : Nat × Nat × Nat × Nat) : MidRich := atG censusClass8 e.1

def Frest8s3 (e : Nat × Nat × Nat × Nat) : Ac0Rich :=
  Ac0Rich.mk [atG censusClass8 e.2.1, atG censusClass8 e.2.2.1,
    atG censusClass8 e.2.2.2]

def Fpairs8s3 : List (MidRich × Ac0Rich) :=
  F8s3idx.map (fun e => (Fhead8s3 e, Frest8s3 e))

theorem F8s3_len : F8s3idx.length = 40 := by decide

/-- The n = 8 rest classes (the syntactic quantifier domains for the window
lifts; the instrument's PADDED pools' classes are their OR-function dedups —
the banked padding closure). -/
def restOf8s2 (e : Nat × Nat) : Ac0Rich :=
  Ac0Rich.mk [atG censusClass8 e.1, atG censusClass8 e.2]

def restClass8s2 : List Ac0Rich :=
  (List.range censusClass8.length).flatMap (fun i =>
    (List.range censusClass8.length).map (fun j => restOf8s2 (i, j)))

def restOf8s3 (e : Nat × Nat × Nat) : Ac0Rich :=
  Ac0Rich.mk [atG censusClass8 e.1, atG censusClass8 e.2.1, atG censusClass8 e.2.2]

def restClass8s3 : List Ac0Rich :=
  (List.range censusClass8.length).flatMap (fun i =>
    (List.range censusClass8.length).flatMap (fun j =>
      (List.range censusClass8.length).map (fun k => restOf8s3 (i, j, k))))

/-- The emitted pairs' per-pair DATUM (b) at n = 8 s = 3, kernel-checked. -/

def F8s3_err : Bool := Fpairs8s3.all (fun pr =>
  evalRich (pairCirc pr.1 pr.2) p8 == true)

theorem F8s3_err_true : F8s3_err = true := by decide

def F8s3_sound : Bool := Fpairs8s3.all (fun pr =>
  (List.range 15).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert8s3.getD k []) == atB certLab8s3 k))

theorem F8s3_sound_true : F8s3_sound = true := by decide

/-- **THE VACUITY at n = 8 s = 2 (the banked datum, SINGLE heads):** the emitted
(F)-class is EMPTY — the census product's cert-correct class is empty at this
rung (the instrument's exact enumeration; PADDED × SINGLE N = 0). -/
def F8s2idx : List (Nat × Nat) := []

def Fpairs8s2 : List (MidRich × Ac0Rich) := []

theorem F8s2_len : F8s2idx.length = 0 := by decide


end B5Q
