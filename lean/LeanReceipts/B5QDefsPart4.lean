import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDefsPart0.lean
import LeanReceipts.B5QDefsPart1.lean
import LeanReceipts.B5QDefsPart2.lean
import LeanReceipts.B5QDefsPart3.lean

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def Fhead8s3 (e : Nat × Nat × Nat × Nat) : MidRich := atG censusClass8 e.1

def Frest8s3 (e : Nat × Nat × Nat × Nat) : Ac0Rich :=
  Ac0Rich.mk [atG censusClass8 e.2.1, atG censusClass8 e.2.2.1,
    atG censusClass8 e.2.2.2]

def Fpairs8s3 : List (MidRich × Ac0Rich) :=
  F8s3idx.map (fun e => (Fhead8s3 e, Frest8s3 e))

theorem F8s3_len : F8s3idx.length = 40 := by decide

theorem F8s3_valid : (F8s3idx.all (fun e =>
  e.1 < censusClass8.length && e.2.1 < censusClass8.length &&
  e.2.2.1 < censusClass8.length && e.2.2.2 < censusClass8.length)) = true := by decide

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

theorem F8s3_err_mem : ∀ pr ∈ Fpairs8s3,
    evalRich (pairCirc pr.1 pr.2) p8 ≠ satOfBits p8 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p8 == true)
    Fpairs8s3 F8s3_err_true pr hpr
  rw [p8_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p8 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F8s3_defeats3 : ∀ pr ∈ Fpairs8s3,
    B5F.defeats3 cert8s3 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 15).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert8s3.getD k []) == atB certLab8s3 k))
    Fpairs8s3 F8s3_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert8s3.getD k []) == atB certLab8s3 k)
    (List.range 15) h k (List.mem_range.mpr hk)
  rw [certLab8s3_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'

/-- **THE VACUITY at n = 8 s = 2 (the banked datum, SINGLE heads):** the emitted
(F)-class is EMPTY — the census product's cert-correct class is empty at this
rung (the instrument's exact enumeration; PADDED × SINGLE N = 0). -/
def F8s2idx : List (Nat × Nat) := []

def Fpairs8s2 : List (MidRich × Ac0Rich) := []

theorem F8s2_len : F8s2idx.length = 0 := by decide

theorem F8s2_err : ∀ pr ∈ Fpairs8s2,
    evalRich (pairCirc pr.1 pr.2) p8 ≠ satOfBits p8 := by
  intro pr hpr
  exact absurd hpr (by simp [Fpairs8s2])

theorem F8s2_defeats3 : ∀ pr ∈ Fpairs8s2,
    B5F.defeats3 cert8s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr
  exact absurd hpr (by simp [Fpairs8s2])

/-- The ≤1 resistance datum at the n = 8 entering certificates (kernel-checked:
no census gate is correct on cert8s2 or cert8s3). -/
def resist8s2_l1 : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s2.getD k []) == atB certLab8s2 k)))


end B5Q
