/-- B5QFix: the umbrella - the family imports + the consumers. -/
import LeanReceipts.Block5qDataDefs
import LeanReceipts.B5QFixRestSig
import LeanReceipts.B5QFixF6s2Err
import LeanReceipts.B5QFixF6s2Snd
import LeanReceipts.B5QFixF6s3Err
import LeanReceipts.B5QFixF6s3Snd
import LeanReceipts.B5QFixF6s3Val

namespace B5Q

open B5F B5J B5L Step

theorem restSigOk6s2_extract (j : Nat) (hj : j < restIdx6s2.length) :
    (restSig6s2.getD j []).getD 0 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 0 []) ∧
    ((restSig6s2.getD j []).getD 1 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 1 []) ∧
    ((restSig6s2.getD j []).getD 2 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 2 []) ∧
    ((restSig6s2.getD j []).getD 3 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 3 []) ∧
    ((restSig6s2.getD j []).getD 4 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 4 []) ∧
    (restSig6s2.getD j []).getD 5 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6)))) := by
  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))
    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem (0, 0) [] restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)
  simp only [bool_and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2⟩

theorem F6s2_err_mem : ∀ pr ∈ Fpairs6s2,
    evalRich (pairCirc pr.1 pr.2) p6 ≠ satOfBits p6 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)
    Fpairs6s2 F6s2_err_true pr hpr
  rw [p6_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p6 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F6s2_defeats3 : ∀ pr ∈ Fpairs6s2,
    B5F.defeats3 cert6s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))
    Fpairs6s2 F6s2_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)
    (List.range 5) h k (List.mem_range.mpr hk)
  rw [certLab6_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'

theorem F6s3_err_mem : ∀ pr ∈ Fpairs6s3,
    evalRich (pairCirc pr.1 pr.2) p6 ≠ satOfBits p6 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)
    Fpairs6s3 F6s3_err_true pr hpr
  rw [p6_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p6 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F6s3_defeats3 : ∀ pr ∈ Fpairs6s3,
    B5F.defeats3 cert6s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))
    Fpairs6s3 F6s3_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)
    (List.range 5) h k (List.mem_range.mpr hk)
  rw [certLab6_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'




end B5Q
