import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QFixRestSig

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem headSig6_len : headSig6.length = 164 := by decide

theorem restSig6s2_len : restSig6s2.length = 6747 := by decide




theorem headSigOk6_true : headSigOk6 = true := by decide


-- [datafix v4] restSigOk6s2_true -> the getD-interval chain below
theorem headSigOk6_extract (i : Nat) (hi : i < censusClass6.length) :
    (headSig6.getD i []).getD 0 false = midEvalR (atG censusClass6 i) (cert6s2.getD 0 []) ∧
    ((headSig6.getD i []).getD 1 false = midEvalR (atG censusClass6 i) (cert6s2.getD 1 []) ∧
    ((headSig6.getD i []).getD 2 false = midEvalR (atG censusClass6 i) (cert6s2.getD 2 []) ∧
    ((headSig6.getD i []).getD 3 false = midEvalR (atG censusClass6 i) (cert6s2.getD 3 []) ∧
    ((headSig6.getD i []).getD 4 false = midEvalR (atG censusClass6 i) (cert6s2.getD 4 []) ∧
    (headSig6.getD i []).getD 5 false = midEvalR (atG censusClass6 i) p6)))) := by
  have hz : (zipW censusClass6 headSig6).all
      (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
        ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
        ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
        ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
        ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
        (e.2.getD 5 false == midEvalR e.1 p6)))))) = true :=
    headSigOk6_true
  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == midEvalR e.1 p6))))))
    (zipW censusClass6 headSig6) hz
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)
  simp only [Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2⟩

theorem restSigOk6s2_extract (j : Nat) (hj : j < restIdx6s2.length) :
    (restSig6s2.getD j []).getD 0 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 0 []) ∧
    ((restSig6s2.getD j []).getD 1 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 1 []) ∧
    ((restSig6s2.getD j []).getD 2 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 2 []) ∧
    ((restSig6s2.getD j []).getD 3 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 3 []) ∧
    ((restSig6s2.getD j []).getD 4 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 4 []) ∧
    (restSig6s2.getD j []).getD 5 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6)))) := by
  have hz2 : (zipW restIdx6s2 restSig6s2).all
      (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
        ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
        ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
        ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
        ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
        (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6)))))) = true :=
    restSigOk6s2_true
  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))
    (zipW restIdx6s2 restSig6s2) hz2
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)
  simp only [Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2⟩
end B5Q
