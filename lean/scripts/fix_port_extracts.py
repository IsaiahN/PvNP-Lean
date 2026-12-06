import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortA.lean"
t = open(p, encoding="utf-8").read()

# the head extract: the unfolded have + the implicit-inferred zipW_mem call
old6 = """theorem headSigOk6_extract (i : Nat) (hi : i < censusClass6.length) :"""
i6 = t.find(old6)
assert i6 >= 0
# locate the old body's end (the exact closing line)
old_body6 = """  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == midEvalR e.1 p6))))))
    (zipW censusClass6 headSig6) headSigOk6_true
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem G0 [] censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)
  simp only [bool_and_eq_true] at h
  exact \u27e8beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2\u27e9"""
new_body6 = """  have hz : (zipW censusClass6 headSig6).all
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
  exact \u27e8beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2\u27e9"""
assert old_body6 in t, "head extract body miss"
t = t.replace(old_body6, new_body6, 1)

# the rest extract: the same treatment
old_body8 = """  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))
    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem (0, 0) [] restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; rfl) j hj)
  simp only [bool_and_eq_true] at h
  exact \u27e8beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2\u27e9"""
new_body8 = """  have hz : (zipW restIdx6s2 restSig6s2).all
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
    (zipW restIdx6s2 restSig6s2) hz
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; rfl) j hj)
  simp only [Bool.and_eq_true] at h
  exact \u27e8beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2\u27e9"""
assert old_body8 in t, "rest extract body miss"
t = t.replace(old_body8, new_body8, 1)

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("both extracts rewritten (the unfolded hz + the implicit zipW_mem)")
