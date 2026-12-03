import LeanReceipts.WeakDualExt

def L1 : List (List Bool) := [[true, false], [false, true], [true, true]]
def OFF2 : List (List Bool) := [[false, false]]

/-- the emitted tri_data_0 shape, miniaturized (ipt = 0) -/
theorem tri_data_0 :
    ∀ q ∈ L1, ∀ r ∈ L1, [true, false] ≠ q → [true, false] ≠ r → q ≠ r →
    ∃ o ∈ OFF2, WeakDual.Btwn3 [true, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [L1] at hq
  simp only [L1] at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hpq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hqr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨[false, false], by decide, WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) WeakDual.Btwn3.nil)⟩
    simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hpr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hqr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨[false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) WeakDual.Btwn3.nil)))⟩
    simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hpr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hqr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨[false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) WeakDual.Btwn3.nil)))⟩
    simp at hr
  simp at hq
