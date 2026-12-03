def Lst : List (List Bool) := [[true, false], [false, true], [true, true]]

example : ∀ q ∈ Lst, ∀ r ∈ Lst, q ≠ r → True := by
  intro q hq r hr hne
  simp only [Lst] at hq
  simp only [Lst] at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hne
    rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hne
    rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    rcases List.mem_cons.mp hr with rfl | hr
    · trivial
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd rfl hne
    simp at hr
  simp at hq
