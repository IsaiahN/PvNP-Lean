def L2 : List Nat := [1, 2, 3]

example : ∀ q ∈ L2, q = 1 ∨ q = 2 ∨ True := by
  intro q hq
  simp only [L2] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inl rfl
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inr (Or.inl rfl)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inr (Or.inr trivial)
  simp at hq

example : ∀ q ∈ L2, ∀ r ∈ L2, q ≤ r ∨ True := by
  intro q hq r hr _
  simp only [L2] at hq
  simp only [L2] at hr
  rcases List.mem_cons.mp hq with rfl | hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr trivial
        simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr trivial
        simp at hr
  rcases List.mem_cons.mp hq with rfl | hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
        rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr trivial
        simp at hr
  simp at hq
