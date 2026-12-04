import Mathlib.Tactic

/-!
# ScratchFarkas — the finite-Farkas core (route A, the ℚ-simplex alternative)

The list-based finite Farkas lemma over ℚ, proved by induction on the
generator list with the classical pivot step — NO Mathlib cone machinery,
NO topology. The family members are (incidence-vector, cube) pairs; the
combination is a foldl over the (member, weight)-zip. The separator side
is a coordinate-dot product over a finite coordinate type.
-/

set_option maxHeartbeats 100000000

/-! ### the ℚ-fold toolkit (the Block2 §10.1 `qfoldl_*` restatements, α-generic) -/

theorem fk_start {α : Type} (k : α → ℚ) (l : List α) : ∀ a : ℚ,
    List.foldl (fun acc x => acc + k x) a l
      = a + List.foldl (fun acc x => acc + k x) 0 l := by
  intro a
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (a + k y), ih (0 + k y)]
    ring

theorem fk_congr {α : Type} (l : List α) (k1 k2 : α → ℚ) : ∀ a : ℚ,
    (∀ x ∈ l, k1 x = k2 x) →
    List.foldl (fun acc x => acc + k1 x) a l
      = List.foldl (fun acc x => acc + k2 x) a l := by
  intro a
  induction l generalizing a with
  | nil => intro _; rfl
  | cons y tl ih =>
    intro h
    rw [List.foldl_cons, List.foldl_cons, h y (by simp),
      ih (a + k2 y) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem fk_nonneg {α : Type} (k : α → ℚ) (l : List α)
    (h : ∀ x ∈ l, 0 ≤ k x) :
    0 ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, fk_start k tl (0 + k y)]
    have h1 : 0 ≤ k y := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem fk_add {α : Type} (f g : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + (f x + g x)) 0 l
      = List.foldl (fun acc x => acc + f x) 0 l
        + List.foldl (fun acc x => acc + g x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      fk_start (fun x => f x + g x) tl (0 + (f y + g y)),
      fk_start f tl (0 + f y), fk_start g tl (0 + g y), ih]
    ring

theorem fk_scale {α : Type} (c : ℚ) (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + c * k x) 0 l
      = c * List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      fk_start (fun x => c * k x) tl (0 + c * k y),
      fk_start k tl (0 + k y), ih]
    ring

theorem fk_neg {α : Type} (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + -(k x)) 0 l
      = -List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, fk_start k tl (0 + -(k x)), fk_start k tl (0 + k x), ih]
    ring

theorem fk_neg' {α : Type} (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + k x) 0 l
      = -List.foldl (fun acc x => acc + -(k x)) 0 l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, fk_start k tl (0 + k x), fk_start k tl (0 + -(k x)), ih]
    ring

theorem fk_mono {α : Type} (l : List α) (k1 k2 : α → ℚ)
    (h : ∀ x ∈ l, k1 x ≤ k2 x) :
    List.foldl (fun acc x => acc + k1 x) 0 l
      ≤ List.foldl (fun acc x => acc + k2 x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      fk_start k1 tl (0 + k1 y), fk_start k2 tl (0 + k2 y)]
    have hy := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

/-! ### the dot product over a finite coordinate type -/

section FarkasCore

variable {γ : Type} [Fintype γ]

/-- The coordinate-dot product over the finite coordinate type `γ`. -/
def qdot (y v : γ → ℚ) : ℚ := ∑ j : γ, y j * v j

/-- The subtraction-in-the-first-argument form (the combined-separator form). -/
theorem qdot_sub_smul' (y' y v : γ → ℚ) (c : ℚ) :
    qdot (fun j => y' j - c * y j) v = qdot y' v - c * qdot y v := by
  unfold qdot
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The subtraction-in-the-second-argument form (the pivoted-vector form). -/
theorem qdot_sub_smul (z v w : γ → ℚ) (c : ℚ) :
    qdot z (fun j => v j - c * w j) = qdot z v - c * qdot z w := by
  unfold qdot
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The dot product is positive on a nonzero vector (take the vector itself). -/
theorem qdot_self_pos (b : γ → ℚ) (j : γ) (hj : b j ≠ 0) : 0 < qdot b b := by
  have hnn : ∀ i : γ, 0 ≤ b i * b i := fun i => mul_self_nonneg (b i)
  by_contra hle
  have h0 : qdot b b = 0 := by
    refine le_antisymm _ (Finset.sum_nonneg hnn)
    unfold qdot at hle
    exact le_of_not_gt hle
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
  rw [mul_self_eq_zero] at h2
  exact hj h2

/-! ### the ℚ-combination of a (member, weight)-zip -/

/-- The ℚ-combination read off a (family-member, weight)-zip `L = vs.zip w`:
the foldl accumulating `weight * incidence j`. -/
def qcomb {γ : Type} [Fintype γ] (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) : ℚ :=
  L.foldl (fun acc r => acc + r.2 * r.1.1 j) 0

theorem qcomb_nil {γ : Type} [Fintype γ] (j : γ) : qcomb [] j = 0 := rfl

theorem qcomb_cons {γ : Type} [Fintype γ] (r : ((γ → ℚ) × List Lit) × ℚ) (L) (j : γ) :
    qcomb (r :: L) j = r.2 * r.1.1 j + qcomb L j := by
  unfold qcomb
  rw [List.foldl_cons]
  exact fk_start (fun r => r.2 * r.1.1 j) L (0 + r.2 * r.1.1 j)

/-- The zip-map alignment: mapping the members commutes with zipping. -/
theorem zip_map_left {α β δ : Type} (f : α → β) : ∀ (l : List α) (w : List δ),
    (l.map f).zip w = (l.zip w).map (fun p => (f p.1, p.2)) := by
  intro l
  induction l with
  | nil =>
    intro w
    cases w with
    | nil => rfl
    | cons b w' => rfl
  | cons a l ih =>
    intro w
    cases w with
    | nil => rfl
    | cons b w' =>
      show (f a, b) :: (l.map f).zip w'
        = (f a, b) :: (l.zip w').map (fun p => (f p.1, p.2))
      rw [ih w']

/-- The dot product passes through the combination foldl (linearity). -/
theorem qdot_qcomb (y : γ → ℚ) (L : List (((γ → ℚ) × List Lit) × ℚ)) :
    qdot y (qcomb L) = L.foldl (fun acc r => acc + r.2 * qdot y r.1.1) 0 := by
  induction L with
  | nil =>
    unfold qdot qcomb
    simp
  | cons r L ih =>
    unfold qdot at *
    rw [Finset.sum_congr rfl (fun j _ => by rw [qcomb_cons r L j]; ring),
      Finset.sum_add_distrib]
    have h1 : (∑ j : γ, y j * (r.2 * r.1.1 j)) = r.2 * qdot y r.1.1 := by
      rw [Finset.sum_congr rfl (fun j _ => mul_comm (y j) (r.2 * r.1.1 j)), Finset.mul_sum]
    rw [h1, ih, List.foldl_cons]
    exact (fk_start (fun r => r.2 * qdot y r.1.1) L (0 + r.2 * qdot y r.1.1)).symm

/-! ### THE FINITE FARKAS LEMMA (the exact-cover form's core) -/

/-- **THE FINITE FARKAS LEMMA (ℚ, list form).** For a finite family
`vs` of (incidence-vector, cube) pairs over the finite coordinate type `γ`
and a target `b`:
either the cone-membership (a nonneg weight list zip-aligned with `vs`
whose combination is exactly `b`), or the separating certificate
(a `y` nonpositive on every member's incidence and strictly positive on `b`).
Route A: the induction on the family with the classical pivot step. -/
theorem farkasQ {γ : Type} [Fintype γ] :
    ∀ (vs : List ((γ → ℚ) × List Lit)) (b : γ → ℚ),
      (∃ w : List ℚ, w.length = vs.length ∧ (∀ x ∈ w, 0 ≤ x) ∧
         ∀ j : γ, qcomb (vs.zip w) j = b j) ∨
      (∃ y : γ → ℚ, (∀ r ∈ vs, qdot y r.1.1 ≤ 0) ∧ 0 < qdot y b) := by
  intro vs
  induction vs with
  | nil =>
    intro b
    by_cases h0 : ∀ j : γ, b j = 0
    · refine Or.inl ⟨[], ?_, ?_, ?_⟩
      · rfl
      · intro x hx
        exact absurd hx (List.not_mem_nil x)
      · intro j
        rw [qcomb_nil j]
        exact h0 j
    · push_neg at h0
      obtain ⟨j, hj⟩ := h0
      exact Or.inr ⟨b, fun r hr => absurd hr (List.not_mem_nil r), qdot_self_pos b j hj⟩
  | cons q tl ih =>
    intro b
    rcases ih b with ⟨w, hlen, hnn, hcomb⟩ | ⟨y, hy, hyb⟩
    · -- membership for `tl` ⟹ membership for `q :: tl` (prepend the zero weight)
      refine Or.inl ⟨(0 :: w), ?_, ?_, ?_⟩
      · simp [List.length_cons, hlen]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · exact hnn x hx'
      · intro j
        rw [List.zip_cons_cons, qcomb_cons, zero_mul, add_zero]
        exact hcomb j
    · by_cases hq : qdot y q.1.1 ≤ 0
      · -- the `tl`-separator already separates `q :: tl`
        refine Or.inr ⟨y, ?_, hyb⟩
        rintro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hq
        · exact hy r hr'
      · -- THE PIVOT
        have hqpos : 0 < qdot y q.1.1 := lt_of_not_le hq
        have hβne : qdot y q.1.1 ≠ 0 := ne_of_gt hqpos
        -- the pivoted family (each member's incidence loses its `q`-component)
        set fpair : ((γ → ℚ) × List Lit) → ((γ → ℚ) × List Lit) :=
          fun r => ((fun j => r.1.1 j - (qdot y r.1.1 / qdot y q.1.1) * q.1.1 j), r.1.2)
          with hfp
        set b' : γ → ℚ := fun j => b j - (qdot y b / qdot y q.1.1) * q.1.1 j with hb'
        rcases ih (tl.map fpair) b' with ⟨w', hlen', hnn', hcomb'⟩ | ⟨y', hy', hy'b'⟩
        · -- membership for the pivoted system ⟹ membership for `q :: tl`
          have hmaplen : (tl.map fpair).length = tl.length := List.length_map tl fpair
          have hzm : (tl.map fpair).zip w' = (tl.zip w').map (fun p => (fpair p.1, p.2)) :=
            zip_map_left fpair tl w'
          -- the `q`-component mass S is nonpositive
          have hSle : qdot y (qcomb (tl.zip w')) ≤ 0 := by
            have h1 := qdot_qcomb y (tl.zip w')
            rw [fk_neg' (fun r => r.2 * qdot y r.1.1) (tl.zip w')] at h1
            have h2 := fk_nonneg (fun r => -(r.2 * qdot y r.1.1)) (tl.zip w') ?_
            · rw [h1]; linarith
            · intro r hr
              obtain ⟨hr1, hr2⟩ := List.Zip.of_mem_zip hr
              have hw : 0 ≤ r.2 := hnn' r.2 hr2
              have hsep : qdot y r.1.1 ≤ 0 := hy r.1 hr1
              have h3 : 0 ≤ r.2 * -(qdot y r.1.1) := mul_nonneg hw (neg_nonneg.mpr hsep)
              rwa [mul_neg] at h3
          -- the per-coordinate fold identity for the mapped family
          have hkey : ∀ j : γ, qcomb ((tl.zip w').map (fun p => (fpair p.1, p.2))) j
              = qcomb (tl.zip w') j
                - (qdot y (qcomb (tl.zip w')) / qdot y q.1.1) * q.1.1 j := by
            intro j
            unfold qcomb at *
            rw [List.foldl_map]
            have hterm : ∀ p : ((γ → ℚ) × List Lit) × ℚ,
                p.2 * (fpair p.1).1.1 j
                  = p.2 * p.1.1 j + (q.1.1 j / qdot y q.1.1) * -(p.2 * qdot y p.1.1) := by
              intro p
              rw [hfp]
              simp only []
              show p.2 * (p.1.1 j - (qdot y p.1.1 / qdot y q.1.1) * q.1.1 j)
                = p.2 * p.1.1 j + (q.1.1 j / qdot y q.1.1) * -(p.2 * qdot y p.1.1)
              ring
            rw [fk_congr (tl.zip w') (fun p => p.2 * (fpair p.1).1.1 j)
              (fun p => p.2 * p.1.1 j + (q.1.1 j / qdot y q.1.1) * -(p.2 * qdot y p.1.1)) 0
              (fun p _ => hterm p),
              fk_add (fun p => p.2 * p.1.1 j)
                (fun p => (q.1.1 j / qdot y q.1.1) * -(p.2 * qdot y p.1.1)) (tl.zip w'),
              fk_scale (q.1.1 j / qdot y q.1.1) (fun p => -(p.2 * qdot y p.1.1)) (tl.zip w'),
              ← hSle'?]
            sorry
          sorry
        · -- separator for the pivoted system ⟹ separator for `q :: tl`
          sorry

end FarkasCore
