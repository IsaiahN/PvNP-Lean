import LeanReceipts.Block0
import Mathlib.Tactic

open Dual

/-!
# ScratchFarkas — the finite-Farkas core (route A, the ℚ-simplex alternative)

The list-based finite Farkas lemma over ℚ, proved by induction on the
family LENGTH with the classical pivot step — NO Mathlib cone machinery,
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
    rw [List.foldl_cons, List.foldl_cons,
      fk_start (fun y => -(k y)) tl (0 + -(k x)), fk_start k tl (0 + k x), ih]
    ring

theorem fk_neg' {α : Type} (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + k x) 0 l
      = -List.foldl (fun acc x => acc + -(k x)) 0 l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, fk_start k tl (0 + k x),
      fk_start (fun y => -(k y)) tl (0 + -(k x)), ih]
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
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm : ∀ x : γ, c * (y x * v x) = c * y x * v x := by intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]

/-- The subtraction-in-the-second-argument form (the pivoted-vector form). -/
theorem qdot_sub_smul (z v w : γ → ℚ) (c : ℚ) :
    qdot z (fun j => v j - c * w j) = qdot z v - c * qdot z w := by
  unfold qdot
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm : ∀ x : γ, z x * (c * w x) = c * (z x * w x) := by intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]

/-- The dot product is positive on a nonzero vector (take the vector itself). -/
theorem qdot_self_pos (b : γ → ℚ) (j : γ) (hj : b j ≠ 0) : 0 < qdot b b := by
  have hnn : ∀ i ∈ Finset.univ (α := γ), 0 ≤ b i * b i := fun i _ => mul_self_nonneg (b i)
  by_contra hle
  have h0 : qdot b b = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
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

theorem qcomb_nil {γ : Type} [Fintype γ] (j : γ) :
    qcomb ([] : List (((γ → ℚ) × List Lit) × ℚ)) j = 0 := rfl

theorem qcomb_cons {γ : Type} [Fintype γ] (r : ((γ → ℚ) × List Lit) × ℚ)
    (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) :
    qcomb (r :: L) j = r.2 * r.1.1 j + qcomb L j := by
  unfold qcomb
  rw [List.foldl_cons]
  simp only [zero_add]
  exact fk_start (fun r => r.2 * r.1.1 j) L (r.2 * r.1.1 j)

/-- The combination passes through mapping the members (the pivot's shape). -/
theorem qcomb_map_pair {γ : Type} [Fintype γ]
    (f : (γ → ℚ) × List Lit → (γ → ℚ) × List Lit)
    (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) :
    qcomb (L.map (fun p => (f p.1, p.2))) j
      = L.foldl (fun acc p => acc + p.2 * (f p.1).1 j) 0 := by
  unfold qcomb
  rw [List.foldl_map]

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
    simp only [qcomb_cons, mul_add]
    rw [Finset.sum_add_distrib, ih, List.foldl_cons]
    have h1 : (∑ j : γ, y j * (r.2 * r.1.1 j)) = r.2 * (∑ j : γ, y j * r.1.1 j) := by
      rw [Finset.sum_congr rfl (fun j _ => mul_left_comm (y j) r.2 (r.1.1 j)), Finset.mul_sum]
    rw [h1]
    simp only [zero_add]
    exact (fk_start (fun r => r.2 * (∑ x : γ, y x * r.1.1 x)) L
      (r.2 * (∑ x : γ, y x * r.1.1 x))).symm

/-! ### THE FINITE FARKAS LEMMA (the exact-cover form's core) -/

/-- **THE FINITE FARKAS LEMMA (ℚ, list form).** For a finite family
`vs` of (incidence-vector, cube) pairs over the finite coordinate type `γ`
and a target `b`:
either the cone-membership (a nonneg weight list zip-aligned with `vs`
whose combination is exactly `b`), or the separating certificate
(a `y` nonpositive on every member's incidence and strictly positive on `b`).
Route A: the induction on the family length with the classical pivot step. -/
theorem farkasQ {γ : Type} [Fintype γ] :
    ∀ (n : ℕ) (vs : List ((γ → ℚ) × List Lit)), vs.length = n →
      ∀ (b : γ → ℚ),
        (∃ w : List ℚ, w.length = vs.length ∧ (∀ x ∈ w, 0 ≤ x) ∧
           ∀ j : γ, qcomb (vs.zip w) j = b j) ∨
        (∃ y : γ → ℚ, (∀ r ∈ vs, qdot y r.1 ≤ 0) ∧ 0 < qdot y b) := by
  intro n
  induction n with
  | zero =>
    intro vs hlen b
    cases vs with
    | nil =>
      by_cases h0 : ∀ j : γ, b j = 0
      · refine Or.inl ⟨[], ?_, ?_, ?_⟩
        · rfl
        · intro x hx
          simp at hx
        · intro j
          have hz : ([] : List ((γ → ℚ) × List Lit)).zip ([] : List ℚ) = [] := rfl
          rw [hz, qcomb_nil j]
          exact (h0 j).symm
      · push_neg at h0
        obtain ⟨j, hj⟩ := h0
        exact Or.inr ⟨b, fun r hr => by simp at hr, qdot_self_pos b j hj⟩
    | cons q tl =>
      rw [List.length_cons] at hlen
      omega
  | succ n ih =>
    intro vs hlen b
    cases vs with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons q tl =>
      rw [List.length_cons] at hlen
      have htl : tl.length = n := by omega
      rcases ih tl htl b with ⟨w, hlenw, hnn, hcomb⟩ | ⟨y, hy, hyb⟩
      · -- membership for `tl` ⟹ membership for `q :: tl` (prepend the zero weight)
        refine Or.inl ⟨(0 :: w), ?_, ?_, ?_⟩
        · simp [List.length_cons, hlenw]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · exact hnn x hx'
        · intro j
          rw [List.zip_cons_cons, qcomb_cons, zero_mul, zero_add]
          exact hcomb j
      · by_cases hq : qdot y q.1 ≤ 0
        · -- the `tl`-separator already separates `q :: tl`
          refine Or.inr ⟨y, ?_, hyb⟩
          rintro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hq
          · exact hy r hr'
        · -- THE PIVOT
          have hqpos : 0 < qdot y q.1 := not_le.mp hq
          -- the pivoted family (each member's incidence loses its `q`-component)
          -- and the pivoted target
          rcases ih (tl.map (fun r => ((fun j => r.1 j
                  - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)))
              (by rw [List.length_map]; omega)
              (fun j => b j - (qdot y b / qdot y q.1) * q.1 j) with
            ⟨w', hlen', hnn', hcomb'⟩ | ⟨y', hy', hy'b'⟩
          · -- membership for the pivoted system ⟹ membership for `q :: tl`
            have hmaplen : (tl.map (fun r => ((fun j => r.1 j
                    - (qdot y r.1 / qdot y q.1) * q.1 j), r.2))).length = tl.length := by
              rw [List.length_map]
            have hzm : (tl.map (fun r => ((fun j => r.1 j
                    - (qdot y r.1 / qdot y q.1) * q.1 j), r.2))).zip w'
                = (tl.zip w').map (fun p =>
                    ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1, p.2)) :=
              zip_map_left _ tl w'
            -- the `q`-component mass is nonpositive
            have hSle : qdot y (qcomb (tl.zip w')) ≤ 0 := by
              have h1 := qdot_qcomb y (tl.zip w')
              rw [fk_neg' (fun r => r.2 * qdot y r.1.1) (tl.zip w')] at h1
              have h2 := fk_nonneg (fun r => -(r.2 * qdot y r.1.1)) (tl.zip w') ?_
              · rw [h1]; linarith
              · intro r hr
                obtain ⟨hr1, hr2⟩ := List.of_mem_zip hr
                have hw : 0 ≤ r.2 := hnn' r.2 hr2
                have hsep : qdot y r.1.1 ≤ 0 := hy r.1 hr1
                have h3 : 0 ≤ r.2 * -(qdot y r.1.1) := mul_nonneg hw (neg_nonneg.mpr hsep)
                rwa [mul_neg] at h3
            -- the per-coordinate fold identity for the mapped family
            have hkey : ∀ j : γ, qcomb ((tl.zip w').map (fun p =>
                    ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1, p.2))) j
                = qcomb (tl.zip w') j
                  - (qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
              intro j
              rw [qcomb_map_pair (fun r => ((fun j => r.1 j
                      - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) (tl.zip w') j,
                show qcomb (tl.zip w') j
                    = (tl.zip w').foldl (fun acc p => acc + p.2 * p.1.1 j) 0 from rfl]
              have hterm : ∀ p : ((γ → ℚ) × List Lit) × ℚ,
                  p.2 * ((fun r => ((fun j => r.1 j
                          - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1).1 j
                    = p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1) := by
                intro p
                show p.2 * (p.1.1 j - (qdot y p.1.1 / qdot y q.1) * q.1 j)
                  = p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)
                ring
              rw [fk_congr (tl.zip w') (fun p => p.2 * ((fun r => ((fun j => r.1 j
                          - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1).1 j)
                  (fun p => p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)) 0
                  (fun p _ => hterm p),
                fk_add (fun p => p.2 * p.1.1 j)
                  (fun p => (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)) (tl.zip w'),
                fk_scale (q.1 j / qdot y q.1) (fun p => -(p.2 * qdot y p.1.1)) (tl.zip w'),
                fk_neg (fun p => p.2 * qdot y p.1.1) (tl.zip w'),
                ← qdot_qcomb y (tl.zip w')]
              have hsc : (q.1 j / qdot y q.1) * -(qdot y (qcomb (tl.zip w')))
                  = -(qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
                ring
              rw [hsc]
              ring
            -- rewrite the pivoted combination through the alignment
            rw [hzm] at hcomb'
            refine Or.inl ⟨(((qdot y b - qdot y (qcomb (tl.zip w'))) / qdot y q.1) :: w'), ?_, ?_, ?_⟩
            · simp [List.length_cons, hlen', hmaplen]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · refine div_nonneg ?_ hqpos.le
                linarith
              · exact hnn' x hx'
            · intro j
              rw [List.zip_cons_cons, qcomb_cons]
              simp only []
              have hrel : qcomb (tl.zip w') j
                  = b j - (qdot y b / qdot y q.1) * q.1 j
                    + (qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
                rw [← hcomb' j, hkey j]
                ring
              rw [hrel]
              ring
          · -- separator for the pivoted system ⟹ separator for `q :: tl`
            refine Or.inr ⟨fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j, ?_, ?_⟩
            · rintro r hr
              rcases List.mem_cons.mp hr with heq | hr'
              · -- r = q
                rw [heq]
                have h1 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) q.1
                    = qdot y' q.1 - (qdot y' q.1 / qdot y q.1) * qdot y q.1 := by
                  rw [qdot_sub_smul']
                rw [h1]
                have h2 : (qdot y' q.1 / qdot y q.1) * qdot y q.1 = qdot y' q.1 := by
                  field_simp
                rw [h2]
                linarith
              · -- r ∈ tl
                have hmem : ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r)
                    ∈ tl.map (fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) :=
                  List.mem_map_of_mem hr'
                have hpiv : qdot y' ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r).1 ≤ 0 :=
                  hy' _ hmem
                have h2 : qdot y' ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r).1
                    = qdot y' r.1 - (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by
                  show qdot y' (fun j => r.1 j - (qdot y r.1 / qdot y q.1) * q.1 j) = _
                  rw [qdot_sub_smul]
                have h3 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) r.1
                    = qdot y' r.1 - (qdot y' q.1 / qdot y q.1) * qdot y r.1 := by
                  rw [qdot_sub_smul']
                rw [h3]
                have h4 : qdot y' r.1
                    ≤ (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by linarith
                have h5 : (qdot y' q.1 / qdot y q.1) * qdot y r.1
                    = (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by ring
                rw [h5]
                linarith
            · -- strictly positive on `b`
              have h2 : qdot y' (fun j => b j - (qdot y b / qdot y q.1) * q.1 j)
                  = qdot y' b - (qdot y b / qdot y q.1) * qdot y' q.1 := by
                rw [qdot_sub_smul]
              have h3 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) b
                  = qdot y' b - (qdot y' q.1 / qdot y q.1) * qdot y b := by
                rw [qdot_sub_smul']
              rw [h3]
              have h4 : qdot y' b
                  = qdot y' (fun j => b j - (qdot y b / qdot y q.1) * q.1 j)
                    + (qdot y b / qdot y q.1) * qdot y' q.1 := by linarith
              rw [h4]
              have h5 : (qdot y' q.1 / qdot y q.1) * qdot y b
                  = (qdot y b / qdot y q.1) * qdot y' q.1 := by ring
              rw [h5]
              linarith

end FarkasCore
