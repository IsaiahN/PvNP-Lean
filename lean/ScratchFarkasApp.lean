import LeanReceipts.Block0
import LeanReceipts.Block1b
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

/-! ### the application layer: the ℚ-layer's coordinate bridges and the
support∪{p}-closed family (local copies of Block2 §10.1's ℚ defs; identical
definitions — on port these are Block2's own `loadQ`/`dualMassQ`/`wLambdaQ`/
`wTotalQ`) -/

section FarkasApp

def loadQ (t : List Lit) (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + (if termSat t e.1 then e.2 else 0)) 0

def dualMassQ (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + e.2) 0

def wLambdaQ (lamQ : List (List Lit × ℚ)) (v : List Bool) : ℚ :=
  lamQ.foldl (fun acc pr =>
    acc + pr.2 * (if termSat pr.1 v then (1 : ℚ) else 0)) 0

def wTotalQ (lamQ : List (List Lit × ℚ)) : ℚ :=
  lamQ.foldl (fun acc pr => acc + pr.2) 0

/-- (a scratch copy of Block2's `loadW_cons`) -/
theorem loadW_cons (t : List Lit) (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t (x :: tl) = (if termSat t x.1 then x.2 else 0) + loadW t tl := by
  unfold loadW
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 then x.2 else 0))]
  simp

/-- (a scratch copy of Block2 §10.1's `loadQ_cons`) -/
theorem loadQ_cons (t : List Lit) (e ) (tl : List (List Bool × ℚ)) :
    loadQ t (e :: tl) = (if termSat t e.1 then e.2 else 0) + loadQ t tl := by
  unfold loadQ
  rw [List.foldl_cons, fk_start (fun e => (if termSat t e.1 then e.2 else 0)) tl
      (0 + (if termSat t e.1 then e.2 else 0))]
  simp

/-- (a scratch copy of Block2 §10.1's `dualMassQ_cons`) -/
theorem dualMassQ_cons (e ) (tl : List (List Bool × ℚ)) :
    dualMassQ (e :: tl) = e.2 + dualMassQ tl := by
  unfold dualMassQ
  rw [List.foldl_cons, fk_start (fun e => e.2) tl (0 + e.2)]
  simp

/-- (a scratch copy of Block2 §10.1's `dualMass_cons_cast`) -/
theorem dualMass_cons_cast (y : List Bool × Nat) (tl : List (List Bool × Nat)) :
    (((dualMass (y :: tl) : Nat) : ℚ)) = (y.2 : ℚ) + ((dualMass tl : Nat) : ℚ) := by
  have h : dualMass (y :: tl) = y.2 + dualMass tl := by
    unfold dualMass
    rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + y.2)]
    simp
  rw [h]
  push_cast
  linarith

/-- (a scratch copy of Block2 §10.1's `lpQOptimal` — identical statement) -/
def lpQOptimal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) : Prop :=
  ∀ l : List (List Bool × ℚ),
    (∀ e ∈ l, e.1 = p ∨ e.1 ∈ wps.map Prod.fst) →
    (∀ t : List Lit, admissible t off = true → loadQ t l ≤ (cap : ℚ)) →
    dualMassQ l ≤ ((dualMass wps : Nat) : ℚ)

/-- (a scratch copy of Block2 §10.1's `loadQ_append`) -/
theorem loadQ_append (t : List Lit) (l1 l2 : List (List Bool × ℚ)) :
    loadQ t (l1 ++ l2) = loadQ t l1 + loadQ t l2 := by
  induction l1 with
  | nil => simp [loadQ]
  | cons y tl ih =>
    rw [List.cons_append, loadQ_cons, loadQ_cons, ih]
    ring

/-- (a scratch copy of Block2 §10.1's `dualMassQ_append`) -/
theorem dualMassQ_append (l1 l2 : List (List Bool × ℚ)) :
    dualMassQ (l1 ++ l2) = dualMassQ l1 + dualMassQ l2 := by
  induction l1 with
  | nil => simp [dualMassQ]
  | cons y tl ih =>
    rw [List.cons_append, dualMassQ_cons, dualMassQ_cons, ih]
    ring

/-- (a scratch copy of Block2 §10.1's `dualMassQ_single`) -/
theorem dualMassQ_single (e ) : dualMassQ [e] = e.2 := by
  simp [dualMassQ]

/-- (a scratch copy of Block2 §10.1's `loadQ_single`) -/
theorem loadQ_single (t : List Lit) (e ) :
    loadQ t [e] = (if termSat t e.1 then e.2 else 0) := by
  simp [loadQ]

/-- (a scratch copy of Block2 §10.1's `loadQ_map_cast`) -/
theorem loadQ_map_cast (t : List Lit) (l : List (List Bool × Nat)) :
    loadQ t (l.map (fun e => (e.1, (e.2 : ℚ)))) = ((loadW t l : Nat) : ℚ) := by
  induction l with
  | nil => simp [loadQ, loadW]
  | cons y tl ih =>
    have h1 : loadQ t ((y.1, (y.2 : ℚ)) :: tl.map (fun e => (e.1, (e.2 : ℚ))))
        = (if termSat t y.1 then (y.2 : ℚ) else 0)
          + loadQ t (tl.map (fun e => (e.1, (e.2 : ℚ)))) := by
      rw [loadQ_cons]
    rw [List.map_cons, h1, ih, loadW_cons t y tl]
    cases hb : termSat t y.1 with
    | false => simp
    | true => simp

/-- (a scratch copy of Block2 §10.1's `dualMassQ_map_cast`) -/
theorem dualMassQ_map_cast (l : List (List Bool × Nat)) :
    dualMassQ (l.map (fun e => (e.1, (e.2 : ℚ)))) = (((dualMass l : Nat) : ℚ)) := by
  induction l with
  | nil => simp [dualMassQ, dualMass]
  | cons y tl ih =>
    have h1 : dualMassQ ((y.1, (y.2 : ℚ)) :: tl.map (fun e => (e.1, (e.2 : ℚ))))
        = (y.2 : ℚ) + dualMassQ (tl.map (fun e => (e.1, (e.2 : ℚ)))) := by
      rw [dualMassQ_cons]
    rw [List.map_cons, h1, ih, dualMass_cons_cast y tl]

/-- The foldl over `finRange` equals the `Fin`-sum (the coordinate bridge). -/
theorem finRange_foldl_sum : ∀ (m : ℕ) (h : Fin m → ℚ),
    (List.finRange m).foldl (fun acc c => acc + h c) 0 = ∑ c : Fin m, h c := by
  intro m
  induction m with
  | zero => intro _h; simp
  | succ n ih =>
    intro h
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map,
      ih (fun c => h (Fin.castSucc c)), Fin.sum_univ_castSucc]
    rfl

/-- The ℚ-load of the coordinate assignment list equals the coordinate sum. -/
theorem loadQ_finRange (t : List Lit) : ∀ (m : ℕ) (pt : Fin m → List Bool) (y : Fin m → ℚ),
    loadQ t ((List.finRange m).map (fun c => (pt c, y c)))
      = ∑ c : Fin m, (if termSat t (pt c) then y c else 0) := by
  intro m pt y
  unfold loadQ
  rw [List.foldl_map]
  exact finRange_foldl_sum m (fun c => (if termSat t (pt c) then y c else 0))

/-- The ℚ-mass of the coordinate assignment list equals the coordinate sum. -/
theorem dualMassQ_finRange : ∀ (m : ℕ) (pt : Fin m → List Bool) (y : Fin m → ℚ),
    dualMassQ ((List.finRange m).map (fun c => (pt c, y c))) = ∑ c : Fin m, y c := by
  intro m pt y
  unfold dualMassQ
  rw [List.foldl_map]
  exact finRange_foldl_sum m y

/-! #### the support∪{p}-closed coordinate system -/

/-- The entry-`i` support point. -/
def farkasPtE (wps : List (List Bool × Nat)) : Fin wps.length → List Bool :=
  fun i => (wps[i.val]'i.isLt).1

/-- The support∪{p}-closed coordinate type: the support entries, then `p`,
then the objective. -/
@[reducible] def farkasCoord (wps : List (List Bool × Nat)) : Type :=
  (Fin wps.length ⊕ Unit) ⊕ Unit

instance instFarkasCoordFintype (wps : List (List Bool × Nat)) :
    Fintype (farkasCoord wps) :=
  inferInstanceAs (Fintype ((Fin wps.length ⊕ Unit) ⊕ Unit))

/-- The coordinate's point: entry `i` ↦ the `i`-th support point, the `p`-
coordinate and the objective coordinate ↦ `p` (the objective's point is
irrelevant — no vector's incidence is read there). -/
def farkasPt (wps : List (List Bool × Nat)) (p : List Bool) :
    farkasCoord wps → List Bool :=
  Sum.elim (Sum.elim (fun i : Fin wps.length => (wps[i.val]'i.isLt).1)
      (fun _ : Unit => p))
    (fun _ : Unit => p)

theorem farkasPtE_mem (wps : List (List Bool × Nat)) (i : Fin wps.length) :
    farkasPtE wps i ∈ wps.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)

theorem farkasPt_mem (wps : List (List Bool × Nat)) (p : List Bool) (c : farkasCoord wps) :
    farkasPt wps p c = p ∨ farkasPt wps p c ∈ wps.map Prod.fst := by
  cases c with
  | inl c' =>
    cases c' with
    | inl i => exact Or.inr (farkasPtE_mem wps i)
    | inr _ => exact Or.inl rfl
  | inr _ => exact Or.inl rfl

/-- Every support∪{p} point sits on a NON-objective coordinate: `p` itself on
the `p`-coordinate. -/
theorem farkasPt_cover_p (wps : List (List Bool × Nat)) (p : List Bool) :
    farkasPt wps p (Sum.inl (Sum.inr ())) = p ∧
      (Sum.inl (Sum.inr ()) : farkasCoord wps) ≠ Sum.inr () := by
  refine ⟨rfl, by simp⟩

/-- Every support point sits on an entry coordinate. -/
theorem farkasPt_cover_support (wps : List (List Bool × Nat)) (p : List Bool) (v : List Bool)
    (hm : v ∈ wps.map Prod.fst) :
    ∃ i : Fin wps.length, farkasPt wps p (Sum.inl (Sum.inl i)) = v ∧
      (Sum.inl (Sum.inl i) : farkasCoord wps) ≠ Sum.inr () := by
  obtain ⟨e, he, hve⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨i, hi⟩, ?_, by simp⟩
  show farkasPtE wps (⟨i, hi⟩ : Fin wps.length) = v
  simp only [farkasPtE, Sum.elim_inl, Sum.elim_inr]
  rw [hie]
  exact hve

/-! #### the pattern machinery -/

/-- The pattern of a cube `t`: its covering-profile on the support∪{p}
coordinates. -/
def farkasPat (wps : List (List Bool × Nat)) (p : List Bool) (t : List Lit) :
    farkasCoord wps → Bool :=
  fun c => termSat t (farkasPt wps p c)

/-- The pattern `σ` is REALIZED: some admissible cube induces exactly `σ`
on the support∪{p} coordinates. -/
def farkasRealized (off : List (List Bool)) (wps : List (List Bool × Nat)) (p : List Bool)
    (σ : farkasCoord wps → Bool) : Prop :=
  ∃ t : List Lit, admissible t off = true ∧
    ∀ c : farkasCoord wps, termSat t (farkasPt wps p c) = σ c

open Classical in
/-- The classical representative cube for the pattern `σ` (the `[]` dummy
when the pattern is not realized by an admissible cube). -/
noncomputable def farkasRep (off : List (List Bool)) (wps : List (List Bool × Nat))
    (p : List Bool) (σ : farkasCoord wps → Bool) : List Lit :=
  if h : farkasRealized off wps p σ then h.choose else []

theorem farkasRep_spec (off : List (List Bool)) (wps : List (List Bool × Nat)) (p : List Bool)
    (σ : farkasCoord wps → Bool) (h : farkasRealized off wps p σ) :
    admissible (farkasRep off wps p σ) off = true ∧
    ∀ c : farkasCoord wps, termSat (farkasRep off wps p σ) (farkasPt wps p c) = σ c := by
  rw [farkasRep, dif_pos h]
  exact h.choose_spec

/-- The family vector for the pattern `σ`: the representative's incidence on
the point coordinates, the cap on the objective coordinate. -/
noncomputable def farkasVec (off : List (List Bool)) (wps : List (List Bool × Nat))
    (p : List Bool) (cap : Nat) (σ : farkasCoord wps → Bool) : farkasCoord wps → ℚ :=
  Sum.elim (fun (c' : Fin wps.length ⊕ Unit) =>
      if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl c')) then (1 : ℚ) else 0)
    (fun _ : Unit => (cap : ℚ))

/-- The slack vector: 1 on the objective coordinate, 0 on the points. -/
def farkasSlack (wps : List (List Bool × Nat)) : farkasCoord wps → ℚ :=
  Sum.elim (fun (_ : Fin wps.length ⊕ Unit) => (0 : ℚ)) (fun _ : Unit => (1 : ℚ))

/-- The target: 1 on every point coordinate, the mass on the objective. -/
def farkasTarget (wps : List (List Bool × Nat)) : farkasCoord wps → ℚ :=
  Sum.elim (fun (_ : Fin wps.length ⊕ Unit) => (1 : ℚ))
    (fun _ : Unit => ((dualMass wps : ℕ) : ℚ))

/-- (a scratch helper: the same-denominator div-add identity) -/
theorem div_add_div_self {K : Type} [Field K] (A B c : K) (hc : c ≠ 0) :
    A / c + B / c = (A + B) / c := by
  field_simp

/-! #### the assembled Farkas instance for `farkas_exact_cover` -/

set_option maxHeartbeats 60000 in
/-- The support∪{p}-closed exact-covering Farkas instance (the docstring's
form, fed by `farkasQ`): the ℚ-optimality premise plus the feasibility of
`wps` itself force the Λ ≡ 1 exact-covering cube family with
`cap · Σλ ≤ M`. **No P vs NP claim.** -/
theorem farkas_exact_cover_scratch (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ),
      (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true) ∧
      (∀ v : List Bool, v = p ∨ v ∈ wps.map Prod.fst → wLambdaQ lamQ v = 1) ∧
      (cap * wTotalQ lamQ ≤ (((dualMass wps : Nat) : ℚ))) := by
  classical
  -- the pattern list: every REALIZED pattern, once
  set fPats : List (farkasCoord wps → Bool) :=
    (Finset.univ (α := farkasCoord wps → Bool)).toList.filter
      (fun σ => decide (farkasRealized off wps p σ)) with hfPats
  set mapped : List ((farkasCoord wps → ℚ) × List Lit) :=
    fPats.map (fun σ => (farkasVec off wps p cap σ, farkasRep off wps p σ)) with hmapped
  set vs : List ((farkasCoord wps → ℚ) × List Lit) :=
    (farkasSlack wps, []) :: mapped with hvs
  rcases farkasQ vs.length vs rfl (farkasTarget wps) with
    ⟨w, hlen, hnn, hcomb⟩ | ⟨y, hy, hyb⟩
  · -- THE COMBINATION ⟹ the certificate
    cases w with
    | nil =>
      rw [hvs, List.length_cons] at hlen
      simp only [List.length_nil] at hlen
      omega
    | cons c wInit =>
      rw [hvs] at hlen hcomb
      simp only [List.length_cons] at hlen
      have hwInit : wInit.length = mapped.length := by omega
      -- the combination reads off per coordinate
      have hcomb' : ∀ j : farkasCoord wps,
          c * farkasSlack wps j + qcomb (mapped.zip wInit) j = farkasTarget wps j := by
        intro j
        have hz : ((farkasSlack wps, []) :: mapped).zip (c :: wInit)
            = ((farkasSlack wps, []), c) :: mapped.zip wInit := rfl
        rw [hz] at hcomb
        simp only [qcomb_cons] at hcomb
        exact hcomb j
      -- the structure of the mapped zip's members
      have hstruct : ∀ q ∈ mapped.zip wInit,
          ∃ σ, farkasRealized off wps p σ ∧ 0 ≤ q.2 ∧
            q.1.1 = farkasVec off wps p cap σ ∧ q.1.2 = farkasRep off wps p σ := by
        intro q hq
        obtain ⟨hr1, hr2⟩ := List.of_mem_zip hq
        obtain ⟨σ, hσm, hσp⟩ := List.mem_map.mp hr1
        have hσr : farkasRealized off wps p σ := by
          rw [hfPats] at hσm
          exact of_decide_eq_true (List.mem_filter.mp hσm).2
        refine ⟨σ, hσr, hnn q.2 (List.mem_cons.mpr (Or.inr hr2)), ?_, ?_⟩
        · rw [← hσp]
        · rw [← hσp]
      -- the realized representative is admissible with the right pattern
      have freal : ∀ σ, farkasRealized off wps p σ →
          admissible (farkasRep off wps p σ) off = true ∧
          ∀ j : farkasCoord wps, termSat (farkasRep off wps p σ) (farkasPt wps p j) = σ j :=
        fun σ hσ => farkasRep_spec off wps p σ hσ
      refine ⟨mapped.zip wInit |>.map (fun q => (q.1.2, q.2)), ?_, ?_, ?_⟩
      · -- admissible, nonneg
        rintro pr hpr
        obtain ⟨q, hq, hprq⟩ := List.mem_map.mp hpr
        obtain ⟨σ, hσr, hσw, _hσv, hσc⟩ := hstruct q hq
        rw [← hprq]
        refine ⟨hσw, ?_⟩
        obtain ⟨hadm, _⟩ := freal σ hσr
        rw [hσc]
        exact hadm
      · -- the Λ ≡ 1 exact covering
        rintro v hv
        rcases hv with heq | hm
        · -- v = p: the p-coordinate
          rw [heq]
          obtain ⟨hcv, hcvo⟩ := farkasPt_cover_p wps p
          have hwl : wLambdaQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) p
              = qcomb (mapped.zip wInit) (Sum.inl (Sum.inr ())) := by
            unfold wLambdaQ
            rw [List.foldl_map]
            refine fk_congr (mapped.zip wInit)
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * (if termSat q.1.2 p then (1 : ℚ) else 0))
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * q.1.1 (Sum.inl (Sum.inr ()))) 0 ?_
            rintro q hq
            obtain ⟨σ, hσr, _, hσv, hσc⟩ := hstruct q hq
            rw [hσv]
            show q.2 * (if termSat q.1.2 p then (1 : ℚ) else 0)
              = q.2 * (if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl (Sum.inr ())))
                  then (1 : ℚ) else 0)
            rw [hcv, ← hσc]
          rw [hwl]
          have hpt : qcomb (mapped.zip wInit) (Sum.inl (Sum.inr ())) = (1 : ℚ) := by
            have h1 := hcomb' (Sum.inl (Sum.inr ()))
            rw [show farkasSlack wps (Sum.inl (Sum.inr ())) = (0 : ℚ) from rfl,
              show farkasTarget wps (Sum.inl (Sum.inr ())) = (1 : ℚ) from rfl,
              mul_zero, zero_add] at h1
            exact h1
          exact hpt
        · -- v ∈ support: an entry coordinate
          obtain ⟨i, hcv, hcvo⟩ := farkasPt_cover_support wps p v hm
          have hwl : wLambdaQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) v
              = qcomb (mapped.zip wInit) (Sum.inl (Sum.inl i)) := by
            unfold wLambdaQ
            rw [List.foldl_map]
            refine fk_congr (mapped.zip wInit)
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * (if termSat q.1.2 v then (1 : ℚ) else 0))
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * q.1.1 (Sum.inl (Sum.inl i))) 0 ?_
            rintro q hq
            obtain ⟨σ, hσr, _, hσv, hσc⟩ := hstruct q hq
            rw [hσv]
            show q.2 * (if termSat q.1.2 v then (1 : ℚ) else 0)
              = q.2 * (if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl (Sum.inl i)))
                  then (1 : ℚ) else 0)
            rw [hcv, ← hσc]
          rw [hwl]
          have hpt : qcomb (mapped.zip wInit) (Sum.inl (Sum.inl i)) = (1 : ℚ) := by
            have h1 := hcomb' (Sum.inl (Sum.inl i))
            rw [show farkasSlack wps (Sum.inl (Sum.inl i)) = (0 : ℚ) from rfl,
              show farkasTarget wps (Sum.inl (Sum.inl i)) = (1 : ℚ) from rfl,
              mul_zero, zero_add] at h1
            exact h1
          exact hpt
      · -- cap · wTotalQ ≤ M
        have hobj : qcomb (mapped.zip wInit) (Sum.inr ())
            = ((dualMass wps : ℕ) : ℚ) - c := by
          have h1 := hcomb' (Sum.inr ())
          rw [show farkasSlack wps (Sum.inr ()) = (1 : ℚ) from rfl,
            show farkasTarget wps (Sum.inr ()) = ((dualMass wps : ℕ) : ℚ) from rfl] at h1
          linarith
        have hcapT : qcomb (mapped.zip wInit) (Sum.inr ())
            = (cap : ℚ) * wTotalQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) := by
          unfold qcomb wTotalQ
          rw [List.foldl_map]
          rw [← fk_scale (cap : ℚ) (fun q => q.2) (mapped.zip wInit)]
          refine fk_congr (mapped.zip wInit)
            (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ => q.2 * q.1.1 (Sum.inr ()))
            (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ => (cap : ℚ) * q.2) 0 ?_
          rintro q hq
          obtain ⟨σ, hσr, _, hσv, _⟩ := hstruct q hq
          rw [hσv]
          exact mul_comm q.2 (cap : ℚ)
        rw [← hcapT]
        rw [hobj]
        have hc0 : 0 ≤ c := hnn c (List.mem_cons.mpr (Or.inl rfl))
        linarith
  · -- THE SEPARATOR ⟹ contradiction with the optimality premise
    -- the slack member forces the objective coordinate nonpositive
    have hmemslack : (farkasSlack wps, []) ∈ vs := by
      rw [hvs]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hslack : qdot y (farkasSlack wps) ≤ 0 :=
      hy (farkasSlack wps, []) hmemslack
    have hsexp : qdot y (farkasSlack wps) = y (Sum.inr ()) := by
      unfold qdot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [farkasSlack]
    have hsle : y (Sum.inr ()) ≤ 0 := by rw [← hsexp]; exact hslack
    -- the target's expansion
    have hYb : qdot y (farkasTarget wps)
        = ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ())))
          + y (Sum.inr ()) * ((dualMass wps : ℕ) : ℚ) := by
      unfold qdot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [farkasTarget]
    rw [hYb] at hyb
    -- each admissible cube's pattern is realized and separates
    have hcondOfT : ∀ t : List Lit, admissible t off = true →
        ((∑ i : Fin wps.length,
            (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
              else 0))
          + (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0))
          + y (Sum.inr ()) * (cap : ℚ) ≤ 0 := by
      intro t ht
      have hσr : farkasRealized off wps p (farkasPat wps p t) := ⟨t, ht, fun _ => rfl⟩
      have hσmem : (farkasPat wps p t) ∈ fPats := by
        rw [hfPats]
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
          (decide_eq_true_eq).mpr hσr⟩
      have hpair : (farkasVec off wps p cap (farkasPat wps p t), farkasRep off wps p (farkasPat wps p t)) ∈ mapped := by
        rw [hmapped]
        exact List.mem_map.mpr ⟨(farkasPat wps p t), hσmem, rfl⟩
      have hmem : (farkasVec off wps p cap (farkasPat wps p t), farkasRep off wps p (farkasPat wps p t)) ∈ vs := by
        rw [hvs]
        exact List.mem_cons.mpr (Or.inr hpair)
      have hcond : qdot y (farkasVec off wps p cap (farkasPat wps p t)) ≤ 0 :=
        hy (farkasVec off wps p cap (farkasPat wps p t),
          farkasRep off wps p (farkasPat wps p t)) hmem
      have hexp : qdot y (farkasVec off wps p cap (farkasPat wps p t))
          = ((∑ i : Fin wps.length,
              (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
                else 0))
            + (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0))
            + y (Sum.inr ()) * (cap : ℚ) := by
        unfold qdot
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            show y (Sum.inl (Sum.inl i)) * farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inl i)) = _
            rw [show farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inl i))
                  = (if termSat (farkasRep off wps p (farkasPat wps p t))
                      (farkasPt wps p (Sum.inl (Sum.inl i))) then (1 : ℚ) else 0) from rfl,
              (farkasRep_spec off wps p (farkasPat wps p t) hσr).2 (Sum.inl (Sum.inl i))]
            simp only [farkasPat]
            show y (Sum.inl (Sum.inl i))
                * (if termSat t (farkasPtE wps i) then (1 : ℚ) else 0)
              = (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i)) else 0)
            cases hb : termSat t (farkasPtE wps i) <;> simp [hb]
          · show y (Sum.inl (Sum.inr ())) * farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inr ())) = _
            rw [show farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inr ()))
                  = (if termSat (farkasRep off wps p (farkasPat wps p t))
                      (farkasPt wps p (Sum.inl (Sum.inr ()))) then (1 : ℚ) else 0) from rfl,
              (farkasRep_spec off wps p (farkasPat wps p t) hσr).2 (Sum.inl (Sum.inr ()))]
            simp only [farkasPat]
            show y (Sum.inl (Sum.inr ()))
                * (if termSat t p then (1 : ℚ) else 0)
              = (if termSat t p then y (Sum.inl (Sum.inr ())) else 0)
            cases hb : termSat t p <;> simp [hb]
      rw [hexp] at hcond
      exact hcond
    -- the two cases on the objective coordinate
    rcases lt_or_eq_of_le hsle with hsneg | hs0
    · -- the scaled separator vector itself beats the mass
      have hnegs : (0 : ℚ) < -(y (Sum.inr () : farkasCoord wps)) := by linarith
      have hnez : -(y (Sum.inr () : farkasCoord wps)) ≠ 0 := ne_of_gt hnegs
      have hsupL : ∀ e ∈ ((List.finRange wps.length).map
            (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i)) / -(y (Sum.inr () : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ())) / -(y (Sum.inr () : farkasCoord wps)))]),
          e.1 = p ∨ e.1 ∈ wps.map Prod.fst := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he1 | he2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he1
          exact Or.inr (farkasPtE_mem wps i)
        · rw [List.mem_singleton.mp he2]
          exact Or.inl rfl
      have hfeasL : ∀ t : List Lit, admissible t off = true →
          loadQ t ((List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps)
                / -(y (Sum.inr () : farkasCoord wps))))
              ++ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
                / -(y (Sum.inr () : farkasCoord wps)))]) ≤ (cap : ℚ) := by
        intro t ht
        have hsplit : ∀ i : Fin wps.length,
            (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0)
              = (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
                else 0) / -(y (Sum.inr () : farkasCoord wps)) := by
          intro i
          cases hb : termSat t (farkasPtE wps i) <;> simp [hb]
        have hsplit2 : (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0)
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0)
              / -(y (Sum.inr () : farkasCoord wps)) := by
          cases hb : termSat t p <;> simp [hb]
        have hsingle : loadQ t [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)))]
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0) := by
          rw [loadQ_single]
        rw [loadQ_append, loadQ_finRange t wps.length (farkasPtE wps)
          (fun i => y (Sum.inl (Sum.inl i) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))), hsingle,
          Finset.sum_congr rfl (fun x _ => hsplit x), hsplit2]
        have hLy := hcondOfT t ht
        have hcap : (cap : ℚ) * -(y (Sum.inr () : farkasCoord wps))
            = -(y (Sum.inr () : farkasCoord wps) * (cap : ℚ)) := by ring
        have hge2 : (0:ℚ) ≤ -(y (Sum.inr () : farkasCoord wps)) * -(y (Sum.inr () : farkasCoord wps)) :=
          mul_self_nonneg _
        have hfact : ∑ x : Fin wps.length,
              (if termSat t (farkasPtE wps x) then y (Sum.inl (Sum.inl x) : farkasCoord wps)
                else 0) / -(y (Sum.inr () : farkasCoord wps))
            = (∑ x : Fin wps.length,
                if termSat t (farkasPtE wps x) then y (Sum.inl (Sum.inl x) : farkasCoord wps)
                  else 0) / -(y (Sum.inr () : farkasCoord wps)) :=
          (Finset.sum_div _ _ _).symm
        rw [hfact, div_add_div_self _ _ _ hnez]
        exact (div_le_iff₀ hnegs).mpr (by linarith)
      have hmass : dualMassQ ((List.finRange wps.length).map
            (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps)))])
          = ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
              / -(y (Sum.inr () : farkasCoord wps))
            + y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))) := by
        rw [dualMassQ_append, dualMassQ_finRange]
        have hfact2 : ∑ c : Fin wps.length,
              y (Sum.inl (Sum.inl c) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))
            = (∑ c : Fin wps.length, y (Sum.inl (Sum.inl c) : farkasCoord wps))
              / -(y (Sum.inr () : farkasCoord wps)) :=
          (Finset.sum_div _ _ _).symm
        rw [hfact2]
        have hsingle2 : dualMassQ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)))]
            = y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) := by
          rw [dualMassQ_single]
        rw [hsingle2]
      have hcomb : (∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
            / -(y (Sum.inr () : farkasCoord wps))
          + y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))
        = (((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps)))
            + y (Sum.inl (Sum.inr ()) : farkasCoord wps))
          / -(y (Sum.inr () : farkasCoord wps)) := by
        exact div_add_div_self _ _ _ hnez
      have hbeat := hno _ hsupL hfeasL
      rw [hmass, hcomb] at hbeat
      have hXgt : ((dualMass wps : ℕ) : ℚ) * -(y (Sum.inr () : farkasCoord wps))
          < ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ()))) := by
        rw [show ((dualMass wps : ℕ) : ℚ) * -(y (Sum.inr () : farkasCoord wps))
            = -(y (Sum.inr ()) * ((dualMass wps : ℕ) : ℚ)) from by ring]
        linarith
      have hlt : ((dualMass wps : ℕ) : ℚ)
          < ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ())))
            / -(y (Sum.inr () : farkasCoord wps)) := (lt_div_iff₀ hnegs).mpr hXgt
      linarith
    · -- s = 0: the witness itself plus the separator vector beats the mass
      have hsupL : ∀ e ∈ ((wps.map (fun e => (e.1, (e.2 : ℚ)))
            ++ (List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i)))))
            ++ [(p, y (Sum.inl (Sum.inr ())))]),
          e.1 = p ∨ e.1 ∈ wps.map Prod.fst := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he1 | he2
        · rcases List.mem_append.mp he1 with he11 | he12
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he11
            exact Or.inr (List.mem_map_of_mem (f := Prod.fst) hx)
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he12
            exact Or.inr (farkasPtE_mem wps i)
        · rw [List.mem_singleton.mp he2]
          exact Or.inl rfl
      have hfeasL : ∀ t : List Lit, admissible t off = true →
          loadQ t ((wps.map (fun e => (e.1, (e.2 : ℚ)))
              ++ (List.finRange wps.length).map
                (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps))))
              ++ [(p, y (Sum.inl (Sum.inr ())))]) ≤ (cap : ℚ) := by
        intro t ht
        have hsingle : loadQ t [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps))]
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0) := by
          rw [loadQ_single]
        rw [loadQ_append, loadQ_append, loadQ_map_cast,
          loadQ_finRange t wps.length (farkasPtE wps)
            (fun i => y (Sum.inl (Sum.inl i) : farkasCoord wps)), hsingle]
        have hLy := hcondOfT t ht
        rw [hs0] at hLy
        simp at hLy
        have hwf : ((loadW t wps : ℕ) : ℚ) ≤ (cap : ℚ) := Nat.cast_le.mpr (hfeas t ht)
        linarith
      have hmass : dualMassQ ((wps.map (fun e => (e.1, (e.2 : ℚ)))
            ++ (List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ())))])
          = ((dualMass wps : ℕ) : ℚ)
            + ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
              + y (Sum.inl (Sum.inr ()))) := by
        rw [dualMassQ_append, dualMassQ_append, dualMassQ_map_cast, dualMassQ_finRange]
        have hsingle2 : dualMassQ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps))]
            = y (Sum.inl (Sum.inr ()) : farkasCoord wps) := by
          rw [dualMassQ_single]
        rw [hsingle2]
        ring
      have hbeat := hno _ hsupL hfeasL
      rw [hmass] at hbeat
      rw [hs0] at hyb
      simp at hyb
      linarith
