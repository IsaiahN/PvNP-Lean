import LeanReceipts.Block2
import Mathlib.Tactic

open Dual

namespace Dual

/-! ### the adjustOne atoms -/

theorem adjustOne_eq_adjustOneNat (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    adjustOne demote promote x = adjustOneNat demote promote x := rfl

theorem adjustOne_point (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : (adjustOne demote promote x).1 = x.1 := by
  unfold adjustOne
  split
  · rfl
  · cases h : promote.lookup x.1 with
    | none => rfl
    | some dp => rfl

/-! ### the per-cube load bookkeeping -/

/-- The demoted mass landing on cube `t`. -/
def demotedLoadOn (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x => acc + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)) 0

/-- The promoted mass landing on cube `t`. -/
def promotedLoadOn (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x =>
    acc + (if termSat t x.1 then promotedPartAt promote x else 0)) 0

theorem loadW_cons (t : List Lit) (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t (x :: tl) = (if termSat t x.1 then x.2 else 0) + loadW t tl := by
  unfold loadW
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 then x.2 else 0))]
  simp

theorem loadW_map_cons (t : List Lit) (f : List Bool × Nat → List Bool × Nat)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t ((x :: tl).map f) = (if termSat t (f x).1 then (f x).2 else 0) + loadW t (tl.map f) := by
  simp only [List.map_cons]
  exact loadW_cons t (f x) (tl.map f)

theorem demotedLoadOn_cons (demote : List (List Bool)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    demotedLoadOn demote t (x :: tl)
      = (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        + demotedLoadOn demote t tl := by
  unfold demotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 && demote.contains pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 && demote.contains x.1 then x.2 else 0))]
  simp

theorem promotedLoadOn_cons (promote : List (List Bool × Nat)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    promotedLoadOn promote t (x :: tl)
      = (if termSat t x.1 then promotedPartAt promote x else 0)
        + promotedLoadOn promote t tl := by
  unfold promotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then promotedPartAt promote pr else 0)) tl
      (0 + (if termSat t x.1 then promotedPartAt promote x else 0))]
  simp

/-- THE PER-CUBE LOAD-CHANGE IDENTITY (the budget argument's sub-lemma (a)). -/
theorem loadW_adjust_parts (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    loadW t (adjust wps [] demote promote) + demotedLoadOn demote t wps
      = loadW t wps + promotedLoadOn promote t wps := by
  have hmap : adjust wps [] demote promote = wps.map (adjustOne demote promote) := by
    unfold adjust; simp
  rw [hmap]
  induction wps with
  | nil => rfl
  | cons x tl ih =>
    have ih' : loadW t (tl.map (adjustOne demote promote)) + demotedLoadOn demote t tl
        = loadW t tl + promotedLoadOn promote t tl :=
      ih (fun y hy => hdisj y (by simp [hy])) (by unfold adjust; simp)
    have hval : ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp) :=
      hdisj x (by simp)
    have hpt := adjustOne_point demote promote x
    have hid := adjustOneNat_id demote promote x hval
    have hstep : (if termSat t (adjustOne demote promote x).1 then (adjustOne demote promote x).2 else 0)
        + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        = (if termSat t x.1 then x.2 else 0)
          + (if termSat t x.1 then promotedPartAt promote x else 0) := by
      cases hs : termSat t x.1 with
      | false =>
        rw [hpt, hs]
        simp
      | true =>
        rw [hpt, hs]
        simp only [Bool.true_and]
        have hid' : (adjustOne demote promote x).2 + demotedPartAt demote x
            = x.2 + promotedPartAt promote x := by
          rw [adjustOne_eq_adjustOneNat]; exact hid
        show (adjustOne demote promote x).2 + demotedPartAt demote x
          = x.2 + promotedPartAt promote x
        exact hid'
    rw [loadW_map_cons t (adjustOne demote promote) x tl,
        demotedLoadOn_cons demote t x tl,
        loadW_cons t x tl,
        promotedLoadOn_cons promote t x tl]
    omega

/-- The demotion transfer (sub-lemma (c), demote side). -/
theorem demotedLoadOn_cons_self (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat)
    (hsat : termSat t x.1 = true) (hdem : demote.contains x.1 = true) :
    demotedPartAt demote x ≤ demotedLoadOn demote t (x :: wps) := by
  rw [demotedLoadOn_cons demote t x wps]
  have h1 : (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
      = demotedPartAt demote x := by
    unfold demotedPartAt
    rw [hsat, hdem]
    rfl
  omega

theorem demotedLoadOn_ge (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat) (hx : x ∈ wps)
    (hsat : termSat t x.1 = true) (hdem : demote.contains x.1 = true) :
    demotedPartAt demote x ≤ demotedLoadOn demote t wps := by
  induction wps with
  | nil => exact absurd hx (by simp)
  | cons y tl ih =>
    by_cases hyx : x = y
    · rw [hyx] at hsat hdem ⊢
      exact demotedLoadOn_cons_self demote t tl y hsat hdem
    · rw [demotedLoadOn_cons demote t y tl]
      rcases List.mem_cons.mp hx with h1 | h2
      · exact absurd h1 hyx
      · have ih' := ih h2
        omega

/-- The promotion transfer (sub-lemma (c), promote side). -/
theorem promotedLoadOn_cons_self (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat)
    (hsat : termSat t x.1 = true) :
    promotedPartAt promote x ≤ promotedLoadOn promote t (x :: wps) := by
  rw [promotedLoadOn_cons promote t x wps]
  have h1 : (if termSat t x.1 then promotedPartAt promote x else 0)
      = promotedPartAt promote x := by
    rw [hsat]; rfl
  omega

theorem promotedLoadOn_ge (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat) (hx : x ∈ wps)
    (hsat : termSat t x.1 = true) :
    promotedPartAt promote x ≤ promotedLoadOn promote t wps := by
  induction wps with
  | nil => exact absurd hx (by simp)
  | cons y tl ih =>
    by_cases hyx : x = y
    · rw [hyx] at hsat ⊢
      exact promotedLoadOn_cons_self promote t tl y hsat
    · rw [promotedLoadOn_cons promote t y tl]
      rcases List.mem_cons.mp hx with h1 | h2
      · exact absurd h1 hyx
      · have ih' := ih h2
        omega

/-- THE PER-TIGHT-CUBE BUDGET, p-covering case (sub-lemma (b)). -/
theorem tight_cube_budget_cov (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) (cap : Nat)
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (htight : loadW t wps = cap)
    (hcl : loadW t (adjust wps [] demote promote) ≤ cap - 1) :
    promotedLoadOn promote t wps + 1 ≤ demotedLoadOn demote t wps := by
  have h := loadW_adjust_parts t wps demote promote hdisj
  omega

/-- THE PER-TIGHT-CUBE BUDGET, non-covering case (sub-lemma (b)). -/
theorem tight_cube_budget_nocov (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) (cap : Nat)
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (htight : loadW t wps = cap)
    (hsl : loadW t (adjust wps [] demote promote) ≤ cap) :
    promotedLoadOn promote t wps ≤ demotedLoadOn demote t wps := by
  have h := loadW_adjust_parts t wps demote promote hdisj
  omega

/-! ### the fold helpers -/

theorem foldl_sum_congr {α : Type} (l : List α) (g h : α → Nat)
    (hgh : ∀ x ∈ l, g x = h x) :
    List.foldl (fun acc x => acc + g x) 0 l = List.foldl (fun acc x => acc + h x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_gen g tl (0 + g y), foldl_gen h tl (0 + h y), hgh y (by simp),
      ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))]

theorem foldl_sum_mono {α : Type} (l : List α) (g h : α → Nat)
    (hgh : ∀ x ∈ l, g x ≤ h x) :
    List.foldl (fun acc x => acc + g x) 0 l ≤ List.foldl (fun acc x => acc + h x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    have hy := hgh y (by simp)
    have hIH : List.foldl (fun acc x => acc + g x) 0 tl
        ≤ List.foldl (fun acc x => acc + h x) 0 tl :=
      ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    rw [foldl_gen g tl (0 + g y), foldl_gen h tl (0 + h y)]
    omega

theorem foldl_sum_scale {α : Type} (c : Nat) (k : α → Nat) (l : List α) :
    List.foldl (fun acc x => acc + c * k x) 0 l = c * List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_gen (fun x => c * k x) tl (0 + c * k y), foldl_gen k tl (0 + k y), ih,
      Nat.mul_add]
    simp [Nat.zero_add]

/-- The accumulator-shift for the SPLIT-shaped fold (the integrand written
`acc + k1 x + k2 x`). -/
theorem foldl_split_gen {α : Type} (k1 k2 : α → Nat) (l : List α) (a : Nat) :
    List.foldl (fun acc x => acc + k1 x + k2 x) a l
      = a + List.foldl (fun acc x => acc + k1 x + k2 x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [ih ((a + k1 y) + k2 y), ih ((0 + k1 y) + k2 y)]
    omega

/-- The pointwise congruence for SPLIT-shaped folds. -/
theorem foldl_sum_congr2 {α : Type} (l : List α) (k1 k2 h1 h2 : α → Nat)
    (hgh : ∀ x ∈ l, k1 x + k2 x = h1 x + h2 x) :
    List.foldl (fun acc x => acc + k1 x + k2 x) 0 l
      = List.foldl (fun acc x => acc + h1 x + h2 x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have hy := hgh y (by simp)
    have hIH := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
    have hL : List.foldl (fun acc x => acc + k1 x + k2 x) 0 (y :: tl)
        = ((0 + k1 y) + k2 y) + List.foldl (fun acc x => acc + k1 x + k2 x) 0 tl := by
      simp only [List.foldl_cons]
      rw [foldl_split_gen k1 k2 tl ((0 + k1 y) + k2 y)]
    have hR : List.foldl (fun acc x => acc + h1 x + h2 x) 0 (y :: tl)
        = ((0 + h1 y) + h2 y) + List.foldl (fun acc x => acc + h1 x + h2 x) 0 tl := by
      simp only [List.foldl_cons]
      rw [foldl_split_gen h1 h2 tl ((0 + h1 y) + h2 y)]
    rw [hL, hR]
    omega

/-! ### the weighted cube-family machinery -/

/-- The weighted fold: the family `lam` of (cube, weight) pairs, integrated
against the cube-function `f`. -/
def wsum (f : List Lit → Nat) (lam : List (List Lit × Nat)) : Nat :=
  lam.foldl (fun acc pr => acc + pr.2 * f pr.1) 0

/-- The cube-function: 1 on cubes covering `v`, 0 elsewhere. -/
def covIntegrand (v : List Bool) (t : List Lit) : Nat := if termSat t v then 1 else 0

/-- The cube-function: 1 on cubes covering `p`. -/
def pIntegrand (p : List Bool) (t : List Lit) : Nat := if termSat t p then 1 else 0

/-- The cube-function: the constant `c`. -/
def constIntegrand (c : Nat) (t : List Lit) : Nat := c

/-- The cube-function: the pointwise sum. -/
def addIntegrand (f g : List Lit → Nat) (t : List Lit) : Nat := f t + g t

/-- The cube-function: the pointwise scale. -/
def scaleIntegrand (c : Nat) (f : List Lit → Nat) (t : List Lit) : Nat := c * f t

/-- The cube-function: the adjusted units-free load. -/
def adjLoadOf (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (t : List Lit) : Nat :=
  loadW t (adjust wps [] demote promote)

/-- The cube-function: the old load. -/
def oldLoadOf (wps : List (List Bool × Nat)) (t : List Lit) : Nat := loadW t wps

/-- THE Λ-FUNCTION of a weighted cube family: the total family weight landing
on the point `v` (the certificate's coverage coefficient). -/
def wLambda (lam : List (List Lit × Nat)) (v : List Bool) : Nat := wsum (covIntegrand v) lam

/-- THE P-UNIT: the total family weight on p-covering cubes. -/
def wPunit (lam : List (List Lit × Nat)) (p : List Bool) : Nat := wsum (pIntegrand p) lam

/-- THE FAMILY WEIGHT: the total weight of the cube family. -/
def wTotal (lam : List (List Lit × Nat)) : Nat :=
  lam.foldl (fun acc pr => acc + pr.2) 0

theorem wsum_cons (f : List Lit → Nat) (lam : List (List Lit × Nat)) (pr : List Lit × Nat) :
    wsum f (pr :: lam) = pr.2 * f pr.1 + wsum f lam := by
  unfold wsum
  simp only [List.foldl_cons]
  rw [foldl_gen (fun pr' => pr'.2 * f pr'.1) lam (0 + pr.2 * f pr.1)]
  simp

theorem wsum_add (f g : List Lit → Nat) (lam : List (List Lit × Nat)) :
    wsum (addIntegrand f g) lam = wsum f lam + wsum g lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons (addIntegrand f g) tl pr, wsum_cons f tl pr, wsum_cons g tl pr, ih]
    have h1 : addIntegrand f g pr.1 = f pr.1 + g pr.1 := rfl
    rw [h1, Nat.mul_add]
    ring

theorem wsum_congr (f g : List Lit → Nat) (lam : List (List Lit × Nat))
    (hfg : ∀ pr ∈ lam, f pr.1 = g pr.1) :
    wsum f lam = wsum g lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons f tl pr, wsum_cons g tl pr,
        ih (fun y hy => hfg y (by simp [hy])), hfg pr (by simp)]

theorem wsum_scale (c : Nat) (f : List Lit → Nat) (lam : List (List Lit × Nat)) :
    wsum (scaleIntegrand c f) lam = c * wsum f lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons (scaleIntegrand c f) tl pr, wsum_cons f tl pr, ih]
    have h1 : scaleIntegrand c f pr.1 = c * f pr.1 := rfl
    rw [h1, Nat.mul_left_comm, Nat.mul_add]

theorem wsum_const (c : Nat) (lam : List (List Lit × Nat)) :
    wsum (constIntegrand c) lam = c * wTotal lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    have hw : wTotal (pr :: tl) = pr.2 + wTotal tl := by
      unfold wTotal
      simp only [List.foldl_cons]
      rw [foldl_gen (fun pr' => pr'.2) tl (0 + pr.2)]
      simp
    rw [wsum_cons (constIntegrand c) tl pr, ih, hw]
    have h1 : constIntegrand c pr.1 = c := rfl
    rw [h1, Nat.mul_add, Nat.mul_comm pr.2 c]

/-- The weighted-fold interchange: the family-integrated load over `l`
equals the entry-fold with the Λ-coefficients (the two folds commute). -/
theorem wsum_loadW (lam : List (List Lit × Nat)) (l : List (List Bool × Nat)) :
    wsum (oldLoadOf l) lam
      = l.foldl (fun acc x => acc + x.2 * wLambda lam x.1) 0 := by
  induction l with
  | nil =>
    rw [wsum_congr (oldLoadOf []) (constIntegrand 0) lam (fun pr _ => rfl),
      wsum_const 0 lam, Nat.zero_mul]
    rfl
  | cons x tl ih =>
    have hpt : ∀ (t : List Lit), oldLoadOf (x :: tl) t
        = addIntegrand (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl) t := by
      intro t
      unfold oldLoadOf addIntegrand scaleIntegrand covIntegrand
      rw [loadW_cons t x tl]
      cases hb : termSat t x.1 <;> simp [hb]
    rw [wsum_congr (oldLoadOf (x :: tl))
        (addIntegrand (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl)) lam
        (fun pr _ => hpt pr.1),
      wsum_add (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl) lam]
    have h2 : wsum (scaleIntegrand x.2 (covIntegrand x.1)) lam = x.2 * wLambda lam x.1 := by
      unfold wLambda
      rw [wsum_scale x.2 (covIntegrand x.1) lam]
    rw [h2, ih]
    simp only [List.foldl_cons]
    rw [foldl_gen (fun y => y.2 * wLambda lam y.1) tl (0 + x.2 * wLambda lam x.1)]
    simp

/-- The map-fold rearrangement. -/
theorem fold_loadW_map (lam : List (List Lit × Nat)) (f : List Bool × Nat → List Bool × Nat)
    (l : List (List Bool × Nat)) :
    (l.map f).foldl (fun acc y => acc + y.2 * wLambda lam y.1) 0
      = l.foldl (fun acc x => acc + (f x).2 * wLambda lam (f x).1) 0 := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_gen (fun y => y.2 * wLambda lam y.1) (tl.map f) (0 + (f x).2 * wLambda lam (f x).1),
        foldl_gen (fun z => (f z).2 * wLambda lam (f z).1) tl (0 + (f x).2 * wLambda lam (f x).1),
        ih]

/-- THE LIFTED PER-CUBE LOAD-CHANGE IDENTITY (the certificate chain's core
bridge). -/
theorem wsum_adjust_parts (lam : List (List Lit × Nat)) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    wsum (adjLoadOf wps demote promote) lam
      + wps.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0
      = wsum (oldLoadOf wps) lam
        + wps.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 := by
  have hmap : ∀ (t : List Lit), adjLoadOf wps demote promote t
      = oldLoadOf (wps.map (adjustOne demote promote)) t := by
    intro t
    unfold adjLoadOf oldLoadOf
    rw [show adjust wps [] demote promote = wps.map (adjustOne demote promote) ++ [] from rfl]
    simp
  rw [wsum_congr (adjLoadOf wps demote promote)
      (oldLoadOf (wps.map (adjustOne demote promote))) lam (fun pr _ => hmap pr.1),
    wsum_loadW lam (wps.map (adjustOne demote promote)),
    fold_loadW_map lam (adjustOne demote promote) wps,
    wsum_loadW lam wps]
  rw [foldl_sum_congr wps
      (fun x => (adjustOne demote promote x).2 * wLambda lam (adjustOne demote promote x).1)
      (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
      (fun x _ => by rw [adjustOne_point demote promote x])]
  have hpt2 : ∀ x ∈ wps,
      (adjustOne demote promote x).2 * wLambda lam x.1
        + demotedPartAt demote x * wLambda lam x.1
        = x.2 * wLambda lam x.1 + promotedPartAt promote x * wLambda lam x.1 := by
    intro x hx
    have hid : (adjustOneNat demote promote x).2 + demotedPartAt demote x
        = x.2 + promotedPartAt promote x :=
      adjustOneNat_id demote promote x (hdisj x hx)
    rw [← adjustOne_eq_adjustOneNat] at hid
    calc (adjustOne demote promote x).2 * wLambda lam x.1
          + demotedPartAt demote x * wLambda lam x.1
        = ((adjustOne demote promote x).2 + demotedPartAt demote x) * wLambda lam x.1 :=
          (Nat.add_mul _ _ _).symm
      _ = (x.2 + promotedPartAt promote x) * wLambda lam x.1 := by rw [hid]
      _ = x.2 * wLambda lam x.1 + promotedPartAt promote x * wLambda lam x.1 :=
          Nat.add_mul _ _ _
  rw [← foldl_split (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
        (fun x => demotedPartAt demote x * wLambda lam x.1) wps 0,
    ← foldl_split (fun x => x.2 * wLambda lam x.1)
        (fun x => promotedPartAt promote x * wLambda lam x.1) wps 0,
    foldl_sum_congr2 wps
      (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
      (fun x => demotedPartAt demote x * wLambda lam x.1)
      (fun x => x.2 * wLambda lam x.1)
      (fun x => promotedPartAt promote x * wLambda lam x.1) hpt2]

/-- **THE CERTIFICATE'S MASS-NET** (proven): the dual certificate plus the
witness's headroom/slack clauses force the mass-net to FAIL strictly: the
promoted part plus one is at most the demoted part. -/
theorem certificate_mass_net (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (lam : List (List Lit × Nat))
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (hsup : ∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap)
    (hprom : ∀ x ∈ wps, promotedPartAt promote x > 0 → 1 ≤ wLambda lam x.1)
    (hdem : ∀ x ∈ wps, demote.contains x.1 = true → wLambda lam x.1 ≤ 1)
    (hpunit : 1 ≤ wPunit lam p) :
    promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps := by
  -- the per-cube budget: every family cube's promotions (+ the p-unit on
  -- p-covering cubes) are paid by its demotions
  have hpc : ∀ pr ∈ lam,
      pr.2 * adjLoadOf wps demote promote pr.1 + pr.2 * pIntegrand p pr.1 ≤ pr.2 * cap := by
    intro pr hmem
    obtain ⟨hadm, htight⟩ := hsup pr hmem
    by_cases hz : pr.2 = 0
    · have h1 : pr.2 * adjLoadOf wps demote promote pr.1 = 0 := by rw [hz]; rfl
      have h2 : pr.2 * pIntegrand p pr.1 = 0 := by rw [hz]; rfl
      have h3 : pr.2 * cap = 0 := by rw [hz]; rfl
      omega
    · by_cases hp : termSat pr.1 p = true
      · have hcl := hcov pr.1 hadm hp
        have hm1 : pr.2 * adjLoadOf wps demote promote pr.1 ≤ pr.2 * (cap - 1) :=
          Nat.mul_le_mul_left _ hcl
        have h2 : pr.2 * pIntegrand p pr.1 = pr.2 := by
          unfold pIntegrand; rw [hp]; rfl
        have hm2 : pr.2 * (cap - 1) + pr.2 = pr.2 * cap := by
          have hc : cap - 1 + 1 = cap := by omega
          rw [← Nat.mul_one pr.2, ← Nat.mul_add pr.2 (cap - 1) 1, hc]
        omega
      · have hpf : termSat pr.1 p = false := by
          cases hpp : termSat pr.1 p with
          | true => exact absurd hpp hp
          | false => rfl
        have hsl := hslack pr.1 hadm hpf
        have hm1 : pr.2 * adjLoadOf wps demote promote pr.1 ≤ pr.2 * cap :=
          Nat.mul_le_mul_left _ hsl
        have h2 : pr.2 * pIntegrand p pr.1 = 0 := by
          unfold pIntegrand
          rw [hpf]; rfl
        omega
  -- fold the per-cube budget
  have h2 : wsum (adjLoadOf wps demote promote) lam
      = List.foldl (fun acc pr => acc + pr.2 * adjLoadOf wps demote promote pr.1) 0 lam := rfl
  have h3 : wPunit lam p
      = List.foldl (fun acc pr => acc + pr.2 * pIntegrand p pr.1) 0 lam := rfl
  have h4 : List.foldl (fun acc pr => acc + (pr.2 * adjLoadOf wps demote promote pr.1
        + pr.2 * pIntegrand p pr.1)) 0 lam
      = wsum (adjLoadOf wps demote promote) lam + wPunit lam p := by
    rw [foldl_split (fun pr => pr.2 * adjLoadOf wps demote promote pr.1)
        (fun pr => pr.2 * pIntegrand p pr.1) lam 0, h2, h3]
  have h5 : List.foldl (fun acc pr => acc + (pr.2 * adjLoadOf wps demote promote pr.1
        + pr.2 * pIntegrand p pr.1)) 0 lam
      ≤ List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam :=
    foldl_sum_mono lam
      (fun pr => pr.2 * adjLoadOf wps demote promote pr.1 + pr.2 * pIntegrand p pr.1)
      (fun pr => pr.2 * cap) hpc
  have h6 : List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam = cap * wTotal lam := by
    rw [foldl_sum_congr lam (fun pr => pr.2 * cap) (fun pr => cap * pr.2)
        (fun pr _ => Nat.mul_comm _ _),
      foldl_sum_scale cap (fun pr => pr.2) lam]
    rfl
  have hB : wsum (adjLoadOf wps demote promote) lam + wPunit lam p ≤ cap * wTotal lam := by
    rw [← h4]; exact Nat.le_trans h5 h6
  -- the old-load side is the family's tight capacity
  have hOld : wsum (oldLoadOf wps) lam = cap * wTotal lam := by
    rw [wsum_congr (oldLoadOf wps) (constIntegrand cap) lam (fun pr _ => (hsup pr _).2),
      wsum_const cap lam]
  have hA := wsum_adjust_parts lam wps demote promote hdisj
  rw [hOld] at hA
  -- the pointwise entry bounds (the certificate's coverage conditions)
  have hpw : ∀ x ∈ wps, promotedPartAt promote x
      ≤ promotedPartAt promote x * wLambda lam x.1 := by
    intro x hx
    by_cases hp0 : promotedPartAt promote x = 0
    · rw [hp0, Nat.zero_mul]
    · have hpos : promotedPartAt promote x > 0 := by omega
      have hΛ := hprom x hx hpos
      have hmul := Nat.mul_le_mul_left (promotedPartAt promote x) hΛ
      rw [Nat.mul_one] at hmul
      omega
  have hdw : ∀ x ∈ wps, demotedPartAt demote x * wLambda lam x.1
      ≤ demotedPartAt demote x := by
    intro x hx
    by_cases hmem : demote.contains x.1 = true
    · have hΛ := hdem x hx hmem
      have hEq : demotedPartAt demote x = x.2 := by unfold demotedPartAt; rw [hmem]
      rw [hEq]
      have hmul := Nat.mul_le_mul_left x.2 hΛ
      rw [Nat.mul_one] at hmul
      omega
    · have hb : demote.contains x.1 = false := by
        cases hb' : demote.contains x.1 with
        | true => exact absurd hb' hmem
        | false => rfl
      have hEq : demotedPartAt demote x = 0 := by unfold demotedPartAt; rw [hb]
      rw [hEq, Nat.zero_mul]
  have hPN : promotedPartNat promote wps
      = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 wps := rfl
  have hDN : demotedPartNat demote wps
      = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 wps := rfl
  have hP1 : promotedPartNat promote wps
      ≤ wps.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 wps := by
    rw [hPN]
    exact foldl_sum_mono wps (fun x => promotedPartAt promote x)
      (fun x => promotedPartAt promote x * wLambda lam x.1) hpw
  have hD1 : wps.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0 wps
      ≤ demotedPartNat demote wps := by
    rw [hDN]
    exact foldl_sum_mono wps (fun x => demotedPartAt demote x * wLambda lam x.1)
      (fun x => demotedPartAt demote x) hdw
  have hmid : wps.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 wps
      + wPunit lam p
      ≤ wps.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0 wps := by
    omega
  omega

end Dual

