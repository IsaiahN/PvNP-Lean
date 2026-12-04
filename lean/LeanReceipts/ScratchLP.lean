import LeanReceipts.Block2
import Mathlib.Tactic

/-!
# ScratchLP — the §10 draft (the LP-duality formalization), developed
against the Block2 olean before being pasted into Block2.lean §10.
**No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-! ## §10.0 — the LP layer's premise definitions (ℕ) -/

/-- **THE PACKING-OPTIMALITY PREMISE** (the formal proxy of "at the covering
LP's fractional optimum"): no feasible assignment list beats the dual's
mass. The quantifier is over ALL assignment lists (any point, any weight)
— the point-packing LP's optimality in its ℕ-list form. -/
def lpPackingOptimal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) : Prop :=
  ∀ w' : List (List Bool × Nat),
    (∀ t : List Lit, admissible t off = true → loadW t w' ≤ cap) →
    dualMass w' ≤ dualMass wps

/-- **THE CHARGE CERTIFICATE** (the demote-side-normalized dual
certificate): a family of TIGHT admissible cubes whose Λ-function is
identically 1 on the support and whose p-covering weight is at least the
unit. The demote-side charge bound (Λ ≤ 1 on the demote class) is FREE
under Λ ≡ 1 — this normalization IS the certificate content the mass-net
consumes (`certificate_mass_net`). -/
def lpChargeCert (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (lam : List (List Lit × Nat)) : Prop :=
  (∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap) ∧
  (∀ q : List Bool, q ∈ wps.map Prod.fst → wLambda lam q = 1) ∧
  (1 ≤ wPunit lam p)

/-! ### the weak-duality interchange (ℕ, proven) -/

theorem wsum_le_cap_total (lam : List (List Lit × Nat)) (cap : Nat)
    (f : List Lit → Nat)
    (hf : ∀ pr ∈ lam, f pr.1 ≤ cap) :
    wsum f lam ≤ cap * wTotal lam := by
  unfold wsum
  refine le_trans (foldl_sum_mono lam (fun pr => pr.2 * f pr.1)
      (fun pr => pr.2 * cap) (fun pr hmem => Nat.mul_le_mul_left _ (hf pr hmem))) ?_
  rw [foldl_sum_congr lam (fun pr => pr.2 * cap) (fun pr => cap * pr.2)
      (fun pr _ => Nat.mul_comm _ _), foldl_sum_scale cap (fun pr => pr.2) lam]
  rfl

/-- **THE WEAK-DUALITY BOUND** (the certificate CERTIFIES the optimum it
was extracted from — the duality's easy half): a support-closed feasible
assignment never beats the mass under the charge certificate. -/
theorem lpChargeCert_no_beat_within (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (lam : List (List Lit × Nat)) (hcert : lpChargeCert off wps cap p lam)
    (x : List (List Bool × Nat))
    (hxsup : ∀ e ∈ x, e.1 ∈ wps.map Prod.fst)
    (hxfeas : ∀ t : List Lit, admissible t off = true → loadW t x ≤ cap) :
    dualMass x ≤ dualMass wps := by
  obtain ⟨hsup, hlam, _⟩ := hcert
  have hΛx : ∀ e ∈ x, wLambda lam e.1 = 1 := fun e he =>
    hlam e.1 (hxsup e he)
  have h1 : dualMass x
      ≤ x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 := by
    unfold dualMass
    refine foldl_sum_mono x (fun e => e.2)
      (fun e => e.2 * wLambda lam e.1) ?_
    intro e he
    rw [hΛx e he]
    simp
  have h2 : x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0
      = wsum (oldLoadOf x) lam := (wsum_loadW lam x).symm
  have h3 : wsum (oldLoadOf x) lam ≤ cap * wTotal lam := by
    refine wsum_le_cap_total lam cap (oldLoadOf x) ?_
    intro pr hmem
    exact hxfeas pr.1 (hsup pr hmem).1
  have h4 : cap * wTotal lam = dualMass wps := by
    have h4a : wsum (oldLoadOf wps) lam = cap * wTotal lam := by
      rw [wsum_congr (oldLoadOf wps) (constIntegrand cap) lam
          (fun pr hmem => (hsup pr hmem).2), wsum_const cap lam]
    have h4b : wsum (oldLoadOf wps) lam
        = wps.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 :=
      wsum_loadW lam wps
    have h4c : wps.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0
        = wps.foldl (fun acc e => acc + e.2) 0 := by
      refine foldl_sum_congr wps (fun e => e.2 * wLambda lam e.1)
        (fun e => e.2) ?_
      intro e he
      have hq : e.1 ∈ wps.map Prod.fst :=
        List.mem_map_of_mem (f := Prod.fst) he
      rw [hlam e.1 hq]
      simp
    rw [← h4a, h4b, h4c]
    rfl
  calc dualMass x
      ≤ x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 := h1
    _ = wsum (oldLoadOf x) lam := h2
    _ ≤ cap * wTotal lam := h3
    _ = dualMass wps := h4

/-! ### the stall-side theorems (ℕ premises, proven) -/

/-- **B2's SOUNDNESS HALF, FIFTH REPAIR** `stall_failure_explained_lp`
(proven, no sorry): the §8 hypothesis list with `hanti` REPLACED by the
LP-optimality premise `hLPopt : lpPackingOptimal off wps cap` — the
formal proxy of "at the covering LP's fractional optimum". Route: the
optimum forces the measured stall (`hstall`: no feasible assignment
reaches M + 1), and `stall_from_no_full_gain` localizes it to the
stall-condition. THE FALSIFIER ANATOMY (§10.3, kernel-checked): all three
falsifier instances FAIL `lpPackingOptimal` — the premise is not
refuted by them. Consumed: hcap, hLPopt. Carried but unconsumed by this
route: hfeas, hfrac, hp, hwell, hcol, htight, hfullCS. The fractional
rung's parity (hfrac) is the data-side rung receipt: the optimality
premise subsumes the rung structure (at the optimum no unit gain exists,
whatever the parity); the parity's formal role in §9's route (flatness +
2k = 2s+1) is here replaced by the optimality directly.
**No P vs NP claim.** -/
theorem stall_failure_explained_lp (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool) (s : Nat)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hfrac : 2 * dualMass wps = cap * (2 * s + 1))
    (hp : p ∉ wps.map Prod.fst ∧ p ∉ off)
    (hwell : ∀ x ∈ wps, x.1 ∉ off)
    (hcol : ∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
      collide t off q p = true)
    (htight : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
      admissible t off = true → covers t q = true → covers t p = true →
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap)
    (hLPopt : lpPackingOptimal off wps cap) :
    stallCond off wps cap p := by
  refine stall_from_no_full_gain off wps cap p hcap ?_
  intro w' hw'
  have h1 := hLPopt w' hw'
  omega

/-- **THE CERTIFICATE ROUTE** `stall_failure_explained_lp_cert` (proven,
no sorry): the mass-net consumption (`certificate_mass_net`) is now
LEGALLY FED — the certificate's demote-side charge bound (Λ ≤ 1 on the
demote class) is free under the charge certificate's Λ ≡ 1
normalization, and the p-unit is the certificate's own content. -/
theorem stall_failure_explained_lp_cert (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hcert : ∃ lam : List (List Lit × Nat), lpChargeCert off wps cap p lam) :
    stallCond off wps cap p := by
  obtain ⟨lam, hsup, hlam, hpunit⟩ := hcert
  unfold stallCond
  rintro ⟨demote, promote, hdisj, hnet, hcov, hslack⟩
  have hprom : ∀ x ∈ wps, promotedPartAt promote x > 0 →
      1 ≤ wLambda lam x.1 := by
    intro x hx _
    have hq : x.1 ∈ wps.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) hx
    have hle := hlam x.1 hq
    omega
  have hdem : ∀ x ∈ wps, demote.contains x.1 = true →
      wLambda lam x.1 ≤ 1 := by
    intro x hx _
    have hq : x.1 ∈ wps.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) hx
    have hle := hlam x.1 hq
    omega
  have hmass := certificate_mass_net off wps cap p demote promote lam hcap
    hdisj hcov hslack hsup hprom hdem hpunit
  omega

/-! ## §10.1 — the ℚ-layer (the LP's honest quantifier) -/

/-- The ℚ-load of a cube over a ℚ-assignment list. -/
def loadQ (t : List Lit) (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + (if termSat t e.1 then e.2 else 0)) 0

/-- The ℚ-mass of a ℚ-assignment list. -/
def dualMassQ (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + e.2) 0

/-- **THE SIGNED ℚ-OPTIMALITY PREMISE** (the LP's honest quantifier, the
Farkas route's premise): no SIGNED ℚ-assignment supported on the support
∪ {p} stays feasible and beats the mass. This is the support∪{p}-closed
packing LP's optimality — the premise whose LP-duality certificate IS
the charge certificate (the demote-side normalization Λ ≡ 1 and the
p-unit come out of its Farkas separation). Note the quantifier scopes:
`lpPackingOptimal` (ℕ-lists, all points) and `lpQOptimal` (signed ℚ,
support∪{p}-closed) are independent proxies; neither implies the other,
and the falsifier instances fail BOTH (§10.3). -/
def lpQOptimal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) : Prop :=
  ∀ l : List (List Bool × ℚ),
    (∀ e ∈ l, e.1 = p ∨ e.1 ∈ wps.map Prod.fst) →
    (∀ t : List Lit, admissible t off = true → loadQ t l ≤ (cap : ℚ)) →
    dualMassQ l ≤ ((dualMass wps : Nat) : ℚ)

/-! ### the ℚ-fold helpers -/

theorem qfoldl_start {α : Type} (k : α → ℚ) (l : List α) : ∀ a : ℚ,
    List.foldl (fun acc x => acc + k x) a l
      = a + List.foldl (fun acc x => acc + k x) 0 l := by
  intro a
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (a + k y), ih (0 + k y)]
    ring

theorem qfoldl_congr {α : Type} (l : List α) (k1 k2 : α → ℚ) : ∀ a : ℚ,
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

theorem qfoldl_nonneg {α : Type} (k : α → ℚ) (l : List α)
    (h : ∀ x ∈ l, 0 ≤ k x) :
    0 ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, qfoldl_start k tl (0 + k y)]
    have h1 : 0 ≤ k y := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem qfoldl_single {α : Type} (k : α → ℚ) : ∀ (l : List α) (a : α),
    a ∈ l → (∀ x ∈ l, 0 ≤ k x) →
    k a ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  intro l
  induction l with
  | nil => intro a ha _; exact absurd ha (by simp)
  | cons y tl ih =>
    intro a ha hnn
    rcases List.mem_cons.mp ha with heq | htl
    · rw [heq, List.foldl_cons, qfoldl_start k tl (0 + k y)]
      have h1 : 0 ≤ List.foldl (fun acc x => acc + k x) 0 tl :=
        qfoldl_nonneg k tl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have h2 : 0 ≤ k y := hnn y (by simp)
      linarith
    · rw [List.foldl_cons, qfoldl_start k tl (0 + k y)]
      have h1 := ih a htl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have h2 : 0 ≤ k y := hnn y (by simp)
      linarith

theorem qfoldl_eq_zero_of_nonneg {α : Type} (k : α → ℚ) (l : List α)
    (hn : ∀ x ∈ l, 0 ≤ k x)
    (hsum : List.foldl (fun acc x => acc + k x) 0 l = 0) :
    ∀ x ∈ l, k x = 0 := by
  intro x hx
  have h1 := qfoldl_single k l x hx hn
  have h2 := hn x hx
  rw [hsum] at h1
  linarith

theorem qfoldl_add {α : Type} (f g : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + (f x + g x)) 0 l
      = List.foldl (fun acc x => acc + f x) 0 l
        + List.foldl (fun acc x => acc + g x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun x => f x + g x) tl (0 + (f y + g y)),
      qfoldl_start f tl (0 + f y), qfoldl_start g tl (0 + g y), ih]
    ring

theorem qfoldl_mono {α : Type} (l : List α) (k1 k2 : α → ℚ)
    (h : ∀ x ∈ l, k1 x ≤ k2 x) :
    List.foldl (fun acc x => acc + k1 x) 0 l
      ≤ List.foldl (fun acc x => acc + k2 x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      qfoldl_start k1 tl (0 + k1 y), qfoldl_start k2 tl (0 + k2 y)]
    have hy := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem qfoldl_scale {α : Type} (c : ℚ) (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + c * k x) 0 l
      = c * List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun x => c * k x) tl (0 + c * k y),
      qfoldl_start k tl (0 + k y), ih]
    ring

theorem foldlNat_castQ {α : Type} (k : α → Nat) (l : List α) :
    (((l.foldl (fun acc x => acc + k x) 0 : Nat) : ℚ))
      = l.foldl (fun acc x => acc + (k x : ℚ)) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have hnat : (y :: tl).foldl (fun acc x => acc + k x) 0
        = k y + tl.foldl (fun acc x => acc + k x) 0 := by
      rw [List.foldl_cons, foldl_gen k tl (0 + k y)]
      simp
    rw [hnat]
    push_cast
    rw [ih, List.foldl_cons,
      qfoldl_start (fun x => (k x : ℚ)) tl (0 + (k y : ℚ))]
    push_cast
    ring

theorem dualMass_cast (l : List (List Bool × Nat)) :
    (((dualMass l : Nat) : ℚ)) = l.foldl (fun acc e => acc + (e.2 : ℚ)) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have h : dualMass (y :: tl) = y.2 + dualMass tl := by
      unfold dualMass
      rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + y.2)]
      simp
    rw [h]
    push_cast
    rw [ih, List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ)) tl (0 + (y.2 : ℚ))]
    push_cast
    ring

theorem dualMass_cons_cast (y : List Bool × Nat) (tl : List (List Bool × Nat)) :
    (((dualMass (y :: tl) : Nat) : ℚ)) = (y.2 : ℚ) + ((dualMass tl : Nat) : ℚ) := by
  have h : dualMass (y :: tl) = y.2 + dualMass tl := by
    unfold dualMass
    rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + y.2)]
    simp
  rw [h]
  push_cast
  linarith

/-! ### the ℚ-list basics -/

theorem loadQ_cons (t : List Lit) (e : List Bool × ℚ) (tl : List (List Bool × ℚ)) :
    loadQ t (e :: tl) = (if termSat t e.1 then e.2 else 0) + loadQ t tl := by
  unfold loadQ
  rw [List.foldl_cons, qfoldl_start (fun e => (if termSat t e.1 then e.2 else 0)) tl
      (0 + (if termSat t e.1 then e.2 else 0))]
  simp

theorem dualMassQ_cons (e : List Bool × ℚ) (tl : List (List Bool × ℚ)) :
    dualMassQ (e :: tl) = e.2 + dualMassQ tl := by
  unfold dualMassQ
  rw [List.foldl_cons, qfoldl_start (fun e => e.2) tl (0 + e.2)]
  simp

theorem loadQ_single (t : List Lit) (e : List Bool × ℚ) :
    loadQ t [e] = (if termSat t e.1 then e.2 else 0) := by
  simp [loadQ]

theorem loadQ_single_true (t : List Lit) (e : List Bool × ℚ)
    (h : termSat t e.1 = true) : loadQ t [e] = e.2 := by
  rw [loadQ_single, h]
  first | rfl | simp

theorem loadQ_single_false (t : List Lit) (e : List Bool × ℚ)
    (h : termSat t e.1 = false) : loadQ t [e] = 0 := by
  rw [loadQ_single, h]
  first | rfl | simp

theorem loadQ_single_zero (t : List Lit) (e : List Bool × ℚ) (h : e.2 = 0) :
    loadQ t [e] = 0 := by
  rw [loadQ_single, h]
  split <;> rfl

theorem dualMassQ_single (e : List Bool × ℚ) : dualMassQ [e] = e.2 := by
  simp [dualMassQ]

theorem loadQ_append (t : List Lit) (l1 l2 : List (List Bool × ℚ)) :
    loadQ t (l1 ++ l2) = loadQ t l1 + loadQ t l2 := by
  induction l1 with
  | nil => simp [loadQ]
  | cons y tl ih =>
    rw [List.cons_append, loadQ_cons, loadQ_cons, ih]
    ring

theorem dualMassQ_append (l1 l2 : List (List Bool × ℚ)) :
    dualMassQ (l1 ++ l2) = dualMassQ l1 + dualMassQ l2 := by
  induction l1 with
  | nil => simp [dualMassQ]
  | cons y tl ih =>
    rw [List.cons_append, dualMassQ_cons, dualMassQ_cons, ih]
    ring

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

theorem dualMassQ_map_cast (l : List (List Bool × Nat)) :
    dualMassQ (l.map (fun e => (e.1, (e.2 : ℚ)))) = (((dualMass l : Nat) : ℚ)) := by
  induction l with
  | nil => simp [dualMassQ, dualMass]
  | cons y tl ih =>
    have h1 : dualMassQ ((y.1, (y.2 : ℚ)) :: tl.map (fun e => (e.1, (e.2 : ℚ))))
        = (y.2 : ℚ) + dualMassQ (tl.map (fun e => (e.1, (e.2 : ℚ)))) := by
      rw [dualMassQ_cons]
    rw [List.map_cons, h1, ih, dualMass_cons_cast y tl]

/-! ### the ℚ-cube-family integrals and THE INTERCHANGE -/

/-- The ℚ-Λ-function: the total family weight landing on the point `v`. -/
def wLambdaQ (lamQ : List (List Lit × ℚ)) (v : List Bool) : ℚ :=
  lamQ.foldl (fun acc pr =>
    acc + pr.2 * (if termSat pr.1 v then (1 : ℚ) else 0)) 0

/-- The ℚ-family's total weight. -/
def wTotalQ (lamQ : List (List Lit × ℚ)) : ℚ :=
  lamQ.foldl (fun acc pr => acc + pr.2) 0

/-- The ℚ-family-integrated load over an ℕ-assignment list. -/
def wsumLoadQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) : ℚ :=
  lamQ.foldl (fun acc pr => acc + pr.2 * (loadW pr.1 l : ℚ)) 0

/-- The ℚ-entry-fold with the Λ-coefficients. -/
def entryLamQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) : ℚ :=
  l.foldl (fun acc e => acc + (e.2 : ℚ) * wLambdaQ lamQ e.1) 0

/-- **THE ℚ-INTERCHANGE** (the two folds commute; the ℚ-cousin of
`wsum_loadW`). -/
theorem interchangeQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) :
    wsumLoadQ lamQ l = entryLamQ lamQ l := by
  induction l with
  | nil =>
    unfold wsumLoadQ entryLamQ
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (loadW pr.1 [] : ℚ))
        (fun _ => (0 : ℚ)) 0 (fun pr _ => by simp [loadW])]
    simp
  | cons x tl ih =>
    have hload : ∀ t : List Lit, (loadW t (x :: tl) : ℚ)
        = (x.2 : ℚ) * (if termSat t x.1 then (1 : ℚ) else 0)
          + (loadW t tl : ℚ) := by
      intro t
      rw [loadW_cons t x tl]
      simp
    unfold wsumLoadQ entryLamQ at *
    rw [qfoldl_congr lamQ
        (fun pr => pr.2 * (loadW pr.1 (x :: tl) : ℚ))
        (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0))
          + pr.2 * (loadW pr.1 tl : ℚ)) 0
        (fun pr _ => by rw [hload pr.1]; ring)]
    rw [qfoldl_add
        (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0)))
        (fun pr => pr.2 * (loadW pr.1 tl : ℚ)) lamQ]
    have hscale : List.foldl
        (fun acc pr => acc + pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0))) 0 lamQ
        = (x.2 : ℚ) * wLambdaQ lamQ x.1 := by
      rw [qfoldl_congr lamQ
          (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0)))
          (fun pr => (x.2 : ℚ) * (pr.2 * (if termSat pr.1 x.1 then (1 : ℚ) else 0))) 0
          (fun pr _ => mul_left_comm _ _ _),
        qfoldl_scale (x.2 : ℚ)
          (fun pr => pr.2 * (if termSat pr.1 x.1 then (1 : ℚ) else 0)) lamQ]
      rfl
    rw [hscale, ih]
    rw [List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) tl
        (0 + (x.2 : ℚ) * wLambdaQ lamQ x.1)]
    ring

/-- The map-fold rearrangement (the ℚ-cousin of `fold_loadW_map`). -/
theorem entryLamQ_map (lamQ : List (List Lit × ℚ))
    (f : List Bool × Nat → List Bool × Nat) (l : List (List Bool × Nat)) :
    entryLamQ lamQ (l.map f)
      = l.foldl (fun acc x => acc + ((f x).2 : ℚ) * wLambdaQ lamQ (f x).1) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    unfold entryLamQ at *
    rw [List.map_cons, List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) (tl.map f)
        (0 + ((f y).2 : ℚ) * wLambdaQ lamQ (f y).1),
      qfoldl_start (fun x => ((f x).2 : ℚ) * wLambdaQ lamQ (f x).1) tl
        (0 + ((f y).2 : ℚ) * wLambdaQ lamQ (f y).1), ih]

/-- **THE LIFTED PER-CUBE LOAD-CHANGE IDENTITY, ℚ-form** (the ℚ-cousin of
`wsum_adjust_parts`). -/
theorem wsumQ_adjust_parts (lamQ : List (List Lit × ℚ))
    (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧
      ∃ dp, promote.lookup x.1 = some dp)) :
    wsumLoadQ lamQ (adjust wps [] demote promote)
      + wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
      = wsumLoadQ lamQ wps
        + wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
  have hmap : adjust wps [] demote promote
      = wps.map (adjustOne demote promote) ++ [] := rfl
  have h1 : wsumLoadQ lamQ (adjust wps [] demote promote)
      = wps.foldl (fun acc x =>
          acc + ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [hmap, List.append_nil, interchangeQ, entryLamQ_map lamQ (adjustOne demote promote) wps]
    refine qfoldl_congr wps _ _ 0 ?_
    intro x _
    rw [adjustOne_point demote promote x]
  have h2 : wsumLoadQ lamQ wps
      = wps.foldl (fun acc x => acc + (x.2 : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [interchangeQ]
    rfl
  rw [h1, h2]
  have hpt : ∀ x ∈ wps,
      ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1
        + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1
      = (x.2 : ℚ) * wLambdaQ lamQ x.1
        + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1 := by
    intro x hx
    have hid : (adjustOneNat demote promote x).2 + demotedPartAt demote x
        = x.2 + promotedPartAt promote x :=
      adjustOneNat_id demote promote x (hdisj x hx)
    rw [← adjustOne_eq_adjustOneNat] at hid
    have hc : ((adjustOne demote promote x).2 : ℚ) + (demotedPartAt demote x : ℚ)
        = (x.2 : ℚ) + (promotedPartAt promote x : ℚ) := by exact_mod_cast hid
    calc ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1
          + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1
        = (((adjustOne demote promote x).2 : ℚ)
            + (demotedPartAt demote x : ℚ)) * wLambdaQ lamQ x.1 := (add_mul _ _ _).symm
      _ = ((x.2 : ℚ) + (promotedPartAt promote x : ℚ)) * wLambdaQ lamQ x.1 := by rw [hc]
      _ = (x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1 := add_mul _ _ _
  have eL : List.foldl (fun acc x => acc + (((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1 + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + ((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1) 0 wps
        + List.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0 wps :=
    qfoldl_add (fun x => ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) wps
  have eR : List.foldl (fun acc x => acc + ((x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + (x.2 : ℚ) * wLambdaQ lamQ x.1) 0 wps
        + List.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 wps :=
    qfoldl_add (fun x => (x.2 : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) wps
  have eC : List.foldl (fun acc x => acc + (((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1 + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + ((x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps :=
    qfoldl_congr wps _ _ 0 hpt
  rw [← eL, eC, ← eR]

/-! ### the ℚ-mass-net (certificate_mass_net's ℚ-cousin) -/

/-- **THE ℚ-MASS-NET** (`certificate_mass_net`'s ℚ-cousin, for the
ℚ-normalized certificate): the charge certificate's ℚ form (Λ ≡ 1 on the
support, every member tight where positive, the p-unit ≥ 1) plus the
witness's headroom/slack clauses force the strict mass-net failure
`promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps`. -/
theorem certificate_mass_netQ (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (lamQ : List (List Lit × ℚ))
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧
      ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (hsup : ∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true ∧
      (0 < pr.2 → loadW pr.1 wps = cap))
    (hlam : ∀ x ∈ wps, wLambdaQ lamQ x.1 = 1)
    (hpunit : 1 ≤ wLambdaQ lamQ p) :
    promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps := by
  -- the per-cube budget (ℚ)
  have hpc : ∀ pr ∈ lamQ,
      pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
        + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) ≤ pr.2 * (cap : ℚ) := by
    intro pr hmem
    obtain ⟨hge, hadm, ht⟩ := hsup pr hmem
    by_cases hp : termSat pr.1 p = true
    · have hcl := hcov pr.1 hadm hp
      have h1 : (loadW pr.1 (adjust wps [] demote promote) : ℚ) + 1 ≤ (cap : ℚ) := by
        have h2' : loadW pr.1 (adjust wps [] demote promote) + 1 ≤ cap := by omega
        exact_mod_cast h2'
      have h2 : ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ) = 1 := by rw [hp]; simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hge
    · have hpf : termSat pr.1 p = false := by
        cases hb : termSat pr.1 p with
        | false => rfl
        | true => exact absurd hb hp
      have hsl := hslack pr.1 hadm hpf
      have h1 : (loadW pr.1 (adjust wps [] demote promote) : ℚ) ≤ (cap : ℚ) := by
        exact_mod_cast hsl
      have h2 : ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ) = 0 := by rw [hpf]; simp
      rw [h2, add_zero]
      exact mul_le_mul_of_nonneg_left h1 hge
  -- the folded budget: wsumLoadQ(adjust) + wLambdaQ(p) ≤ cap·wTotalQ
  have hA1 : List.foldl (fun acc pr =>
        acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
      = wsumLoadQ lamQ (adjust wps [] demote promote) + wLambdaQ lamQ p := by
    have e0 : List.foldl (fun acc pr =>
          acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
            + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
        = List.foldl (fun acc pr =>
            acc + (pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)
              + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ :=
      qfoldl_congr lamQ
        (fun pr => pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)))
        (fun pr => pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) 0
        (fun pr _ => mul_add _ _ _)
    have e1 : List.foldl (fun acc pr =>
        acc + pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)) 0 lamQ
        = wsumLoadQ lamQ (adjust wps [] demote promote) := rfl
    have e2 : List.foldl (fun acc pr =>
        acc + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) 0 lamQ
        = wLambdaQ lamQ p := by
      refine qfoldl_congr lamQ
        (fun pr => pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))
        (fun pr => pr.2 * (if termSat pr.1 p then (1 : ℚ) else 0)) 0 ?_
      intro pr _
      cases hb : termSat pr.1 p <;> simp [hb]
    rw [e0, qfoldl_add (fun pr => pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ))
        (fun pr => pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) lamQ, e1, e2]
  have hA2 : List.foldl (fun acc pr =>
        acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
      ≤ cap * wTotalQ lamQ := by
    refine le_trans (qfoldl_mono lamQ
        (fun pr => pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)))
        (fun pr => pr.2 * (cap : ℚ)) hpc) ?_
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ)) (fun pr => (cap : ℚ) * pr.2) 0
        (fun pr _ => mul_comm _ _),
      qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
    rfl
  have hA : wsumLoadQ lamQ (adjust wps [] demote promote) + wLambdaQ lamQ p
      ≤ cap * wTotalQ lamQ := by
    rw [← hA1]
    exact hA2
  -- the tight side: wsumLoadQ lamQ wps = cap * wTotalQ lamQ
  have hT : wsumLoadQ lamQ wps = cap * wTotalQ lamQ := by
    have hc1 : ∀ pr ∈ lamQ, pr.2 * (loadW pr.1 wps : ℚ) = pr.2 * (cap : ℚ) := by
      intro pr hmem
      obtain ⟨hge, hadm, ht⟩ := hsup pr hmem
      by_cases hz : pr.2 = 0
      · simp [hz]
      · have hpos : 0 < pr.2 := lt_of_le_of_ne hge (Ne.symm hz)
        rw [(ht hpos)]
    unfold wsumLoadQ
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (loadW pr.1 wps : ℚ))
        (fun pr => pr.2 * (cap : ℚ)) 0 hc1,
      qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ)) (fun pr => (cap : ℚ) * pr.2) 0
        (fun pr _ => mul_comm _ _),
      qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
    rfl
  -- the adjusted interchange
  have hI := wsumQ_adjust_parts lamQ wps demote promote hdisj
  -- the Λ ≡ 1 collapses of the π/δ folds
  have hπ : wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0
      = (((promotedPartNat promote wps : Nat) : ℚ)) := by
    rw [show promotedPartNat promote wps
          = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 from rfl,
      foldlNat_castQ (promotedPartAt promote) wps]
    refine qfoldl_congr wps
        (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)
        (fun x => (promotedPartAt promote x : ℚ)) 0 ?_
    intro x hx
    rw [hlam x hx]
    simp
  have hδ : wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    rw [show demotedPartNat demote wps
          = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 from rfl,
      foldlNat_castQ (demotedPartAt demote) wps]
    exact qfoldl_mono wps
      (fun x => (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (demotedPartAt demote x : ℚ))
      (fun x hx => by rw [hlam x hx]; simp)
  have hπle : (((promotedPartNat promote wps : Nat) : ℚ))
      ≤ wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [show promotedPartNat promote wps
          = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 from rfl,
      foldlNat_castQ (promotedPartAt promote) wps]
    refine le_trans (qfoldl_mono wps (fun x => (promotedPartAt promote x : ℚ))
      (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) ?_) (le_refl _)
    intro x hx
    rw [hlam x hx]
    simp
  -- combine
  have hcomb : (((promotedPartNat promote wps : Nat) : ℚ)) + wLambdaQ lamQ p
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    have h1 : wsumLoadQ lamQ (adjust wps [] demote promote)
        + wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
        = cap * wTotalQ lamQ
          + wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
      rw [hI, hT]
    linarith
  have hQ : (((promotedPartNat promote wps + 1 : Nat) : ℚ))
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    have h2 := hcomb
    have h3 := hpunit
    push_cast at h2 h3 ⊢
    linarith
  exact Nat.cast_le.mp hQ

/-! ## §10.2 — the Farkas lemma (the named remainder) and the CS extraction -/

/-- **THE FINITE FARKAS LEMMA — THE NAMED REMAINDER (this session's one
named hole; everything else in §10 is proven).** The strong-duality
certificate half for the support∪{p}-closed packing LP: if no SIGNED
ℚ-assignment supported on the support ∪ {p} stays feasible and beats the
mass, then a nonneg ℚ-cube family exists whose Λ-function is identically
1 on the support ∪ {p} (the exact-covering structure, p INCLUDED — the
p-unit's LP source) and whose cap-scaled total weight does not exceed
the mass.

The route (for the next session): Mathlib v4.36.0's LP machinery grep —
`Farkas` appears ONLY in the infinite-dimensional cone form
(`Mathlib.Analysis.Convex.Cone.Dual`: `ProperCone.hyperplane_separation`,
the geometric Farkas; `Mathlib.Analysis.Convex.Cone.InnerDual`: the
cone double-duality); there is NO finite-dimensional matrix/simplex
Farkas and no weak/strong LP-duality pair for finite programs. Two
honest routes: (a) instantiate the cone separation over ℝ^n
(`EuclideanSpace ℝ (Fin n)`) on the cube-incidence cone and bridge
ℝ→ℚ; or (b) prove the ℚ-simplex/Farkas alternative directly (Gordan's
alternative by induction, or the Fourier–Motzkin route). The statement
here is the exact-covering form (A^Tλ = 1), whose μ-degeneracy is
vacated by strong duality with the primal point x = wps feasible at
value M (hfeas) and bounded above by hno. This lemma is a legitimate
Lean deliverable in its own right; every downstream §10 result consumes
it only here. **No P vs NP claim.** -/
theorem farkas_exact_cover (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ),
      (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true) ∧
      (∀ v : List Bool, v = p ∨ v ∈ wps.map Prod.fst → wLambdaQ lamQ v = 1) ∧
      (cap * wTotalQ lamQ ≤ (((dualMass wps : Nat) : ℚ))) := by
  -- THE NAMED REMAINDER: the finite Farkas/strong-duality step (the
  -- ℚ-simplex alternative or the cone-separation instantiation; see the
  -- docstring for the precise route). Everything downstream is proven.
  sorry

/-- **THE CS EXTRACTION** (proven, consuming the Farkas remainder): the
signed ℚ-optimality at a feasible wps forces the dual certificate — the
Λ ≡ 1 exact-covering family on the support ∪ {p}, positive members
TIGHT (complementary slackness, derived here from the mass arithmetic +
the interchange, NOT assumed), with the equal objective cap·Σλ = M. -/
theorem lpOpt_extract_chargeCertQ (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ),
      (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true ∧
        (0 < pr.2 → loadW pr.1 wps = cap)) ∧
      (∀ v : List Bool, v = p ∨ v ∈ wps.map Prod.fst → wLambdaQ lamQ v = 1) ∧
      (cap * wTotalQ lamQ = (((dualMass wps : Nat) : ℚ))) := by
  obtain ⟨lamQ, hsup, hlam, hle⟩ := farkas_exact_cover off wps cap p hfeas hno
  have hE : entryLamQ lamQ wps = (((dualMass wps : Nat) : ℚ)) := by
    have hc : ∀ e ∈ wps, (e.2 : ℚ) * wLambdaQ lamQ e.1 = (e.2 : ℚ) := by
      intro e he
      rw [hlam e.1 (Or.inr (List.mem_map_of_mem (f := Prod.fst) he))]
      simp
    rw [entryLamQ, qfoldl_congr wps
        (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) (fun e => (e.2 : ℚ)) 0 hc,
      ← dualMass_cast wps]
  have hW : wsumLoadQ lamQ wps ≤ cap * wTotalQ lamQ := by
    unfold wsumLoadQ
    refine le_trans (qfoldl_mono lamQ
        (fun pr => pr.2 * (loadW pr.1 wps : ℚ)) (fun pr => pr.2 * (cap : ℚ)) ?_) ?_
    · intro pr hmem
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast hfeas pr.1 (hsup pr hmem).2) (hsup pr hmem).1
    · rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ))
          (fun pr => (cap : ℚ) * pr.2) 0 (fun pr _ => mul_comm _ _),
        qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
      rfl
  have hI : wsumLoadQ lamQ wps = entryLamQ lamQ wps := interchangeQ lamQ wps
  have hchain : cap * wTotalQ lamQ = (((dualMass wps : Nat) : ℚ)) := by
    have h1 : (((dualMass wps : Nat) : ℚ)) ≤ cap * wTotalQ lamQ := by
      rw [← hE, ← hI]
      exact hW
    have h2 := hle
    linarith
  -- complementary slackness: positive members are TIGHT
  have hsplit : List.foldl
      (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ
      + wsumLoadQ lamQ wps = cap * wTotalQ lamQ := by
    have hpc : ∀ pr ∈ lamQ,
        pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) + pr.2 * (loadW pr.1 wps : ℚ)
          = pr.2 * (cap : ℚ) := by
      intro pr _; ring
    calc List.foldl
          (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ
        + wsumLoadQ lamQ wps
        = List.foldl (fun acc pr =>
            acc + (pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))
              + pr.2 * (loadW pr.1 wps : ℚ))) 0 lamQ := by
          rw [qfoldl_add (fun pr => pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)))
              (fun pr => pr.2 * (loadW pr.1 wps : ℚ)) lamQ]
          rfl
      _ = List.foldl (fun acc pr => acc + pr.2 * (cap : ℚ)) 0 lamQ :=
          qfoldl_congr lamQ _ _ 0 hpc
      _ = cap * wTotalQ lamQ := by
          rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ))
              (fun pr => (cap : ℚ) * pr.2) 0 (fun pr _ => mul_comm _ _),
            qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
          rfl
  have hzero : List.foldl
      (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ = 0 := by
    have h1 := hsplit
    rw [hchain] at h1
    rw [hI, hE] at h1
    linarith
  have hnonneg : ∀ pr ∈ lamQ, 0 ≤ pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) := by
    intro pr hmem
    obtain ⟨hge, hadm⟩ := hsup pr hmem
    have h2 : (0 : ℚ) ≤ (cap : ℚ) - (loadW pr.1 wps : ℚ) := by
      have h3 := hfeas pr.1 hadm
      have h4 : (loadW pr.1 wps : ℚ) ≤ (cap : ℚ) := by exact_mod_cast h3
      linarith
    exact mul_nonneg hge h2
  have hpt0 := qfoldl_eq_zero_of_nonneg
    (fun pr => pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) lamQ hnonneg hzero
  have htight : ∀ pr ∈ lamQ, 0 < pr.2 → loadW pr.1 wps = cap := by
    intro pr hmem hpos
    have hk := hpt0 pr hmem
    have hprod : pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) = 0 := hk
    rcases mul_eq_zero.mp hprod with h0 | hx0
    · linarith
    · have hq : (loadW pr.1 wps : ℚ) = (cap : ℚ) := by linarith
      exact_mod_cast hq
  refine ⟨lamQ, ?_, hlam, hchain⟩
  intro pr hmem
  obtain ⟨hge, hadm⟩ := hsup pr hmem
  exact ⟨hge, hadm, htight pr hmem⟩

/-- **THE STALL-SIDE THEOREM, LP-DUALITY FORM**
`stall_failure_explained_lp_Q` (proven modulo the Farkas remainder):
under the SIGNED ℚ-optimality (the LP's honest quantifier premise), the
CS extraction delivers the charge certificate, and the ℚ-mass-net
(`certificate_mass_netQ` — the §6 consumption's legally-fed form)
closes the stall-condition against any witness. THE CLOSURE'S SHAPE:
for every witness, the certificate's Λ ≡ 1 makes BOTH pointwise bounds
exact (the demote-side charge bound Λ ≤ 1 is the certificate content —
the star-regime bind §9 named, here delivered by the certificate's
normalization), and the p-unit's +1 on the p-covering tight cubes kills
the mass-net. Consumed: hcap, hfeas, hno. Carried: the rest of the §8
list (the falsifier anatomy, §10.3, confirms no falsifier instance
satisfies `hno`). **No P vs NP claim.** -/
theorem stall_failure_explained_lp_Q (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    stallCond off wps cap p := by
  obtain ⟨lamQ, hsup, hlam, heq⟩ :=
    lpOpt_extract_chargeCertQ off wps cap p hcap hfeas hno
  unfold stallCond
  rintro ⟨demote, promote, hdisj, hnet, hcov, hslack⟩
  have hlam2 : ∀ x ∈ wps, wLambdaQ lamQ x.1 = 1 := fun x hx =>
    hlam x.1 (Or.inr (List.mem_map_of_mem (f := Prod.fst) hx))
  have hpunit : 1 ≤ wLambdaQ lamQ p := by rw [hlam p (Or.inl rfl)]
  have hmass := certificate_mass_netQ off wps cap p demote promote lamQ hcap
    hdisj hcov hslack hsup hlam2 hpunit
  omega

/-! ## §10.3 — THE FALSIFIER ANATOMY (the three instances vs the new premises)

The honesty rule: if ANY falsifier instance satisfied a new optimality
premise while `stallCond` failed, the premise would be WRONG. All three
instances fail BOTH premises (kernel-checked below, by direct beating
assignments — the §5/§7 checks reuse the banked witness-adjustment
clauses; the §6½ check needs the beating list `fdBeat`), and all three
fail the charge certificate (`ceNoChargeCert`/`fdNoChargeCert`/
`gwNoChargeCert` — §5's instance has NO tight cube over its escape
points at all (`ceZ1_no_tight`); §6½'s and §7's fail on the demotee
0111's tight-cube multiplicity, the same arithmetic as `fdNoCert`). The
verdict: the LP-optimality premises and the charge certificate are all
STRICTLY stronger than the §5–§7 hypothesis sets, and no falsifier
threatens them. The ℚ-certificate's non-vacuity at the real rungs
remains the data question (at the banked (12,10)-shaped pairing
triangle, the ℚ-normalized certificate is infeasible too: a = b = 1
with a + b = 1 on the triangle — the §9 flatness/parity wall in ℚ
dress). **No P vs NP claim.** -/

/-- The adjusted-support points stay in the support (the anatomy's
support-closure check). -/
theorem adjust_pts (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) :
    ∀ e ∈ adjust wps [] demote promote, e.1 ∈ wps.map Prod.fst := by
  intro e he
  have hmap : adjust wps [] demote promote
      = wps.map (adjustOne demote promote) ++ [] := rfl
  rw [hmap, List.mem_append] at he
  rcases he with he1 | he0
  · obtain ⟨y, hy, hxeq⟩ := List.mem_map.mp he1
    have hpt : (adjustOne demote promote y).1 = y.1 :=
      adjustOne_point demote promote y
    rw [← hxeq, hpt]
    exact List.mem_map_of_mem (f := Prod.fst) hy
  · exact absurd he0 (by simp)

/-! #### the §5 instance: the witness-adjustment beats the mass -/

/-- The §5 witness's headroom clause, standalone (extracted from
`ceStallNeg`'s third bullet). -/
theorem ceAdjCov : ∀ t : List Lit, admissible t ceOff = true →
    covers t ceP = true →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 - 1 := by
  intro t ht hcov
  simp only [covers] at hcov
  have hmem := termSat_off_false t ht
  rw [loadW_ceAdj t, ifZero t]
  have r1 : termSat t ceZ1 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hc hcov hmem
  have r2 : termSat t ceZ2 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hc hcov hmem
  have r3 : termSat t ceZ3 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hc hcov hmem
  simp [r1, r2, r3]

/-- The §5 witness's slack clause, standalone (from `ceStallNeg`'s
fourth bullet). -/
theorem ceAdjSlack : ∀ t : List Lit, admissible t ceOff = true →
    covers t ceP = false →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 := by
  intro t ht _hnc
  have hmem := termSat_off_false t ht
  rw [loadW_ceAdj t, ifZero t]
  by_cases h1 : termSat t ceZ1 = true
  · have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 h1 hc hmem
    simp [h1, r2, r3]
  · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
    by_cases h2 : termSat t ceZ2 = true
    · have r3 : termSat t ceZ3 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 h2 hc hmem
      simp [r1, h2, r3]
    · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
      by_cases h3 : termSat t ceZ3 = true
      · simp [r1, r2, h3]
      · have r3 : termSat t ceZ3 = false := false_of_ne_true h3
        simp [r1, r2, r3]

theorem ceAdjMass : dualMass (adjust ceWps [] ceDemote cePromote) = 6 := by
  have h : adjust ceWps [] ceDemote cePromote
      = [(ceE, 0), (ceZ1, 2), (ceZ2, 2), (ceZ3, 2)] := by
    unfold adjust
    rw [map_ceAdj]
    simp
  rw [h]
  decide

theorem ceAdjFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 := by
  intro t ht
  cases hcovp : covers t ceP with
  | true =>
    have h1 := ceAdjCov t ht hcovp
    omega
  | false =>
    exact ceAdjSlack t ht hcovp

/-- **THE §5 ANATOMY (ℕ premise)**: the §5 falsifier instance is NOT at
the packing LP's optimum — the witness's adjustment itself is a feasible
assignment of mass 6 > 5. -/
theorem ceNoLpOpt : ¬ lpPackingOptimal ceOff ceWps 2 := by
  intro h
  have hbeat := h (adjust ceWps [] ceDemote cePromote) ceAdjFeasible
  rw [ceAdjMass] at hbeat
  have hM : dualMass ceWps = 5 := by decide
  omega

/-- **THE §5 ANATOMY (ℚ premise)**: the extended adjusted assignment
(the witness's demote/promote plus the entering unit) is a feasible
SIGNED ℚ-point supported on the support ∪ {p} of mass 7 > 5. -/
theorem ceNoQOpt : ¬ lpQOptimal ceOff ceWps 2 ceP := by
  intro h
  have hsup : ∀ e ∈ ((adjust ceWps [] ceDemote cePromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]),
      e.1 = ceP ∨ e.1 ∈ ceWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      exact adjust_pts ceWps ceDemote cePromote x hx
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t ((adjust ceWps [] ceDemote cePromote).map
          (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]) ≤ 2 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast]
    cases hcovp : termSat t ceP with
    | true =>
      rw [loadQ_single_true t (ceP, 1) hcovp]
      show (loadW t (adjust ceWps [] ceDemote cePromote) : ℚ) + (1 : ℚ) ≤ 2
      have h3 : (loadW t (adjust ceWps [] ceDemote cePromote) : ℚ) ≤ (1 : ℚ) := by
        have h2 : loadW t (adjust ceWps [] ceDemote cePromote) ≤ 1 := by
          have h4 := ceAdjCov t ht (show covers t ceP = true from hcovp)
          omega
        exact Nat.cast_le.mpr h2
      linarith
    | false =>
      rw [loadQ_single_false t (ceP, 1) hcovp, add_zero]
      exact Nat.cast_le.mpr
        (ceAdjSlack t ht (show covers t ceP = false from hcovp))
  have h7 : dualMassQ ((adjust ceWps [] ceDemote cePromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]) = 7 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single, ceAdjMass]
    simp
    norm_num
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass ceWps : Nat) : ℚ)) = 5 := by
    have : dualMass ceWps = 5 := by decide
    exact_mod_cast this
  rw [h7] at hbeat
  linarith

/-! #### the §6½ instance: the beating list `fdBeat` -/

/-- The §6½ beating list: 1000 stays at cap, the two escapes rise to 2,
the demotee 0111 drops to 0 — feasible (every admissible cube carries at
most one of {1000, 0011, 0101}; 0111's weight is 0) with mass 6 > 5. -/
def fdBeat : List (List Bool × Nat) := [(ceE, 2), (ceZ1, 2), (ceZ2, 2), (fdZ3, 0)]

theorem loadW_fdBeat (t : List Lit) :
    loadW t fdBeat = (if termSat t ceE then 2 else 0)
      + (if termSat t ceZ1 then 2 else 0)
      + (if termSat t ceZ2 then 2 else 0)
      + (if termSat t fdZ3 then 0 else 0) := by
  unfold loadW fdBeat
  simp [List.foldl_cons, List.foldl_nil]

theorem fdBeatFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t fdBeat ≤ 2 := by
  intro t ht
  have hmem := termSat_off_false t ht
  rw [loadW_fdBeat t, fdZero3 t]
  by_cases hE : termSat t ceE = true
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hE hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hE hc hmem
    rw [ite_true' hE, ite_false' r1, ite_false' r2]
  · have rE : termSat t ceE = false := false_of_ne_true hE
    by_cases h1 : termSat t ceZ1 = true
    · have r2 : termSat t ceZ2 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
      rw [ite_false' rE, ite_true' h1, ite_false' r2]
    · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
      by_cases h2 : termSat t ceZ2 = true
      · rw [ite_false' rE, ite_false' r1, ite_true' h2]
      · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
        rw [ite_false' rE, ite_false' r1, ite_false' r2]
        omega

theorem fdNoLpOpt : ¬ lpPackingOptimal ceOff fdWps 2 := by
  intro h
  have hbeat := h fdBeat fdBeatFeasible
  have hmass : dualMass fdBeat = 6 := by decide
  have hM : dualMass fdWps = 5 := by decide
  omega

theorem fdNoQOpt : ¬ lpQOptimal ceOff fdWps 2 ceP := by
  intro h
  have hsup : ∀ e ∈ (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]),
      e.1 = ceP ∨ e.1 ∈ fdWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      have hxsup : x.1 ∈ fdWps.map Prod.fst := by
        simp [fdBeat] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [fdWps]
      exact hxsup
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) ≤ 2 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast, loadQ_single_zero t (ceP, 0) rfl, add_zero]
    exact Nat.cast_le.mpr (fdBeatFeasible t ht)
  have h6 : dualMassQ (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) = 6 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single]
    have hmass : dualMass fdBeat = 6 := by decide
    simp [hmass]
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass fdWps : Nat) : ℚ)) = 5 := by
    have : dualMass fdWps = 5 := by decide
    exact_mod_cast this
  rw [h6] at hbeat
  linarith

/-! #### the §7 instance: the witness-adjustment beats the mass -/

theorem gwAdjMass : dualMass (adjust gwWps [] gwDemote gwPromote) = 12 := by
  have h : adjust gwWps [] gwDemote gwPromote
      = [(ceE, 0), (ceZ1, 4), (ceZ2, 4), (ceZ3, 4), (fdZ3, 0)] := by
    unfold adjust
    rw [map_gwAdj]
    simp
  rw [h]
  decide

theorem gwAdjFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t (adjust gwWps [] gwDemote gwPromote) ≤ 4 := by
  intro t ht
  cases hcovp : covers t ceP with
  | true =>
    have h1 := gwCov t ht hcovp
    omega
  | false =>
    exact gwSlack t ht hcovp

theorem gwNoLpOpt : ¬ lpPackingOptimal ceOff gwWps 4 := by
  intro h
  have hbeat := h (adjust gwWps [] gwDemote gwPromote) gwAdjFeasible
  rw [gwAdjMass] at hbeat
  have hM : dualMass gwWps = 10 := gwM
  omega

theorem gwNoQOpt : ¬ lpQOptimal ceOff gwWps 4 ceP := by
  intro h
  have hsup : ∀ e ∈ ((adjust gwWps [] gwDemote gwPromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]),
      e.1 = ceP ∨ e.1 ∈ gwWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      exact adjust_pts gwWps gwDemote gwPromote x hx
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t ((adjust gwWps [] gwDemote gwPromote).map
          (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) ≤ 4 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast, loadQ_single_zero t (ceP, 0) rfl, add_zero]
    exact Nat.cast_le.mpr (gwAdjFeasible t ht)
  have h12 : dualMassQ ((adjust gwWps [] gwDemote gwPromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) = 12 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single, gwAdjMass]
    simp
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass gwWps : Nat) : ℚ)) = 10 := by
    have : dualMass gwWps = 10 := gwM
    exact_mod_cast this
  rw [h12] at hbeat
  linarith

/-! #### the charge certificate's anatomy -/

/-- NO tight admissible cube covers §5's escape point Z1 = 0011 (the
`ceNoFullCS` argument, standalone): every admissible cube covering 0011
fixes b3 = b4 = 1 and b2 = 0, and its load is Z1's unit 1 ≠ cap = 2. -/
theorem ceZ1_no_tight : ¬ ∃ t : List Lit, admissible t ceOff = true ∧
    termSat t ceZ1 = true ∧ loadW t ceWps = 2 := by
  rintro ⟨t, hadm, hcov, hload⟩
  have hnoO := termSat_off_false t hadm
  cases t with
  | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
      simp only [List.length_nil, ceZ1, List.length_cons] at hh ⊢
      omega))
  | cons l1 t1 =>
    cases t1 with
    | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
        simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
        omega))
    | cons l2 t2 =>
      cases t2 with
      | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
          simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
          omega))
      | cons l3 t3 =>
        cases t3 with
        | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
            simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
            omega))
        | cons l4 t4 =>
          cases t4 with
          | nil =>
            have hcov' : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, true] = true := hcov
            have hO1 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, false, true] = false :=
              false_of_ne_true (hnoO ceO1 ceO1_mem)
            have hO2 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, false] = false :=
              false_of_ne_true (hnoO ceO2 ceO2_mem)
            simp only [termSat, Bool.and_true, Bool.and_eq_true] at hcov'
            obtain ⟨hf1, hf2, hf3, hf4⟩ := hcov'
            simp only [termSat] at hO1 hO2
            cases l3 with
            | zero => simp [litSat] at hf3
            | any =>
              rw [hf1, hf2, hf4] at hO1
              simp [litSat] at hO1
            | one =>
              cases l4 with
              | zero => simp [litSat] at hf4
              | any =>
                rw [hf1, hf2, hf3] at hO2
                simp [litSat] at hO2
              | one =>
                have hE : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceE = false := by
                  simp only [termSat, ceE]; simp [litSat]
                have hZ2 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ2 = false := by
                  simp only [termSat, ceZ2]; simp [litSat]
                have hZ3 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ3 = false := by
                  simp only [termSat, ceZ3]; simp [litSat]
                have hz1 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ1 = true := hcov
                rw [loadW_ce (l1 :: l2 :: Lit.one :: Lit.one :: []), hE, hZ2, hZ3] at hload
                simp [hz1] at hload
          | cons _ _ =>
            exact absurd hcov (fun hh => termSat_len_absurd hh (by
              have hlen := termSat_len_eq _ _ hh
              simp only [ceZ1, List.length_cons, List.length_nil] at hlen
              omega))

/-- **THE §5 ANATOMY (charge certificate)**: the §5 instance admits NO
charge certificate — Λ(0011) = 1 would need a tight member covering
0011, and none exists (`ceZ1_no_tight`). -/
theorem ceNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff ceWps 2 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [ceWps])
  obtain ⟨pr, hmem, hsat, hw⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨hadm, hload⟩ := hsup pr hmem
  exact ceZ1_no_tight ⟨pr.1, hadm, hsat, hload⟩

/-- **THE §6½ ANATOMY (charge certificate)**: the §6½ instance admits NO
charge certificate — Λ(0011) = Λ(0101) = Λ(0111) = 1 is infeasible
(every tight cube over 0011 or 0101 covers the demotee 0111, and the two
covering members are distinct, so Λ(0111) ≥ 2). -/
theorem fdNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff fdWps 2 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ1 : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [fdWps])
  have hΛ2 : wLambda lam ceZ2 = 1 := hlam ceZ2 (by simp [fdWps])
  have hΛ3 : wLambda lam fdZ3 = 1 := hlam fdZ3 (by simp [fdWps])
  obtain ⟨pr1, hm1, hsat1, hw1⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨pr2, hm2, hsat2, hw2⟩ := wLambda_pos_member lam ceZ2 (by omega)
  obtain ⟨hadm1, hL1⟩ := hsup pr1 hm1
  obtain ⟨hadm2, hL2⟩ := hsup pr2 hm2
  obtain ⟨_, _, hfd3_1⟩ := fd_cube_Z1 pr1.1 hadm1 hL1 hsat1
  obtain ⟨_, _, hfd3_2⟩ := fd_cube_Z2 pr2.1 hadm2 hL2 hsat2
  have hne : pr1 ≠ pr2 := by
    intro h12
    rw [h12] at hsat1
    exact offHit_false pr2.1 ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat1 hsat2
      (termSat_off_false pr2.1 hadm2)
  have hbound := wLambda_two_members lam fdZ3 pr1 pr2 hm1 hm2 hne hfd3_1 hfd3_2
  omega

/-- **THE §7 ANATOMY (charge certificate)**: the §7 instance admits NO
charge certificate — the same multiplicity obstruction (every tight cube
over 0011 or 0101 covers the demotee 0111 at weight 3, and the two
covering members are distinct, so Λ(0111) ≥ 2 > 1). -/
theorem gwNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff gwWps 4 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ1 : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [gwWps])
  have hΛ2 : wLambda lam ceZ2 = 1 := hlam ceZ2 (by simp [gwWps])
  have hΛ3 : wLambda lam fdZ3 = 1 := hlam fdZ3 (by simp [gwWps])
  obtain ⟨pr1, hm1, hsat1, hw1⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨pr2, hm2, hsat2, hw2⟩ := wLambda_pos_member lam ceZ2 (by omega)
  obtain ⟨hadm1, hL1⟩ := hsup pr1 hm1
  obtain ⟨hadm2, hL2⟩ := hsup pr2 hm2
  obtain ⟨_, _, _, hfd3_1⟩ := gw_cube_Z1 pr1.1 hadm1 hL1 hsat1
  obtain ⟨_, _, _, hfd3_2⟩ := gw_cube_Z2 pr2.1 hadm2 hL2 hsat2
  have hne : pr1 ≠ pr2 := by
    intro h12
    rw [h12] at hsat1
    exact offHit_false pr2.1 ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat1 hsat2
      (termSat_off_false pr2.1 hadm2)
  have hbound := wLambda_two_members lam fdZ3 pr1 pr2 hm1 hm2 hne hfd3_1 hfd3_2
  omega

end Dual
