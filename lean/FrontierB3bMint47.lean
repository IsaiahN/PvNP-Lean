/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_47
  (`AW15_InterpEngine` formalization — AW15 Lemma 3.1 window interpolation,
  the first named sub-field of the AW15 Thm 1.1 construction):

  WHAT THIS FILE DOES / DOES NOT DO.
  Mint46 isolated AW15 Lemma 3.1 as the named field `AW15_InterpEngine`:
  for every window `[k, k+r)` and prescribed values `c : Fin r → F₂`, a
  gate of monomial degree `< r` equals `c (w−k)` on every input of weight
  `w ∈ [k, k+r)`.  This file reduces that field, with every reduction
  discharged, to the single arithmetic core of AW15 Lemma 3.2 — the
  `det = 1` unimodularity of the binomial matrix `C(k+i, t)` — carried
  here as the named field `AW15_BinomDetOne` (an explicit two-sided
  inverse over `ZMod 2`; over `F₂` invertibility is `det = 1`, since
  `F₂ˣ = {1}`).  The reduction is the AW15 one, made explicit:

  * elementary symmetric gates `e_t` (the `F₂` polynomial
    `∑_{|s|=t} ∏_{i∈s} y_i` over the one-hot variables `y_i = x_i`),
    of exact degree `t`, with the evaluation identity
    `e_t(x) = C(weightOn L x, t)` in `ZMod 2` (`eval_elemSymmGate`);
  * the window gate `E_a = ∑_t a_t · e_t` for a coefficient vector
    `a : Fin r → ZMod 2`: exact degree accounting (`DegreeBound (r−1)`,
    i.e. every monomial has card `< r`), and the evaluation identity
    `E_a(x) = ∑_t a_t · C(weightOn L x, t)` (`eval_windowGate`);
  * finite matrix algebra over `ZMod 2`: a right inverse of the binomial
    matrix yields, for every `c`, coefficients `a` with
    `∑_t C(k+i, t) · a_t = c i` for all `i` (`exists_interpCoeffs`) —
    this is the discharged use of det-1 unimodularity, no determinant
    machinery re-derived;
  * hence `AW15_BinomDetOne ⇒ Mint46.AW15_InterpEngine`
    (`mint46_interpEngine_of_detOne`), and the window-indicator form
    `E_{L,c,s}`: for a window `[c0−w, c0+w]` (radius `w`) and target
    `s` in the window, a gate of degree `≤ 2w` computing the indicator
    of `weightOn L x = s` on the window (`exists_window_poly`).

  What is NOT discharged: `AW15_BinomDetOne` itself — the AW15 Lemma 3.2
  Vandermonde/binomial unimodularity (integer-valued binomial matrix of
  det `±1`, reduced mod 2).  That is the named sub-field of this mint,
  uninhabited, no instance claimed.  The degree bound `≤ 2w` is not
  refuted; it is proved conditionally on the named field above.

  Verdict: PARTIAL with named sub-field `AW15_BinomDetOne` (Lemma 3.2
  det-1 unimodularity).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint46

namespace FrontierB3bMint

namespace Mint47

/-! ## Weight on a subcube and elementary symmetric gates -/

/-- Weight of `x` restricted to `L`: number of ones among positions in `L`. -/
def weightOn {n : Nat} (L : Finset (Fin n)) (x : Fin n → Bool) : Nat :=
  ∑ i ∈ L, (if x i then 1 else 0)

/-- On `L = univ`, `weightOn` is Mint43's Hamming weight. -/
theorem weightOn_univ {n : Nat} (x : Fin n → Bool) :
    weightOn (Finset.univ : Finset (Fin n)) x = Mint43.weight x := by
  simp [weightOn, Mint43.weight]

/-- The support of `x` inside `L`. -/
def support {n : Nat} (L : Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n) :=
  L.filter (fun i => x i = true)

/-- The support has card `weightOn L x`. -/
theorem support_card {n : Nat} (L : Finset (Fin n)) (x : Fin n → Bool) :
    (support L x).card = weightOn L x := by
  unfold support weightOn
  rw [Finset.card_filter]

/-- The `t`-th elementary symmetric polynomial in the one-hot variables
`(i, 1)`, `i ∈ L`, as a monomial-list gate: one monomial per `t`-subset
of `L`. -/
def elemSymmGate {n : Nat} (L : Finset (Fin n)) (t : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  ⟨(Finset.powersetCard t L).image
    (fun s => s.image (fun i => (i, (1 : Fin 2))))⟩

/-- Exact degree of `e_t`: every monomial has card `t`. -/
theorem degreeBound_elemSymmGate {n : Nat} (L : Finset (Fin n)) (t : Nat) :
    (elemSymmGate L t).DegreeBound t := by
  intro s hs
  simp only [elemSymmGate, Finset.mem_image, Finset.mem_powersetCard] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  have hinj : Function.Injective (fun i : Fin n => (i, (1 : Fin 2))) := by
    intro a b hab
    exact congrArg Prod.fst hab
  rw [Finset.card_image_of_injective _ hinj]
  exact hu.2.le

/-- Evaluation identity for `e_t` on the window variables:
`e_t(x) = C(weightOn L x, t)` in `ZMod 2` (the number of `t`-subsets of
the support, reduced mod 2). -/
theorem eval_elemSymmGate {n : Nat} (L : Finset (Fin n)) (t : Nat)
    (x : Fin n → Bool) :
    (elemSymmGate L t).eval (oneHotVec x) =
      (Nat.choose (weightOn L x) t : ZMod 2) := by
  classical
  have hinj : Function.Injective (fun i : Fin n => (i, (1 : Fin 2))) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hprod : ∀ s : Finset (Fin n), s ⊆ L →
      (∏ a ∈ s.image (fun i => (i, (1 : Fin 2))), oneHotVec x a) =
        (if s ⊆ support L x then (1 : ZMod 2) else 0) := by
    intro s hsL
    rw [Finset.prod_image (fun a _ b _ hab => hinj hab)]
    by_cases hsub : s ⊆ support L x
    · rw [if_pos hsub]
      apply Finset.prod_eq_one
      intro i hi
      have hxi : x i = true := by
        have := hsub hi
        simp [support] at this
        exact this.2
      simp [oneHotVec, hxi]
    · rw [if_neg hsub]
      obtain ⟨i, hi, hi2⟩ : ∃ i ∈ s, i ∉ support L x := by
        by_contra hcon
        apply hsub
        intro i hi
        by_contra hni
        exact hcon ⟨i, hi, hni⟩
      have hxi : x i = false := by
        by_contra hne
        apply hi2
        have htrue : x i = true := by cases h : x i <;> simp_all
        exact Finset.mem_filter.mpr ⟨hsL hi, htrue⟩
      apply Finset.prod_eq_zero hi
      simp [oneHotVec, hxi]
  calc (elemSymmGate L t).eval (oneHotVec x)
      = ∑ s ∈ Finset.powersetCard t L,
          (if s ⊆ support L x then (1 : ZMod 2) else 0) := by
        unfold elemSymmGate PolyF2Gate.eval
        rw [Finset.sum_image (fun a _ b _ hab => by
          apply Finset.Subset.antisymm
          · intro i hi
            have hmem : (i, (1 : Fin 2)) ∈
                b.image (fun i => (i, (1 : Fin 2))) := by
              rw [← hab]
              exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
            have hij : j = i := by simpa using congrArg Prod.fst hji
            rwa [hij] at hj
          · intro i hi
            have hmem : (i, (1 : Fin 2)) ∈
                a.image (fun i => (i, (1 : Fin 2))) := by
              rw [hab]
              exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
            have hij : j = i := by simpa using congrArg Prod.fst hji
            rwa [hij] at hj)]
        apply Finset.sum_congr rfl
        intro s hs
        exact hprod s (Finset.mem_powersetCard.mp hs).1
    _ = (((Finset.powersetCard t L).filter (· ⊆ support L x)).card : ZMod 2) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose (weightOn L x) t : ZMod 2) := by
        have hfilter : (Finset.powersetCard t L).filter (· ⊆ support L x) =
            Finset.powersetCard t (support L x) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hsubL, hcard⟩, hsubS⟩
            exact ⟨hsubS, hcard⟩
          · rintro ⟨hsubS, hcard⟩
            refine ⟨⟨hsubS.trans (Finset.filter_subset _ _), hcard⟩, hsubS⟩
        rw [hfilter, Finset.card_powersetCard, support_card L x]

/-! ## The window gate `E_a` and its degree accounting -/

/-- The window gate with coefficients `a`: `∑_t a_t · e_t` (terms with
`a_t = 0` contribute the zero gate). -/
def windowGate {n r : Nat} (L : Finset (Fin n)) (a : Fin r → ZMod 2) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint27.gateFinSum
    (fun t : Fin r => if a t = 0 then Mint27.gateZero else elemSymmGate L t.val)

/-- Degree accounting: the window gate has `DegreeBound (r−1)` — every
monomial has card `≤ r−1`, i.e. `< r` for `r > 0`.  Each term has degree
`t.val ≤ r−1` (`t : Fin r`). -/
theorem degreeBound_windowGate {n r : Nat} (hr : 0 < r)
    (L : Finset (Fin n)) (a : Fin r → ZMod 2) :
    (windowGate L a).DegreeBound (r - 1) := by
  unfold windowGate
  apply Mint27.deg_gateFinSum
  intro t
  split_ifs with h
  · exact Mint27.deg_gateZero _
  · intro s hs
    have h1 := degreeBound_elemSymmGate L t.val s hs
    have h2 : t.val ≤ r - 1 := by have := t.isLt; omega
    exact h1.trans h2

/-- Evaluation identity for the window gate:
`E_a(x) = ∑_t a_t · C(weightOn L x, t)` in `ZMod 2`. -/
theorem eval_windowGate {n r : Nat} (L : Finset (Fin n)) (a : Fin r → ZMod 2)
    (x : Fin n → Bool) :
    (windowGate L a).eval (oneHotVec x) =
      ∑ t : Fin r, a t * (Nat.choose (weightOn L x) t.val : ZMod 2) := by
  have hz : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  unfold windowGate
  rw [Mint27.eval_gateFinSum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with h
  · simp [h, Mint27.eval_gateZero]
  · rw [eval_elemSymmGate]
    rcases hz (a t) with h0 | h1
    · exact absurd h0 h
    · rw [h1]; simp

/-! ## The binomial matrix and its det-1 unimodularity (named field) -/

/-- The `r × r` binomial matrix `C(k+i, t)` over `ZMod 2` (AW15 Lemma 3.2
matrix), rows indexed by window weights `k+i`, columns by degree `t`. -/
def binomMat (r k : Nat) : Fin r → Fin r → ZMod 2 :=
  fun i t => (Nat.choose (k + i.val) t.val : ZMod 2)

/-- NAMED (AW15 Lemma 3.2, NOT discharged): det-1 unimodularity of the
binomial matrix — for every window it has an explicit inverse over
`ZMod 2` (over `F₂`, invertible ⟺ `det = 1`).  AW15 proves this with
integer coefficients (`det = ±1` over `ℤ`); the integer Vandermonde
argument exceeds this loop's budget, so it is carried as the single
named sub-field of this mint.  Uninhabited; no instance claimed. -/
def AW15_BinomDetOne : Prop :=
  ∀ (r k : Nat), ∃ inv : Fin r → Fin r → ZMod 2,
    ∀ i j, ∑ t : Fin r, binomMat r k i t * inv t j =
      (if i = j then (1 : ZMod 2) else 0)

/-- DISCHARGED (use of det-1): an inverse of the binomial matrix yields,
for every prescribed window values `c`, coefficients `a` with
`∑_t C(k+i, t) · a_t = c i` for all `i` — the linear-algebra step of
AW15 Lemma 3.1. -/
theorem exists_interpCoeffs (hdet : AW15_BinomDetOne) (r k : Nat)
    (c : Fin r → ZMod 2) :
    ∃ a : Fin r → ZMod 2, ∀ i : Fin r,
      ∑ t : Fin r, binomMat r k i t * a t = c i := by
  obtain ⟨inv, hinv⟩ := hdet r k
  refine ⟨fun t => ∑ j : Fin r, inv t j * c j, fun i => ?_⟩
  calc ∑ t : Fin r, binomMat r k i t * (∑ j : Fin r, inv t j * c j)
      = ∑ t : Fin r, ∑ j : Fin r, binomMat r k i t * (inv t j * c j) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
    _ = ∑ j : Fin r, ∑ t : Fin r, binomMat r k i t * (inv t j * c j) :=
        Finset.sum_comm
    _ = ∑ j : Fin r, (∑ t : Fin r, binomMat r k i t * inv t j) * c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = ∑ j : Fin r, (if i = j then (1 : ZMod 2) else 0) * c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hinv i j]
    _ = c i := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp

/-! ## Evaluation identity on the window and Mint46's engine -/

/-- DISCHARGED (window evaluation identity): if `a` solves the binomial
system for `c`, the window gate `E_a` equals `c i` on every input whose
`L`-weight is `k + i`. -/
theorem windowGate_interp {n r : Nat} (L : Finset (Fin n)) (k : Nat)
    (a : Fin r → ZMod 2) (c : Fin r → ZMod 2)
    (ha : ∀ i : Fin r, ∑ t : Fin r, binomMat r k i t * a t = c i)
    (x : Fin n → Bool) (i : Fin r) (hw : weightOn L x = k + i.val) :
    (windowGate L a).eval (oneHotVec x) = c i := by
  rw [eval_windowGate, ← ha i]
  apply Finset.sum_congr rfl
  intro t _
  rw [hw]
  exact mul_comm _ _

/-- DISCHARGED (reduction): det-1 unimodularity yields Mint46's named
field `AW15_InterpEngine` — exact interpolation of prescribed values on
any weight window `[k, k+r)` by a gate of monomial degree `< r`. -/
theorem mint46_interpEngine_of_detOne (hdet : AW15_BinomDetOne) :
    Mint46.AW15_InterpEngine := by
  intro n r k hr _hk c
  obtain ⟨a, ha⟩ := exists_interpCoeffs hdet r k c
  refine ⟨windowGate (Finset.univ : Finset (Fin n)) a, ?_, ?_⟩
  · intro s hs
    have h := degreeBound_windowGate hr (Finset.univ : Finset (Fin n)) a s hs
    omega
  · intro x i hw
    apply windowGate_interp (Finset.univ : Finset (Fin n)) k a c ha x i
    rw [weightOn_univ]
    exact hw

/-! ## The window indicator polynomial `E_{L,c,s}` (degree `≤ 2w`) -/

/-- The window form of the engine: a gate of degree `≤ 2w` computing the
indicator of `weightOn L x = s` on the window `c0−w ≤ weightOn L x ≤ c0+w`
(`E_{L,c,s}` in the task statement, with centre `c0` and radius `w`). -/
def WindowPoly {n : Nat} (L : Finset (Fin n)) (c0 w s : Nat) : Prop :=
  ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (2 * w) ∧
    ∀ (x : Fin n → Bool), c0 - w ≤ weightOn L x → weightOn L x ≤ c0 + w →
      G.eval (oneHotVec x) =
        (if weightOn L x = s then (1 : ZMod 2) else 0)

/-- DISCHARGED (`exists_window_poly`, conditional on det-1): the indicator
of `weightOn L x = s` on the window of radius `w` around `c0` (with
`w ≤ c0`, `s` in the window) is computed by a gate of degree `≤ 2w` —
the `r = 2w+1`, `k = c0−w` instance of the interpolation above, so the
degree accounting is `DegreeBound (r−1) = 2w`. -/
theorem exists_window_poly (hdet : AW15_BinomDetOne) {n : Nat}
    (L : Finset (Fin n)) {c0 w s : Nat} (hw : w ≤ c0)
    (_hs1 : c0 - w ≤ s) (_hs2 : s ≤ c0 + w) :
    WindowPoly L c0 w s := by
  set r := 2 * w + 1 with hr_def
  set k := c0 - w with hk_def
  set c : Fin r → ZMod 2 := fun i => if k + i.val = s then 1 else 0 with hc_def
  obtain ⟨a, ha⟩ := exists_interpCoeffs hdet r k c
  have hr : 0 < r := by omega
  refine ⟨windowGate L a, ?_, ?_⟩
  · have hdeg := degreeBound_windowGate hr L a
    have : r - 1 = 2 * w := by omega
    rwa [this] at hdeg
  · intro x hx1 hx2
    have hwt : k ≤ weightOn L x := by omega
    have hwt2 : weightOn L x ≤ k + (r - 1) := by omega
    have hidx : weightOn L x - k < r := by omega
    set i : Fin r := ⟨weightOn L x - k, hidx⟩ with hi_def
    have hi_val : i.val = weightOn L x - k := rfl
    have hwi : weightOn L x = k + i.val := by omega
    have hev := windowGate_interp L k a c ha x i hwi
    rw [hev]
    have hval : k + i.val = weightOn L x := by omega
    show c i = (if weightOn L x = s then (1 : ZMod 2) else 0)
    rw [hc_def]
    simp only []
    by_cases hseq : weightOn L x = s <;> simp [hseq, hval]

/-- Verdict record for Mint47. -/
theorem mint47_verdict : True := by trivial

#print axioms mint46_interpEngine_of_detOne
#print axioms exists_window_poly
#print axioms eval_elemSymmGate
#print axioms eval_windowGate
#print axioms degreeBound_windowGate
#print axioms exists_interpCoeffs
#print axioms mint47_verdict

end Mint47

end FrontierB3bMint
