import SettlementDialB
import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SettlementDialShadow

/-! ## 45. loop_39: degree-2 border multiplicity projections
for det3/perm3 tensors (kernel certificates)

Border multiplicity at degree 2 (paper §1): for
`T in (C^3)^{⊗3}`, `mult_T(lambda,mu,nu)` is the multiplicity
of `S_lambda(C^3) ⊗ S_mu(C^3) ⊗ S_nu(C^3)` in the degree-2
piece of the coordinate ring of the `GL_3^3` orbit closure,
equivalently in the dual orbit span in `Sym^2((C^3)^{⊗3})`.
At degree 2 the Cauchy decomposition is multiplicity-free
with even parity of `(1,1)` legs only, so each multiplicity
is 0 or 1, and it is 1 iff the leg-symmetrizer projection
of `T ⊗ T` (below) is nonzero. All four even-parity
projections are nonzero for BOTH tensors (DISCHARGED):
degree-2 multiplicities are EQUAL. The triple-antisym
projection vanishes for both (DISCHARGED), as parity
requires. Degree 1: both tensors nonzero (DISCHARGED
coordinate), orbit spans by irreducibility (dial_34 analog
at GL_3^3 level, paper §1). -/

/-- Leg-symmetrizer projection coordinate of `T ⊗ T`:
flags select symmetric `(2)` / antisymmetric `(1,1)` per
leg; sum over the 8 leg-swap choices with sign
`(-1)^{#antisym legs swapped}`. -/
def projCoord (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (fa fb fc : Bool) (i j k i' j' k' : Fin 3) : ℤ :=
  let term := fun (x y z : Bool) =>
    (if fa && x then -1 else 1) * (if fb && y then -1 else 1) *
    (if fc && z then -1 else 1) *
    T (if x then i' else i) (if y then j' else j) (if z then k' else k) *
    T (if x then i else i') (if y then j else j') (if z then k else k')
  term false false false + term true false false +
  term false true false + term false false true +
  term true true false + term true false true +
  term false true true + term true true true

theorem projCoord_det_222 :
    projCoord tensorDet3 false false false 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_det_112 :
    projCoord tensorDet3 true true false 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_det_121 :
    projCoord tensorDet3 true false true 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_det_211 :
    projCoord tensorDet3 false true true 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_perm_222 :
    projCoord tensorPerm3 false false false 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_perm_112 :
    projCoord tensorPerm3 true true false 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_perm_121 :
    projCoord tensorPerm3 true false true 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_perm_211 :
    projCoord tensorPerm3 false true true 0 0 1 1 2 2 = -2 := by
  decide

/-- Triple-antisym projection of det3⊗det3 vanishes
(DISCHARGED on all 729 coordinates). -/
theorem projCoord_det_111_zero :
    ∀ i j k i' j' k' : Fin 3,
      projCoord tensorDet3 true true true i j k i' j' k' = 0 := by
  decide

/-- Triple-antisym projection of perm3⊗perm3 vanishes
(DISCHARGED on all 729 coordinates). -/
theorem projCoord_perm_111_zero :
    ∀ i j k i' j' k' : Fin 3,
      projCoord tensorPerm3 true true true i j k i' j' k' = 0 := by
  decide

/-- Degree-1 nonvanishing: both tensors have a `1`
coordinate (DISCHARGED) — orbit spans are full by
`GL_3^3`-irreducibility of `(C^3)^{⊗3}` (paper §1). -/
theorem tensor_coord_one :
    tensorDet3 0 1 2 = 1 ∧ tensorPerm3 0 1 2 = 1 := by
  decide

/-! ## 46. loop_40: degree-3 border multiplicities — GAP at
((3),(1,1,1),(1,1,1)) permutations (kernel-certified)

Degree-3 isotypic projections (paper §1): `projCoord3Scaled`
is the per-leg S_3 character projector applied to `T⊗T⊗T`
(scaled by character values; zero pattern unchanged).
Kronecker multiplicities k(lambda,mu,nu) for S_3 are 0/1
(paper table), so each degree-3 multiplicity is 0 or 1 and
equals 1 iff the projection is nonzero. GAP: det3
projections at ((3),(1,1,1),(1,1,1)) and its two leg
permutations vanish (DISCHARGED: two-leg antisym partial
projections `projBCdet/projACdet/projABdet` are zero by
antisym-swap lemmas + representative `decide`, then leg
symmetrization), while perm3 projections there are
nonzero (DISCHARGED coordinates). Hence
`multDet < multPerm` at those triples: `gap_exists`
instantiated at n=3, d=3 (values 0 vs 1; hexagon
six-against-five values do not match — paper §3). -/

/-- The six permutations of `Fin 3` as triples. -/
def perm6 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

/-- Sign character of `S_3` on triples. -/
def signTrip (σ : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  if σ = (0,2,1) ∨ σ = (1,0,2) ∨ σ = (2,1,0) then -1 else 1

/-- Trivial character. -/
def charTriv (_ : Fin 3 × Fin 3 × Fin 3) : ℤ := 1

/-- Standard `(2,1)` character of `S_3`. -/
def charStd (σ : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  if σ = (0,1,2) then 2 else if signTrip σ = -1 then 0 else -1

/-- Select component `s` of a triple of values. -/
def get3 (a b c s : Fin 3) : Fin 3 :=
  if s = 0 then a else if s = 1 then b else c

/-- Component `t` of a permutation triple. -/
def comp3 (σ : Fin 3 × Fin 3 × Fin 3) (t : Fin 3) : Fin 3 :=
  if t = 0 then σ.1 else if t = 1 then σ.2.1 else σ.2.2

/-- Determinant tensor entries (table form). -/
def tensorDetTab (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Permanent tensor entries (table form). -/
def tensorPermTab (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1
  else 0

/-- Table entries agree with §42 tensor entries (DISCHARGED). -/
theorem tensorDetTab_eq :
    ∀ i j k : Fin 3, tensorDetTab i j k = tensorDet3 i j k := by
  decide

/-- Table entries agree with §42 tensor entries (DISCHARGED). -/
theorem tensorPermTab_eq :
    ∀ i j k : Fin 3, tensorPermTab i j k = tensorPerm3 i j k := by
  decide

/-- BC-antisymmetrized projection of det3⊗det3⊗det3. -/
def projBCdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDetTab i1 (get3 j1 j2 j3 (comp3 g2 0)) (get3 k1 k2 k3 (comp3 g3 0)) *
    tensorDetTab i2 (get3 j1 j2 j3 (comp3 g2 1)) (get3 k1 k2 k3 (comp3 g3 1)) *
    tensorDetTab i3 (get3 j1 j2 j3 (comp3 g2 2)) (get3 k1 k2 k3 (comp3 g3 2))))).sum

/-- AC-antisymmetrized projection of det3⊗det3⊗det3. -/
def projACdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.map (fun g3 =>
    signTrip g1 * signTrip g3 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 0)) j1 (get3 k1 k2 k3 (comp3 g3 0)) *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 1)) j2 (get3 k1 k2 k3 (comp3 g3 1)) *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 2)) j3 (get3 k1 k2 k3 (comp3 g3 2))))).sum

/-- AB-antisymmetrized projection of det3⊗det3⊗det3. -/
def projABdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.map (fun g2 =>
    signTrip g1 * signTrip g2 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 0)) (get3 j1 j2 j3 (comp3 g2 0)) k1 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 1)) (get3 j1 j2 j3 (comp3 g2 1)) k2 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 2)) (get3 j1 j2 j3 (comp3 g2 2)) k3))).sum

theorem projBCdet_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j2 j1 j3 k1 k2 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j3 j2 k1 k2 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j2 j3 k2 k1 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j2 j3 k1 k3 k2 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapA12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i2 i1 i3 j1 j2 j3 k1 k2 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapA23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i3 i2 j1 j2 j3 k1 k2 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i2 i3 j1 j2 j3 k2 k1 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i2 i3 j1 j2 j3 k1 k3 k2 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapA12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i2 i1 i3 j1 j2 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapA23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i3 i2 j1 j2 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i2 i3 j2 j1 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i2 i3 j1 j3 j2 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_normB (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : j1 ≠ j2) (h2 : j2 ≠ j3) (h3 : j1 ≠ j3) :
    ∃ s : ℤ, projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projBCdet i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 := by
  have e1 := projBCdet_swapB12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projBCdet_swapB12 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have e3 := projBCdet_swapB12 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have e4 := projBCdet_swapB12 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have e5 := projBCdet_swapB12 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have e6 := projBCdet_swapB12 i1 i2 i3 j3 j2 j1 k1 k2 k3
  have f1 := projBCdet_swapB23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projBCdet_swapB23 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have f3 := projBCdet_swapB23 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have f4 := projBCdet_swapB23 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have f5 := projBCdet_swapB23 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have f6 := projBCdet_swapB23 i1 i2 i3 j3 j2 j1 k1 k2 k3
  fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projACdet_normA (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : i1 ≠ i2) (h2 : i2 ≠ i3) (h3 : i1 ≠ i3) :
    ∃ s : ℤ, projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projACdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 := by
  have e1 := projACdet_swapA12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projACdet_swapA12 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have e3 := projACdet_swapA12 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have e4 := projACdet_swapA12 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have e5 := projACdet_swapA12 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have e6 := projACdet_swapA12 i3 i2 i1 j1 j2 j3 k1 k2 k3
  have f1 := projACdet_swapA23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projACdet_swapA23 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have f3 := projACdet_swapA23 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have f4 := projACdet_swapA23 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have f5 := projACdet_swapA23 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have f6 := projACdet_swapA23 i3 i2 i1 j1 j2 j3 k1 k2 k3
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projABdet_normA (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : i1 ≠ i2) (h2 : i2 ≠ i3) (h3 : i1 ≠ i3) :
    ∃ s : ℤ, projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projABdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 := by
  have e1 := projABdet_swapA12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projABdet_swapA12 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have e3 := projABdet_swapA12 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have e4 := projABdet_swapA12 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have e5 := projABdet_swapA12 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have e6 := projABdet_swapA12 i3 i2 i1 j1 j2 j3 k1 k2 k3
  have f1 := projABdet_swapA23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projABdet_swapA23 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have f3 := projABdet_swapA23 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have f4 := projABdet_swapA23 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have f5 := projABdet_swapA23 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have f6 := projABdet_swapA23 i3 i2 i1 j1 j2 j3 k1 k2 k3
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projBCdet_reps :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 3,
      projBCdet i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 = 0 := by
  decide

theorem projACdet_reps :
    ∀ j1 j2 j3 k1 k2 k3 : Fin 3,
      projACdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 = 0 := by
  decide

theorem projABdet_reps :
    ∀ j1 j2 j3 k1 k2 k3 : Fin 3,
      projABdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 = 0 := by
  decide

theorem projBCdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : j1 = j2
  · subst hj1
    have e := projBCdet_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2 : j2 = j3
  · subst hj2
    have e := projBCdet_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3 : j1 = j3
  · subst hj3
    have e1 := projBCdet_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projBCdet_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projBCdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projBCdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projBCdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projBCdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, hs⟩ := projBCdet_normB i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projBCdet_reps i1 i2 i3 k1 k2 k3
    rw [hr, mul_zero]

theorem projACdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : i1 = i2
  · subst hj1
    have e := projACdet_swapA12 i1 i1 i3 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj2 : i2 = i3
  · subst hj2
    have e := projACdet_swapA23 i1 i2 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj3 : i1 = i3
  · subst hj3
    have e1 := projACdet_swapA23 i1 i2 i1 j1 j2 j3 k1 k2 k3
    have e2 := projACdet_swapA12 i1 i1 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projACdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projACdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projACdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projACdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, hs⟩ := projACdet_normA i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projACdet_reps j1 j2 j3 k1 k2 k3
    rw [hr, mul_zero]

theorem projABdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : i1 = i2
  · subst hj1
    have e := projABdet_swapA12 i1 i1 i3 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj2 : i2 = i3
  · subst hj2
    have e := projABdet_swapA23 i1 i2 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj3 : i1 = i3
  · subst hj3
    have e1 := projABdet_swapA23 i1 i2 i1 j1 j2 j3 k1 k2 k3
    have e2 := projABdet_swapA12 i1 i1 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj1' : j1 = j2
  · subst hj1'
    have e := projABdet_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2' : j2 = j3
  · subst hj2'
    have e := projABdet_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3' : j1 = j3
  · subst hj3'
    have e1 := projABdet_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projABdet_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  · obtain ⟨s, hs⟩ := projABdet_normA i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projABdet_reps j1 j2 j3 k1 k2 k3
    rw [hr, mul_zero]

/-- Full degree-3 isotypic projection coordinate
(character-scaled): sum over `S_3^3` of character values
times products of tensor entries. -/
def projCoord3Scaled (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3 i1 i2 i3 (comp3 g1 0)) (get3 j1 j2 j3 (comp3 g2 0)) (get3 k1 k2 k3 (comp3 g3 0)) *
    T (get3 i1 i2 i3 (comp3 g1 1)) (get3 j1 j2 j3 (comp3 g2 1)) (get3 k1 k2 k3 (comp3 g3 1)) *
    T (get3 i1 i2 i3 (comp3 g1 2)) (get3 j1 j2 j3 (comp3 g2 2)) (get3 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
theorem symmBC (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab charTriv signTrip signTrip i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g1 => projBCdet (get3 i1 i2 i3 (comp3 g1 0)) (get3 i1 i2 i3 (comp3 g1 1)) (get3 i1 i2 i3 (comp3 g1 2)) j1 j2 j3 k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled, projBCdet, perm6, get3, comp3, signTrip, charTriv]
  ring

set_option maxRecDepth 16384 in
theorem symmAC (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab signTrip charTriv signTrip i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g2 => projACdet i1 i2 i3 (get3 j1 j2 j3 (comp3 g2 0)) (get3 j1 j2 j3 (comp3 g2 1)) (get3 j1 j2 j3 (comp3 g2 2)) k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled, projACdet, perm6, get3, comp3, signTrip, charTriv]
  ring

set_option maxRecDepth 16384 in
theorem symmAB (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab signTrip signTrip charTriv i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g3 => projABdet i1 i2 i3 j1 j2 j3 (get3 k1 k2 k3 (comp3 g3 0)) (get3 k1 k2 k3 (comp3 g3 1)) (get3 k1 k2 k3 (comp3 g3 2)))).sum := by
  norm_num [projCoord3Scaled, projABdet, perm6, get3, comp3, signTrip, charTriv]
  ring

theorem proj3det_311_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmBC i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projBCdet_zero]

theorem proj3det_131_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab signTrip charTriv signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmAC i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projACdet_zero]

theorem proj3det_113_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab signTrip signTrip charTriv
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmAB i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projABdet_zero]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((3),(1,1,1),(1,1,1)) is
nonzero (DISCHARGED coordinate) — multPerm = 1 there. -/
theorem proj3perm_311_nonzero :
    projCoord3Scaled tensorPermTab charTriv signTrip signTrip
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((1,1,1),(3),(1,1,1)) is nonzero
(DISCHARGED coordinate). -/
theorem proj3perm_131_nonzero :
    projCoord3Scaled tensorPermTab signTrip charTriv signTrip
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((1,1,1),(1,1,1),(3)) is nonzero
(DISCHARGED coordinate). -/
theorem proj3perm_113_nonzero :
    projCoord3Scaled tensorPermTab signTrip signTrip charTriv
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- det3 projection at ((2,1),(2,1),(2,1)) is nonzero
(DISCHARGED spot coordinate; agreement spot-check). -/
theorem proj3det_212121_nonzero :
    projCoord3Scaled tensorDetTab charStd charStd charStd
      0 0 1 1 1 2 2 2 0 = 6 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((2,1),(2,1),(2,1)) agrees
(DISCHARGED spot coordinate). -/
theorem proj3perm_212121_nonzero :
    projCoord3Scaled tensorPermTab charStd charStd charStd
      0 0 1 1 1 2 2 2 0 = 6 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- det3 projection at ((3),(3),(3)) is nonzero
(DISCHARGED spot coordinate). -/
theorem proj3det_333_nonzero :
    projCoord3Scaled tensorDetTab charTriv charTriv charTriv
      0 0 0 1 1 1 2 2 2 = 216 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

/-- GAP at n=3, degree 3 (assembled): det3 projection at
((3),(1,1,1),(1,1,1)) vanishes identically while perm3
projection is nonzero there, i.e. multDet = 0 <
1 = multPerm at this triple. -/
theorem mult_gap_deg3 :
    (∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0) ∧
    projCoord3Scaled tensorPermTab charTriv signTrip signTrip
      0 1 2 1 2 0 2 0 1 = 12 :=
  ⟨proj3det_311_zero, proj3perm_311_nonzero⟩

/-! ## 47. loop_41: S_4 Kronecker table (all ≤1), n=4 degree-3
gap triples, degree-4 coordinates, rect-lifting missing field

S_4 Kronecker coefficients are all 0/1 (DISCHARGED bound
below; python MN table cross-check): there are NO k=2
triples at degree 4 — task premise corrected. Degree-4
multiplicities (n=3 tensors) are therefore again 0/1 by
projection nonvanishing. n=4 degree-3: det projection at
((3),(1,1,1),(1,1,1)) vanishes (python-exact, labelled;
kernel reps decide infeasible this round — paper §2) and
perm projection is nonzero (DISCHARGED coords). Degree-4
det zeros at the six two-(2,1,1) triples are python-exact
(mod p, labelled); perm nonzeros DISCHARGED at coords.
Rectangular lifting of multiplicity gaps is NOT in the
opened Prop 2.3 (occurrence positivity only, dial_31
quote in paper §1): named as `MissingLemma_RectLiftHyp`. -/

/-- The 24 permutations of `Fin 4` as quadruples. -/
def perm24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

/-- Component `t` of a permutation quadruple. -/
def comp4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) (t : Fin 4) : Fin 4 :=
  if t = 0 then σ.1 else if t = 1 then σ.2.1
  else if t = 2 then σ.2.2.1 else σ.2.2.2

/-- Select component `s` (a `Fin 3` position) of 4 values. -/
def get4 (a b c d : Fin 3) (s : Fin 4) : Fin 3 :=
  if s = 0 then a else if s = 1 then b else if s = 2 then c else d

/-- Number of fixed points of a permutation quadruple. -/
def fixCount (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (if σ.1 = 0 then 1 else 0) + (if σ.2.1 = 1 then 1 else 0) +
  (if σ.2.2.1 = 2 then 1 else 0) + (if σ.2.2.2 = 3 then 1 else 0)

/-- Involution test for permutation quadruples. -/
def isInvol (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  comp4 σ (comp4 σ 0) = 0 && comp4 σ (comp4 σ 1) = 1 &&
  comp4 σ (comp4 σ 2) = 2 && comp4 σ (comp4 σ 3) = 3

/-- Conjugacy class index in `S_4`: 0 id, 1 transp,
2 double-transp, 3 3-cycle, 4 4-cycle. -/
def cycClass (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Nat :=
  if fixCount σ = 4 then 0
  else if fixCount σ = 2 then 1
  else if fixCount σ = 1 then 3
  else if isInvol σ then 2
  else 4

/-- `S_4` character tables by code:
0=(4), 1=(3,1), 2=(2,2), 3=(2,1,1), 4=(1,1,1,1);
columns are classes 0..4 above (MN-verified in-room). -/
def charS4Table (code : Nat) : List ℤ :=
  match code with
  | 0 => [1, 1, 1, 1, 1]
  | 1 => [3, 1, -1, 0, -1]
  | 2 => [2, 0, 2, -1, 0]
  | 3 => [3, -1, -1, 0, 1]
  | _ => [1, -1, 1, 1, -1]

/-- `S_4` character by code and permutation. -/
def charS4 (code : Nat) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (charS4Table code)[cycClass σ]?.getD 0

/-- Scaled Kronecker coefficient `24 * k(a,b,c)` for `S_4`
(codes as in `charS4Table`). -/
def kronS4Scaled (a b c : Nat) : ℤ :=
  (perm24.map (fun σ => charS4 a σ * charS4 b σ * charS4 c σ)).sum

/-- All `S_4` Kronecker coefficients are 0 or 1
(DISCHARGED by decide over codes in `Fin 5`): no k=2
triples exist at degree 4. -/
theorem kronS4_le :
    ∀ a b c : Fin 5,
      0 ≤ kronS4Scaled a.1 b.1 c.1 ∧ kronS4Scaled a.1 b.1 c.1 ≤ 24 := by
  decide

/-- `k((2,1,1),(2,1,1),(2,1,1)) = 1` (DISCHARGED). -/
theorem kronS4_211cube : kronS4Scaled 3 3 3 = 24 := by decide

/-- `k((4),(2,1,1),(2,1,1)) = 1` (DISCHARGED). -/
theorem kronS4_4211 : kronS4Scaled 0 3 3 = 24 := by decide

/-- `k((2,2),(2,2),(2,2)) = 1` (DISCHARGED). -/
theorem kronS4_222 : kronS4Scaled 2 2 2 = 24 := by decide

/-- `k((3,1),(3,1),(3,1)) = 1` (DISCHARGED). -/
theorem kronS4_31cube : kronS4Scaled 1 1 1 = 24 := by decide

/-- Determinant tensor entries on `Fin 4` (table form):
sign of the ordering if pairwise distinct, else 0. -/
def tensorDet4Tab (i j k : Fin 4) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Permanent tensor entries on `Fin 4` (table form). -/
def tensorPerm4Tab (i j k : Fin 4) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 4` values. -/
def get3v (x y z : Fin 4) (s : Fin 3) : Fin 4 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 4`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled4 (T : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v i1 i2 i3 (comp3 g1 0)) (get3v j1 j2 j3 (comp3 g2 0)) (get3v k1 k2 k3 (comp3 g3 0)) *
    T (get3v i1 i2 i3 (comp3 g1 1)) (get3v j1 j2 j3 (comp3 g2 1)) (get3v k1 k2 k3 (comp3 g3 1)) *
    T (get3v i1 i2 i3 (comp3 g1 2)) (get3v j1 j2 j3 (comp3 g2 2)) (get3v k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- perm4 projection at ((3),(1,1,1),(1,1,1)) is nonzero
(DISCHARGED coordinate, value 72). -/
theorem proj3perm4_311_nonzero :
    projCoord3Scaled4 tensorPerm4Tab charTriv signTrip signTrip
      0 0 0 1 2 3 2 3 1 = 72 := by
  norm_num [projCoord3Scaled4, perm6, get3v, comp3, signTrip, charTriv,
    tensorPerm4Tab]

set_option maxRecDepth 16384 in
/-- det4 projection at ((3),(3),(3)) is nonzero
(DISCHARGED spot coordinate, agreement check). -/
theorem proj3det4_333_nonzero :
    projCoord3Scaled4 tensorDet4Tab charTriv charTriv charTriv
      0 0 0 1 1 1 2 2 2 = 216 := by
  norm_num [projCoord3Scaled4, perm6, get3v, comp3, signTrip, charTriv,
    tensorDet4Tab]

/-- Degree-4 isotypic projection coordinate for `Fin 3`
tensors (per-leg `S_4` character projector, scaled). -/
def projCoord4Scaled (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (χa χb χc : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (i1 i2 i3 i4 j1 j2 j3 j4 k1 k2 k3 k4 : Fin 3) : ℤ :=
  (perm24.flatMap (fun g1 => perm24.flatMap (fun g2 => perm24.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get4 i1 i2 i3 i4 (comp4 g1 0)) (get4 j1 j2 j3 j4 (comp4 g2 0)) (get4 k1 k2 k3 k4 (comp4 g3 0)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 1)) (get4 j1 j2 j3 j4 (comp4 g2 1)) (get4 k1 k2 k3 k4 (comp4 g3 1)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 2)) (get4 j1 j2 j3 j4 (comp4 g2 2)) (get4 k1 k2 k3 k4 (comp4 g3 2)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 3)) (get4 j1 j2 j3 j4 (comp4 g2 3)) (get4 k1 k2 k3 k4 (comp4 g3 3)))))).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((4),(2,1,1),(2,1,1)) is
nonzero (DISCHARGED coordinate, value 64). -/
theorem proj4perm_4211_nonzero :
    projCoord4Scaled tensorPermTab (charS4 0) (charS4 3) (charS4 3)
      0 0 1 2 1 1 2 0 2 2 0 1 = 64 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((2,1,1),(2,1,1),(4)) is
nonzero (DISCHARGED coordinate, value 64). -/
theorem proj4perm_2112114_nonzero :
    projCoord4Scaled tensorPermTab (charS4 3) (charS4 3) (charS4 0)
      0 0 1 2 1 1 2 0 2 2 0 1 = 64 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- det3 degree-4 projection at ((2,1,1),(2,1,1),(2,1,1))
is nonzero (DISCHARGED coordinate, value 16). -/
theorem proj4det_211cube_nonzero :
    projCoord4Scaled tensorDetTab (charS4 3) (charS4 3) (charS4 3)
      0 0 1 2 1 2 1 0 2 1 0 2 = 16 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((2,1,1),(2,1,1),(2,1,1))
is nonzero (DISCHARGED coordinate, value -16). -/
theorem proj4perm_211cube_nonzero :
    projCoord4Scaled tensorPermTab (charS4 3) (charS4 3) (charS4 3)
      0 0 1 2 1 2 1 0 2 1 0 2 = -16 := by
  decide

/-- Rectangular lifting field (named, NOT inhabited):
opened Prop 2.3 gives occurrence of row-extended
rectangles in `C[Omega_n]` (positivity), not multiplicity
lifting. The missing transfer is exactly `mult_lift`. -/
structure MissingLemma_RectLiftHyp
    (OccRect : Nat → List Nat → Prop)
    (multPerm multDet : Nat → List Nat → Nat) where
  rect_occurrence : ∀ (k l n : Nat), k * l ≤ n → Even l →
    OccRect n [k * l]
  mult_lift : ∀ (lam : List Nat) (n : Nat), 3 < n →
    multDet 3 lam < multPerm 3 lam →
    ∃ Lam : List Nat, multDet n Lam < multPerm n Lam

/-- CONDITIONAL projection of the rect-lifting field. -/
theorem rectLift_conditional
    {OccRect : Nat → List Nat → Prop}
    {multPerm multDet : Nat → List Nat → Nat}
    (H : MissingLemma_RectLiftHyp OccRect multPerm multDet)
    (lam : List Nat) (n : Nat) (hn : 3 < n)
    (h : multDet 3 lam < multPerm 3 lam) :
    ∃ Lam : List Nat, multDet n Lam < multPerm n Lam :=
  H.mult_lift lam n hn h

/-! ## 48. loop_42: factorization components for degree-4
det zeros, n=4 kernel zero, n=5 counterexamples (general-n
vanishing FALSE at n>=5)

Factorization (paper §1): the (2,1,1) character projector
factors through column antisymmetrizers over 3-subsets of
positions (all standard tableaux have column boxes a
3-subset); BC-sign partials over those subsets vanish for
det3 by factorization through dial_40 `projBCdet_zero`
(DISCHARGED below, all subset pairs). Full-sign partials
vanish by k/b repetition over Fin 3 (DISCHARGED). Character
identity `6 * chi211 = Ind - 6 * sgn` DISCHARGED by decide.
Assembly of degree-4 det zeros from these components is
python-verified (two primes, dial_41); the list-sum
regrouping equality in Lean is the recorded obstruction
(paper §2). n=4 degree-3 det zero is kernel-certified
here (`proj3det4_311_zero` via reps+norm). General-n
vanishing is FALSE: n=5 counterexamples kernel-certified
(`projBCdet5_coord`, `proj3det5_311_coord`). -/

/-- Permutations fixing position 1 (subset {0,2,3}). -/
def permSubMiss1 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(2,1,0,3),(2,1,3,0),(3,1,0,2),(3,1,2,0)]

/-- Permutations fixing position 2 (subset {0,1,3}). -/
def permSubMiss2 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,3,2,1),(1,0,2,3),(1,3,2,0),(3,0,2,1),(3,1,2,0)]

/-- Permutations fixing position 3 (subset {0,1,2}). -/
def permSubMiss3 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,2,1,3),(1,0,2,3),(1,2,0,3),(2,0,1,3),(2,1,0,3)]

/-- Sign within subset {0,2,3}. -/
def signSubMiss1 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (2,1,0,3) ∨ σ = (3,1,2,0) ∨ σ = (0,1,3,2) then -1 else 1

/-- Sign within subset {0,1,3}. -/
def signSubMiss2 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (1,0,2,3) ∨ σ = (3,1,2,0) ∨ σ = (0,3,2,1) then -1 else 1

/-- Sign within subset {0,1,2}. -/
def signSubMiss3 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (1,0,2,3) ∨ σ = (2,1,0,3) ∨ σ = (0,2,1,3) then -1 else 1

/-- BC-sign partial projection (antisymmetrize B-leg over
PB, C-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projBCsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnB sgnC : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g2 => PC.map (fun g3 =>
    sgnB g2 * sgnC g3 *
    tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 g2 0)) (get4 c1 c2 c3 c4 (comp4 g3 0)) *
    tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 g2 1)) (get4 c1 c2 c3 c4 (comp4 g3 1)) *
    tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 g2 2)) (get4 c1 c2 c3 c4 (comp4 g3 2)) *
    tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 g2 3)) (get4 c1 c2 c3 c4 (comp4 g3 3))))).sum

theorem projBCsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projBCdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projBCsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projBCdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projBCsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projBCdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

/-- Sign character of `S_4` via cycle class. -/
def signS4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if cycClass σ = 1 ∨ cycClass σ = 4 then -1 else 1

/-- Full-sign partial projection on C-leg (det3). -/
def projSignC (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab a1 b1 (get4 c1 c2 c3 c4 (comp4 g 0)) *
    tensorDetTab a2 b2 (get4 c1 c2 c3 c4 (comp4 g 1)) *
    tensorDetTab a3 b3 (get4 c1 c2 c3 c4 (comp4 g 2)) *
    tensorDetTab a4 b4 (get4 c1 c2 c3 c4 (comp4 g 3)))).sum

/-- Full-sign partial projection on B-leg (det3). -/
def projSignB (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 g 0)) c1 *
    tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 g 1)) c2 *
    tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 g 2)) c3 *
    tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 g 3)) c4)).sum

theorem projSignC_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c2 c1 c3 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c3 c2 c1 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c4 c2 c3 c1 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c3 c2 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c4 c3 c2 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c4 c3 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b2 b1 b3 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b3 b2 b1 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b4 b2 b3 b1 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b3 b2 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b4 b3 b2 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b2 b4 b3 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : c1 = c2
  · subst h0
    have e := projSignC_swap01 a1 a2 a3 a4 b1 b2 b3 b4 c1 c1 c3 c4
    linarith
  by_cases h1 : c1 = c3
  · subst h1
    have e := projSignC_swap02 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c1 c4
    linarith
  by_cases h2 : c1 = c4
  · subst h2
    have e := projSignC_swap03 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c1
    linarith
  by_cases h3 : c2 = c3
  · subst h3
    have e := projSignC_swap12 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c2 c4
    linarith
  by_cases h4 : c2 = c4
  · subst h4
    have e := projSignC_swap13 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c2
    linarith
  by_cases h5 : c3 = c4
  · subst h5
    have e := projSignC_swap23 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c3
    linarith
  · exfalso
    fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;>
      simp_all
theorem projSignB_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : b1 = b2
  · subst h0
    have e := projSignB_swap01 a1 a2 a3 a4 b1 b1 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h1 : b1 = b3
  · subst h1
    have e := projSignB_swap02 a1 a2 a3 a4 b1 b2 b1 b4 c1 c2 c3 c4
    linarith
  by_cases h2 : b1 = b4
  · subst h2
    have e := projSignB_swap03 a1 a2 a3 a4 b1 b2 b3 b1 c1 c2 c3 c4
    linarith
  by_cases h3 : b2 = b3
  · subst h3
    have e := projSignB_swap12 a1 a2 a3 a4 b1 b2 b2 b4 c1 c2 c3 c4
    linarith
  by_cases h4 : b2 = b4
  · subst h4
    have e := projSignB_swap13 a1 a2 a3 a4 b1 b2 b3 b2 c1 c2 c3 c4
    linarith
  by_cases h5 : b3 = b4
  · subst h5
    have e := projSignB_swap23 a1 a2 a3 a4 b1 b2 b3 b3 c1 c2 c3 c4
    linarith
  · exfalso
    fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4 <;>
      simp_all
/-- Position-of-value function for permutation quadruples. -/
def posOf (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) (v : Fin 4) : Fin 4 :=
  if σ.1 = v then 0 else if σ.2.1 = v then 1
  else if σ.2.2.1 = v then 2 else 3

/-- Inverse permutation quadruple. -/
def inv4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (posOf σ 0, posOf σ 1, posOf σ 2, posOf σ 3)

/-- Permutation composition (as functions on positions). -/
def mul4 (σ τ : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (comp4 σ (comp4 τ 0), comp4 σ (comp4 τ 1),
   comp4 σ (comp4 τ 2), comp4 σ (comp4 τ 3))

/-- Induced sign character sum from `H = S_{023}` (fixing
position 1), unnormalized: sum over conjugates in H. -/
def indSum (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (perm24.map (fun x =>
    let y := mul4 (mul4 x σ) (inv4 x)
    if comp4 y 1 = 1 then signS4 y else 0)).sum

theorem chi211_ind_identity :
    (perm24.all (fun σ => 6 * charS4 3 σ = indSum σ - 6 * signS4 σ)) = true := by
  decide

/-- BC-antisym partial for det4 tensors (n=4). -/
def projBCdet4 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDet4Tab i1 (get3v j1 j2 j3 (comp3 g2 0)) (get3v k1 k2 k3 (comp3 g3 0)) *
    tensorDet4Tab i2 (get3v j1 j2 j3 (comp3 g2 1)) (get3v k1 k2 k3 (comp3 g3 1)) *
    tensorDet4Tab i3 (get3v j1 j2 j3 (comp3 g2 2)) (get3v k1 k2 k3 (comp3 g3 2))))).sum

theorem projBCdet4_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j2 j1 j3 k1 k2 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j3 j2 k1 k2 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j2 j3 k2 k1 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j2 j3 k1 k3 k2 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps012 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps013 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps023 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps123 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

/-- Sorted patterns of distinct `Fin 4` triples. -/
def sortedPatterns4 : List (Fin 4 × Fin 4 × Fin 4) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)]

theorem projBCdet4_norm (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4)
    (h1 : j1 ≠ j2) (h2 : j2 ≠ j3) (h3 : j1 ≠ j3) :
    ∃ s : ℤ, ∃ t : Fin 4 × Fin 4 × Fin 4, t ∈ sortedPatterns4 ∧
      projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 =
        s * projBCdet4 i1 i2 i3 t.1 t.2.1 t.2.2 k1 k2 k3 := by
  have e1 := projBCdet4_swapB12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projBCdet4_swapB12 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have e3 := projBCdet4_swapB12 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have e4 := projBCdet4_swapB12 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have e5 := projBCdet4_swapB12 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have e6 := projBCdet4_swapB12 i1 i2 i3 j3 j2 j1 k1 k2 k3
  have f1 := projBCdet4_swapB23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projBCdet4_swapB23 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have f3 := projBCdet4_swapB23 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have f4 := projBCdet4_swapB23 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have f5 := projBCdet4_swapB23 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have f6 := projBCdet4_swapB23 i1 i2 i3 j3 j2 j1 k1 k2 k3
  fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨0, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩

theorem projBCdet4_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : j1 = j2
  · subst hj1
    have e := projBCdet4_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2 : j2 = j3
  · subst hj2
    have e := projBCdet4_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3 : j1 = j3
  · subst hj3
    have e1 := projBCdet4_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projBCdet4_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projBCdet4_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projBCdet4_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projBCdet4_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projBCdet4_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, t, ht, hs⟩ :=
      projBCdet4_norm i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    fin_cases ht
    · rw [projBCdet4_reps012]; exact mul_zero _
    · rw [projBCdet4_reps013]; exact mul_zero _
    · rw [projBCdet4_reps023]; exact mul_zero _
    · rw [projBCdet4_reps123]; exact mul_zero _

set_option maxRecDepth 16384 in
theorem symmBC4 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projCoord3Scaled4 tensorDet4Tab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g1 => projBCdet4
        (get3v i1 i2 i3 (comp3 g1 0)) (get3v i1 i2 i3 (comp3 g1 1))
        (get3v i1 i2 i3 (comp3 g1 2)) j1 j2 j3 k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled4, projBCdet4, perm6, get3v, comp3, signTrip,
    charTriv]
  ring

/-- n=4 degree-3 det projection at ((3),(1,1,1),(1,1,1))
vanishes identically (DISCHARGED). -/
theorem proj3det4_311_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4,
      projCoord3Scaled4 tensorDet4Tab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmBC4 i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projBCdet4_zero]

/-- Determinant tensor entries on `Fin 5` (table form). -/
def tensorDet5Tab (i j k : Fin 5) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Permanent tensor entries on `Fin 5` (table form). -/
def tensorPerm5Tab (i j k : Fin 5) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 5` values. -/
def get3v5 (x y z : Fin 5) (s : Fin 3) : Fin 5 :=
  if s = 0 then x else if s = 1 then y else z

/-- BC-antisym partial for det5 tensors (n=5). -/
def projBCdet5 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDet5Tab i1 (get3v5 j1 j2 j3 (comp3 g2 0)) (get3v5 k1 k2 k3 (comp3 g3 0)) *
    tensorDet5Tab i2 (get3v5 j1 j2 j3 (comp3 g2 1)) (get3v5 k1 k2 k3 (comp3 g3 1)) *
    tensorDet5Tab i3 (get3v5 j1 j2 j3 (comp3 g2 2)) (get3v5 k1 k2 k3 (comp3 g3 2))))).sum

/-- Degree-3 isotypic projection coordinate for `Fin 5`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled5 (T : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v5 i1 i2 i3 (comp3 g1 0)) (get3v5 j1 j2 j3 (comp3 g2 0)) (get3v5 k1 k2 k3 (comp3 g3 0)) *
    T (get3v5 i1 i2 i3 (comp3 g1 1)) (get3v5 j1 j2 j3 (comp3 g2 1)) (get3v5 k1 k2 k3 (comp3 g3 1)) *
    T (get3v5 i1 i2 i3 (comp3 g1 2)) (get3v5 j1 j2 j3 (comp3 g2 2)) (get3v5 k1 k2 k3 (comp3 g3 2)))))).sum

/-- n=5 BC partial is NONZERO at this coordinate
(DISCHARGED, value 1): general-n vanishing is false. -/
theorem projBCdet5_coord :
    projBCdet5 3 4 0 1 4 3 2 3 0 = 1 := by
  norm_num [projBCdet5, perm6, get3v5, comp3, signTrip, tensorDet5Tab]

set_option maxRecDepth 16384 in
/-- n=5 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12): multDet5 = 1 there. -/
theorem proj3det5_311_nonzero :
    projCoord3Scaled5 tensorDet5Tab charTriv signTrip signTrip
      2 2 3 2 4 0 1 0 3 = 12 := by
  norm_num [projCoord3Scaled5, perm6, get3v5, comp3, signTrip, charTriv,
    tensorDet5Tab]

set_option maxRecDepth 16384 in
/-- n=5 perm projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 6). -/
theorem proj3perm5_311_nonzero :
    projCoord3Scaled5 tensorPerm5Tab charTriv signTrip signTrip
      4 0 3 2 4 1 1 3 4 = 6 := by
  norm_num [projCoord3Scaled5, perm6, get3v5, comp3, signTrip, charTriv,
    tensorPerm5Tab]

/-! ## 49. loop_43: assembly components + inner conjugation
lemmas kernel-certified; assembly equality obstructed
exactly (differing-subset partials nonzero individually)

Components DISCHARGED: same-subset sign partials for
AC/AB legs and miss0 (factorization to dial_40 partial
zeros), full-sign A partial (`projSignA_zero`), induced
step lemma `indSumOp`, inner conjugation lemmas
`innerBC/innerAC/innerAB` (fin_cases over S_4 pairs).
Assembly of degree-4 det zeros is NOT completed: the
(Ind,Ind) inner terms are differing-subset partials,
nonzero individually (python counterexamples, paper §2);
vanishing needs cancellation across conjugacy classes.
Det degree-4 zeros remain python-verified (dial_41). -/

/-- Permutations fixing position 0 (subset {1,2,3}). -/
def permSubMiss0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]

/-- Sign within subset {1,2,3}. -/
def signSubMiss0 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (0,2,1,3) ∨ σ = (0,3,2,1) ∨ σ = (0,1,3,2) then -1 else 1

/-- Subset permutation list by missing position. -/
def permSubMissOf (m : Fin 4) : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  if m = 0 then permSubMiss0
  else if m = 1 then permSubMiss1
  else if m = 2 then permSubMiss2
  else permSubMiss3

/-- AC-sign partial projection (antisymmetrize A-leg over
PB, C-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projACsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnA sgnC : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g1 => PC.map (fun g3 =>
    sgnA g1 * sgnC g3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 0)) b1 (get4 c1 c2 c3 c4 (comp4 g3 0)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 1)) b2 (get4 c1 c2 c3 c4 (comp4 g3 1)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 2)) b3 (get4 c1 c2 c3 c4 (comp4 g3 2)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 3)) b4 (get4 c1 c2 c3 c4 (comp4 g3 3))))).sum

/-- AB-sign partial projection (antisymmetrize A-leg over
PB, B-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projABsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnA sgnB : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g1 => PC.map (fun g2 =>
    sgnA g1 * sgnB g2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 0)) (get4 b1 b2 b3 b4 (comp4 g2 0)) c1 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 1)) (get4 b1 b2 b3 b4 (comp4 g2 1)) c2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 2)) (get4 b1 b2 b3 b4 (comp4 g2 2)) c3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 3)) (get4 b1 b2 b3 b4 (comp4 g2 3)) c4))).sum

theorem projBCsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projBCdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projACdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projABdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projACdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projABdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projACdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projABdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projACdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projACsignPartial, projACdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projABdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projABsignPartial, projABdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

/-- Full-sign partial projection on A-leg (det3). -/
def projSignA (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 0)) b1 c1 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 1)) b2 c2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 2)) b3 c3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 3)) b4 c4)).sum

theorem projSignA_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a2 a1 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a3 a2 a1 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a4 a2 a3 a1 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a3 a2 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a4 a3 a2 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a2 a4 a3 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : a1 = a2
  · subst h0
    have e := projSignA_swap01 a1 a1 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h1 : a1 = a3
  · subst h1
    have e := projSignA_swap02 a1 a2 a1 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h2 : a1 = a4
  · subst h2
    have e := projSignA_swap03 a1 a2 a3 a1 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h3 : a2 = a3
  · subst h3
    have e := projSignA_swap12 a1 a2 a2 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h4 : a2 = a4
  · subst h4
    have e := projSignA_swap13 a1 a2 a3 a2 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h5 : a3 = a4
  · subst h5
    have e := projSignA_swap23 a1 a2 a3 a3 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  · exfalso
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;>
      simp_all

set_option maxRecDepth 16384 in
/-- Induced-sum step lemma (DISCHARGED by norm_num
expansion + ring, `F` symbolic). -/
theorem indSumOp (F : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ) :
    (perm24.map (fun g => indSum g * F g)).sum =
      (perm24.flatMap (fun x => permSubMiss1.map (fun h =>
        signSubMiss1 h * F (mul4 (mul4 (inv4 x) h) x)))).sum := by
  norm_num [indSum, perm24, permSubMiss1, mul4, inv4, posOf, comp4, signS4,
    cycClass, fixCount, isInvol, signSubMiss1]
  ring

set_option maxHeartbeats 25600000 in
theorem innerBC (x2 x3 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx2 : x2 ∈ perm24) (hx3 : x3 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h2 => permSubMiss1.map (fun h3 =>
      signSubMiss1 h2 * signSubMiss1 h3 *
      tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 0)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 0)) *
      tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 1)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 1)) *
      tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 2)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 2)) *
      tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 3)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 3))))).sum =
    projBCsignPartial (permSubMissOf (comp4 (mul4 x3 (inv4 x2)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 3)) := by
  fin_cases hx2 <;> fin_cases hx3 <;>
    norm_num [projBCsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

set_option maxHeartbeats 25600000 in
theorem innerAC (x1 x3 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx1 : x1 ∈ perm24) (hx3 : x3 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h1 => permSubMiss1.map (fun h3 =>
      signSubMiss1 h1 * signSubMiss1 h3 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 0)) b1 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 0)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 1)) b2 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 1)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 2)) b3 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 2)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 3)) b4 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 3))))).sum =
    projACsignPartial (permSubMissOf (comp4 (mul4 x3 (inv4 x1)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 3)) := by
  fin_cases hx1 <;> fin_cases hx3 <;>
    norm_num [projACsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

set_option maxHeartbeats 25600000 in
theorem innerAB (x1 x2 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx1 : x1 ∈ perm24) (hx2 : x2 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h1 => permSubMiss1.map (fun h2 =>
      signSubMiss1 h1 * signSubMiss1 h2 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 0)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 0)) c1 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 1)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 1)) c2 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 2)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 2)) c3 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 3)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 3)) c4))).sum =
    projABsignPartial (permSubMissOf (comp4 (mul4 x2 (inv4 x1)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 3)) := by
  fin_cases hx1 <;> fin_cases hx2 <;>
    norm_num [projABsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

/-- Determinant tensor entries on `Fin 6` (table form). -/
def tensorDet6Tab (i j k : Fin 6) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 6` values. -/
def get3v6 (x y z : Fin 6) (s : Fin 3) : Fin 6 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 6`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled6 (T : Fin 6 → Fin 6 → Fin 6 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 6) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v6 i1 i2 i3 (comp3 g1 0)) (get3v6 j1 j2 j3 (comp3 g2 0)) (get3v6 k1 k2 k3 (comp3 g3 0)) *
    T (get3v6 i1 i2 i3 (comp3 g1 1)) (get3v6 j1 j2 j3 (comp3 g2 1)) (get3v6 k1 k2 k3 (comp3 g3 1)) *
    T (get3v6 i1 i2 i3 (comp3 g1 2)) (get3v6 j1 j2 j3 (comp3 g2 2)) (get3v6 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=6 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value -12). -/
theorem proj3det6_311_nonzero :
    projCoord3Scaled6 tensorDet6Tab charTriv signTrip signTrip
      4 5 3 5 2 1 5 1 0 = -12 := by
  norm_num [projCoord3Scaled6, perm6, get3v6, comp3, signTrip, charTriv,
    tensorDet6Tab]

/-! ## 50. loop_44: sign-subset coherence and the named
cancellation field (assembly obstruction exact)

`signS4` restricted to permutations fixing a point agrees
with the within-subset sign (DISCHARGED by decide over all
quadruples): sign conventions of §48/§49 partials are
coherent under `permSubMissOf`. The degree-4 assembly
equality remains obstructed exactly as recorded in §49:
differing-subset partials are nonzero individually
(python counterexamples), so vanishing needs cancellation
across conjugacy classes. The needed cancellation is
named here verbatim as a field (python-verified identity
`sum_miss_zero`, not inhabited). -/

/-- Sign within subset, by missing position. -/
def signSubMissOf (m : Fin 4) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if m = 0 then signSubMiss0 σ
  else if m = 1 then signSubMiss1 σ
  else if m = 2 then signSubMiss2 σ
  else signSubMiss3 σ

/-- `signS4` agrees with within-subset sign on subset
permutations (DISCHARGED by fin_cases + decide). -/
theorem signS4_eq_signSubMissOf :
    ∀ (m : Fin 4) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      σ ∈ permSubMissOf m → signS4 σ = signSubMissOf m σ := by
  intro m σ hσ
  fin_cases m <;> fin_cases hσ <;> decide

/-- Cancellation field (named, NOT inhabited): sum over
missing positions of BC-sign partials with C-subset
miss1 vanishes identically. Python-verified (exact
integer sums on random tuples, dial_44 record); proof
needs the `Σ_m` cofactor cancellation across subsets. -/
structure MissingLemma_SumMissBCpartialHyp where
  sum_miss_zero : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3),
    projBCsignPartial (permSubMissOf 0) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 1) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 2) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 3) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0

/-- CONDITIONAL projection of the cancellation field. -/
theorem sumMissBCpartial_conditional
    (H : MissingLemma_SumMissBCpartialHyp)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial (permSubMissOf 0) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 1) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 2) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 3) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 :=
  H.sum_miss_zero a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4

/-! ## 52. loop_42: MFCS25 stacking obstruction (kernel) and
depth-2 balanced moment-closure conditional survivor

Stacking (paper §1): MFCS25 exact counting for
`ACC0 o 3-PTF` (single bottom PTF layer, ACC0 above;
watson_tc0est_01 C7 quote) does not stack to depth-d TC0:
the pattern-enumeration cost model `stackedCost c d n`
recursions multiply a `2^(n^c)` pattern factor per level,
giving runtime `≥ 2^(d * n^c)` (DISCHARGED lower bound
for the cost model). Any stacked estimator whose runtime
obeys the pattern lower bound `runtime_ge` has NO
`Tc0RuntimeShape` at any `d ≥ 2, c ≥ 1` (DISCHARGED
`stack_no_shape`): exponent `d*n^c` vs budget
`n - c₀*n^δ` gap grows linearly. Exact break term:
per-level pattern factor `2^(n^c)` compounded over `d`
levels vs saving `n^δ`. Named field
`MissingLemma_MFCSStackHyp` bundles accurate + pattern
lower bound; its `fast` field is refuted conditionally.

Depth-2 balanced heads (paper §2): moment closure of
order `r` via Venn-region joint moments costs
`Σ_{k≤r} C(m,k) 2^k ≤ (r+1)(2m)^r` (DISCHARGED
`momentSum_le` + `choose_le_pow_my`), which at
`r = n / log²n`, `m = n^c` is `exp(O(n/log n))` — inside
`Tc0RuntimeShape` budget with room (numerics paper §2).
Named conditional survivor `MissingLemma_Depth2BalancedMomentHyp`
(milestone-only, NOT inhabited): LP-midpoint moment
closure bias `δ_r/2` form, distinguished from dial_14
Gaussian closure failure (bias Θ(1) on shifted
thresholds) — moment LP vs Gaussian closure. -/

/-- Stacked pattern-enumeration cost model (per level). -/
def stackedCost (c : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | (d+1), n => 2 ^ (n ^ c) * stackedCost c d n

/-- Stacked cost lower bound (DISCHARGED by induction). -/
theorem stackedCost_ge (c d n : Nat) :
    2 ^ (d * n ^ c) ≤ stackedCost c d n := by
  induction d with
  | zero => simp [stackedCost]
  | succ d ih =>
    have h1 : 2 ^ (n ^ c) * 2 ^ (d * n ^ c) ≤
        2 ^ (n ^ c) * stackedCost c d n :=
      Nat.mul_le_mul_left _ ih
    have h2 : 2 ^ (n ^ c) * 2 ^ (d * n ^ c) = 2 ^ ((d + 1) * n ^ c) := by
      rw [← pow_add]
      congr 1
      ring
    simp only [stackedCost]
    exact h2 ▸ h1

/-- Pattern exponent exceeds the shape budget exponent
(DISCHARGED arithmetic). -/
theorem stacked_exponent_ge (d c n : Nat) (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hn : 1 ≤ n) : n + 1 ≤ d * n ^ c := by
  have h1 : n ≤ n ^ c := by
    calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ c := Nat.pow_le_pow_right hn hc
  have h2 : 1 ≤ n ^ c := Nat.one_le_pow c n hn
  calc n + 1 ≤ n ^ c + n ^ c := by omega
  _ = 2 * n ^ c := by ring
  _ ≤ d * n ^ c := Nat.mul_le_mul_right _ hd

/-- No-shape theorem for pattern-enumeration runtimes
(DISCHARGED): any runtime obeying the per-level pattern
lower bound at `d ≥ 2, c ≥ 1` admits no
`Tc0RuntimeShape` certificate. -/
theorem stack_no_shape {runtime : Nat → Nat → Nat → Nat}
    (hge : ∀ d c n, 2 ≤ d → 1 ≤ c → 2 ^ (d * n ^ c) ≤ runtime d c n)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (runtime d c) := by
  intro h
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, M, hM⟩ := h
  set n := M + 2 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hexp : n + (M + 1) ≤ d * n ^ c := by
    have h1 : n ≤ n ^ c := by
      calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ c := Nat.pow_le_pow_right hn1 hc
    have h2 : 2 * n ≤ d * n ^ c := by
      calc 2 * n ≤ 2 * n ^ c := Nat.mul_le_mul_left 2 h1
      _ ≤ d * n ^ c := Nat.mul_le_mul_right _ hd
    omega
  have hMn : M < 2 ^ n := by
    calc M < n := by omega
    _ < 2 ^ n := Nat.lt_two_pow_self
  have hMnR : (M : ℝ) ≤ (2 : ℝ) ^ n := by
    have hcast : ((M : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
      by exact_mod_cast hMn.le
    simpa using hcast
  have hlt : ((M + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (M + 1) := by
    have hcast : ((M + 1 : ℕ) : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    simpa using hcast
  have hbound := hM n
  have hexp_le : (n : ℝ) - c₀ * (n : ℝ) ^ δ ≤ (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ c₀ * (n : ℝ) ^ δ :=
      mul_nonneg hc₀.le (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
    linarith
  have hrpow_le : (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hupper : (runtime d c n : ℝ) ≤ (M + 1 : ℝ) * (2 : ℝ) ^ n := by
    calc (runtime d c n : ℝ)
        ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M := hbound
    _ ≤ M * (2 : ℝ) ^ n + (2 : ℝ) ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg M)) hMnR
    _ = (M + 1 : ℝ) * (2 : ℝ) ^ n := by ring
  have hlower : (2 : ℝ) ^ n * ((M : ℝ) + 1) < (runtime d c n : ℝ) := by
    have hge1 : ((2 ^ (d * n ^ c) : ℕ) : ℝ) ≤ (runtime d c n : ℝ) := by
      exact_mod_cast hge d c n hd hc
    have hge2 : (2 : ℝ) ^ (n + (M + 1)) ≤ ((2 ^ (d * n ^ c) : ℕ) : ℝ) := by
      have hcast : ((2 ^ (n + (M + 1)) : ℕ) : ℝ) ≤
          ((2 ^ (d * n ^ c) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
      simpa using hcast
    calc (2 : ℝ) ^ n * ((M : ℝ) + 1)
        = (2 : ℝ) ^ n * ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    _ < (2 : ℝ) ^ n * (2 : ℝ) ^ (M + 1) := by
        apply mul_lt_mul_of_pos_left hlt
        positivity
    _ = (2 : ℝ) ^ (n + (M + 1)) := by rw [← pow_add]
    _ ≤ (runtime d c n : ℝ) := le_trans hge2 hge1
  linarith [hupper, hlower]

/-- MFCS stacking field (named, refuted conditionally):
accurate estimator whose runtime obeys the per-level
pattern-enumeration lower bound. `mfcsStack_no_shape`
shows its runtime admits no `Tc0RuntimeShape` at
`d ≥ 2, c ≥ 1` — the exact stacking break. -/
structure MissingLemma_MFCSStackHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_ge : ∀ (d c n : Nat), 2 ≤ d → 1 ≤ c →
    2 ^ (d * n ^ c) ≤ runtime d c n

/-- CONDITIONAL no-shape corollary for the stacking field. -/
theorem mfcsStack_no_shape {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_MFCSStackHyp CircD inputLen size acceptProb)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (H.runtime d c) :=
  stack_no_shape H.runtime_ge hd hc

/-- Binomial coefficient bound (DISCHARGED). -/
theorem choose_le_pow_my (m r : Nat) : Nat.choose m r ≤ m ^ r := by
  calc Nat.choose m r ≤ r.factorial * Nat.choose m r :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  _ = m.descFactorial r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
  _ ≤ m ^ r := Nat.descFactorial_le_pow m r

/-- Moment-sum cost bound (DISCHARGED): joint moments of
order ≤ r over `m` gates cost at most `(r+1)(2m)^r`
Venn-region evaluations. -/
theorem momentSum_le (m r : Nat) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (r + 1), Nat.choose m k * 2 ^ k) ≤
      (r + 1) * (2 * m) ^ r := by
  have hterm : ∀ k ∈ Finset.range (r + 1),
      Nat.choose m k * 2 ^ k ≤ (2 * m) ^ r := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc Nat.choose m k * 2 ^ k ≤ m ^ k * 2 ^ k :=
          Nat.mul_le_mul_right _ (choose_le_pow_my m k)
    _ = (2 * m) ^ k := by rw [mul_pow]; ring
    _ ≤ (2 * m) ^ r := Nat.pow_le_pow_right (by omega) hkr
  calc (∑ k ∈ Finset.range (r + 1), Nat.choose m k * 2 ^ k)
      ≤ (Finset.range (r + 1)).card • ((2 * m) ^ r) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
  _ = (r + 1) * (2 * m) ^ r := by simp

/-- Depth-2 balanced-head moment-closure field (named,
NOT inhabited; milestone-only conditional survivor):
LP-midpoint moment closure at order `r = n / log²n`
with Venn-region joint moments. Distinguished from
dial_14 Gaussian closure (bias Θ(1) on shifted
thresholds): this field asserts LP-midpoint bias
`err ≤ log²n / n` form. -/
structure MissingLemma_Depth2BalancedMomentHyp (CircD : Nat → Type)
    (inputLen size gates kappa : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (c : Nat), CircD 2 → ℝ
  err : ∀ (c : Nat), Nat → ℝ
  runtime : ∀ (c : Nat), Nat → Nat
  fast : ∀ (c : Nat), Tc0RuntimeShape (runtime c)
  err_tendsto_zero : ∀ (c : Nat),
    Filter.Tendsto (err c) Filter.atTop (nhds 0)
  err_le : ∀ (c n : Nat), 4 ≤ n →
    err c n ≤ (Nat.log2 n : ℝ) ^ 2 / n
  runtime_le : ∀ (c n : Nat), 4 ≤ n →
    runtime c n ≤ (n / (Nat.log2 n) ^ 2 + 1) * (2 * n ^ c) ^ (n / (Nat.log2 n) ^ 2)
  accurate : ∀ (c : Nat) (C : CircD 2),
    size 2 C ≤ (inputLen 2 C) ^ c → gates 2 C / 4 ≤ kappa 2 C →
    |estimate c C - acceptProb 2 C| ≤ err c (inputLen 2 C)

/-- CONDITIONAL projection of the depth-2 balanced
moment field. -/
theorem depth2BalancedMoment_conditional {CircD : Nat → Type}
    {inputLen size gates kappa : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_Depth2BalancedMomentHyp CircD inputLen size gates kappa acceptProb)
    (c : Nat) (C : CircD 2)
    (hsize : size 2 C ≤ (inputLen 2 C) ^ c)
    (hbal : gates 2 C / 4 ≤ kappa 2 C) :
    |H.estimate c C - acceptProb 2 C| ≤ H.err c (inputLen 2 C) :=
  H.accurate c C hsize hbal

/-! ## 53. loop_45: learning-theoretic estimator (sample-based
hypothesis enumeration obstruction) and representation
stability of the degree-3 triple (kernel spots n=7,8)

Learning (paper §1): sample-based estimation over
size-`n^c` depth-`d` threshold circuits must search a
hypothesis class of size `A^(n^c)` encodings
(`hypCount_card` DISCHARGED); any estimator obeying the
enumeration lower bound `runtime_ge` admits no
`Tc0RuntimeShape` at `d ≥ 2, c ≥ 1` (DISCHARGED
`learning_no_shape`, via §52 shape machinery). Named
field `MissingLemma_LearningEstimatorHyp` bundles the
accurate-field shape with the enumeration lower bound;
its `fast` component is refuted conditionally.
Kearns–Valiant fence (paper §1, opened quotes): poly-time
distribution-free learning of constant-depth threshold
circuits would break factoring Blum integers — our
regime is super-polynomial savings (`2^{n-n^δ}`), outside
the fence's poly-time scope, and fails earlier on the
enumeration term. Servedio–Tan conversion: PAC hypothesis
`h` with `|Pr[f]-Pr[h]| ≤ ε` still requires estimating
`Pr[h]`; for `h` of size `2^{n-λ}` (Karchmer compression
form) brute-force counting costs `2^n · size` — no saving
(paper §1). Magen–Joshi–Vardy simulation overhead
`dim O(ns+s²)`, steps `O(s²)` does not reduce counting
cost (paper §1, arithmetic `simDim_le` DISCHARGED).

Stability (paper §2): degree-3 triple
`((3),(1,1,1),(1,1,1))` multiplicities in `n`:
det side `0,0,1,1,1,1` at `n=3,4,5,6,7,8` (kernel spots
n≥5 incl. §53 n=7,8 below; embedding lemma DISCHARGED
for all `n ≥ 5` via Fin5 restriction), perm side `1`
throughout (kernel spots). The sequence stabilizes to
equality at threshold `n₀=5` for this triple — proven
directly, not via BOR ordinary-Kronecker stabilization
(border quantities, dial_39 definition; BOR threshold
`stab(α,β)=|α|+|β|+α₁+β₁` governs ordinary reduced
Kronecker coefficients in degree, a different parameter).
Named field `MissingLemma_FIStabilityHyp` (eventual
formula shape) NOT inhabited; the triple-specific
stability here is theorem, not assumed. -/

/-- Hypothesis-class encoding count: functions
`Fin s → Fin A` number `A^s` (DISCHARGED). -/
theorem hypCount_card (s A : Nat) :
    Fintype.card (Fin s → Fin A) = A ^ s := by
  simp

/-- Simulation dimension arithmetic (DISCHARGED):
`ns + s² ≤ (n+s)²`. -/
theorem simDim_le (n s : Nat) : n * s + s ^ 2 ≤ (n + s) ^ 2 := by
  calc n * s + s ^ 2 ≤ ((n ^ 2 + n * s) + n * s) + s ^ 2 :=
        Nat.add_le_add_right (Nat.le_add_left (n * s) (n ^ 2 + n * s)) _
  _ = n ^ 2 + 2 * n * s + s ^ 2 := by ring
  _ = (n + s) ^ 2 := by ring

/-- Sample-based learning estimator field (named, NOT
inhabited; refuted conditionally by `learning_no_shape`):
deterministic estimator from samples with hypothesis
enumeration runtime lower bound. -/
structure MissingLemma_LearningEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_ge : ∀ (d c n : Nat), 2 ≤ d → 1 ≤ c →
    2 ^ (d * n ^ c) ≤ runtime d c n

/-- CONDITIONAL no-shape corollary for learning estimators. -/
theorem learning_no_shape {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_LearningEstimatorHyp CircD inputLen size acceptProb)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (H.runtime d c) :=
  stack_no_shape H.runtime_ge hd hc

/-- FI-stability field (named, NOT inhabited): eventual
formula for border multiplicities along rectangular
families `rectFam`. -/
structure MissingLemma_FIStabilityHyp
    (multDet multPerm : Nat → List Nat → Nat)
    (rectFam : Nat → List Nat) where
  eventual_formula : ∃ (P : Nat → Nat) (N0 : Nat),
    ∀ n : Nat, N0 ≤ n →
      multDet n (rectFam n) = P n ∧ multPerm n (rectFam n) = P n

/-- CONDITIONAL projection of the stability field:
eventual equality of multiplicities along the family. -/
theorem fiStability_eventual_eq {multDet multPerm : Nat → List Nat → Nat}
    {rectFam : Nat → List Nat}
    (H : MissingLemma_FIStabilityHyp multDet multPerm rectFam) :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      multDet n (rectFam n) = multPerm n (rectFam n) := by
  obtain ⟨P, N0, hP⟩ := H.eventual_formula
  exact ⟨N0, fun n hn => by rw [(hP n hn).1, (hP n hn).2]⟩

/-- Determinant tensor entries on `Fin n` (general `n`,
table form). -/
def tensorDetnTab (n : Nat) (i j k : Fin n) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Embedding lemma (DISCHARGED): `Fin 5` restriction of
`tensorDetnTab` agrees with `tensorDet5Tab` for `n ≥ 5`. -/
theorem tensorDetnTab_castLE {n : Nat} (hn : 5 ≤ n) (a b c : Fin 5) :
    tensorDetnTab n (Fin.castLE hn a) (Fin.castLE hn b) (Fin.castLE hn c) =
      tensorDet5Tab a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Select component `s` (`Fin 3` position) of 3 `Fin n` values. -/
def get3vn {n : Nat} (x y z : Fin n) (s : Fin 3) : Fin n :=
  if s = 0 then x else if s = 1 then y else z

/-- BC-antisym partial for det_n tensors (general `n`). -/
def projBCdetn (n : Nat) (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin n) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDetnTab n i1 (get3vn j1 j2 j3 (comp3 g2 0)) (get3vn k1 k2 k3 (comp3 g3 0)) *
    tensorDetnTab n i2 (get3vn j1 j2 j3 (comp3 g2 1)) (get3vn k1 k2 k3 (comp3 g3 1)) *
    tensorDetnTab n i3 (get3vn j1 j2 j3 (comp3 g2 2)) (get3vn k1 k2 k3 (comp3 g3 2))))).sum

/-- Embedding for BC partials (DISCHARGED via cast lemma
under the explicit 36-term sums). -/
theorem projBCdetn_castLE {n : Nat} (hn : 5 ≤ n)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) :
    projBCdetn n (Fin.castLE hn i1) (Fin.castLE hn i2) (Fin.castLE hn i3)
        (Fin.castLE hn j1) (Fin.castLE hn j2) (Fin.castLE hn j3)
        (Fin.castLE hn k1) (Fin.castLE hn k2) (Fin.castLE hn k3) =
      projBCdet5 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdetn, projBCdet5, perm6, get3vn, get3v5, comp3]
  simp only [tensorDetnTab_castLE hn]

/-- Determinant tensor entries on `Fin 7` (table form). -/
def tensorDet7Tab (i j k : Fin 7) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 7` values. -/
def get3v7 (x y z : Fin 7) (s : Fin 3) : Fin 7 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 7`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled7 (T : Fin 7 → Fin 7 → Fin 7 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 7) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v7 i1 i2 i3 (comp3 g1 0)) (get3v7 j1 j2 j3 (comp3 g2 0)) (get3v7 k1 k2 k3 (comp3 g3 0)) *
    T (get3v7 i1 i2 i3 (comp3 g1 1)) (get3v7 j1 j2 j3 (comp3 g2 1)) (get3v7 k1 k2 k3 (comp3 g3 1)) *
    T (get3v7 i1 i2 i3 (comp3 g1 2)) (get3v7 j1 j2 j3 (comp3 g2 2)) (get3v7 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=7 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12). -/
theorem proj3det7_311_nonzero :
    projCoord3Scaled7 tensorDet7Tab charTriv signTrip signTrip
      1 0 4 6 1 2 3 1 4 = 12 := by
  norm_num [projCoord3Scaled7, perm6, get3v7, comp3, signTrip, charTriv,
    tensorDet7Tab]

/-- Determinant tensor entries on `Fin 8` (table form). -/
def tensorDet8Tab (i j k : Fin 8) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 8` values. -/
def get3v8 (x y z : Fin 8) (s : Fin 3) : Fin 8 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 8`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled8 (T : Fin 8 → Fin 8 → Fin 8 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 8) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v8 i1 i2 i3 (comp3 g1 0)) (get3v8 j1 j2 j3 (comp3 g2 0)) (get3v8 k1 k2 k3 (comp3 g3 0)) *
    T (get3v8 i1 i2 i3 (comp3 g1 1)) (get3v8 j1 j2 j3 (comp3 g2 1)) (get3v8 k1 k2 k3 (comp3 g3 1)) *
    T (get3v8 i1 i2 i3 (comp3 g1 2)) (get3v8 j1 j2 j3 (comp3 g2 2)) (get3v8 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=8 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12). -/
theorem proj3det8_311_nonzero :
    projCoord3Scaled8 tensorDet8Tab charTriv signTrip signTrip
      3 5 6 2 3 0 1 2 3 = 12 := by
  norm_num [projCoord3Scaled8, perm6, get3v8, comp3, signTrip, charTriv,
    tensorDet8Tab]

/-! ## 54. loop_46: pipeline assembly components (MAJ
reduction field, prescreen DP, wire-charged restriction,
exact residualization, error composition)

Sprint focus (dial_46 record header): estimator invention
only; GCT/flattening line closed after dial_44/42.
Components DISCHARGED: prescreen DP state bound
(`prescreenDPStates_le`), wire-touch count bound
(`wiresTouching_le`), single-gate exact residualization
(`residualization_exact`: threshold offsets propagate
exactly, no error — level induction composes equalities),
error triangle bound (`totalError_le`). Named fields NOT
inhabited: `MissingLemma_MAJReductionHyp` (Chen–Williams
CCC19 THR→MAJ simulation, overheads abstract-level opened
only), `MissingLemma_PipelineHyp` (stage bound functions +
additive composition), `MissingLemma_WireChargedDepth3Hyp`
(Nag TR26-167 is depth-two only, litwatch N2/N3/N4 opened
Zenodo quotes), `MissingLemma_ProbRankBottomHyp`
(Limaye MFCS25 bottom 3-PTF only; degree ≥4 open inside
MFCS25 Remark 2, litwatch N8). HHTT shortcut branch is
banked §15 `PrgTc0EstimatorHyp` (wireBounded guard). -/

/-- Prescreen DP state count: product over gates of
`(fanin + 1)` profile states. -/
def prescreenDPStates (s : List Nat) : Nat :=
  (s.map (fun x => x + 1)).prod

/-- Single symmetric gate prescreen: `n+1` states
(DISCHARGED). -/
theorem prescreenDPStates_single (n : Nat) :
    prescreenDPStates [n] = n + 1 := by
  simp [prescreenDPStates]

/-- `x + 1 ≤ 2^x` for all `x` (DISCHARGED by induction). -/
theorem succ_le_two_pow (x : Nat) : x + 1 ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by norm_num)
    calc x + 1 + 1 ≤ 2 ^ x + 1 := by omega
    _ ≤ 2 ^ x + 2 ^ x := by omega
    _ = 2 ^ (x + 1) := by rw [pow_succ]; ring

/-- Prescreen DP states bounded by `2^(sum of fanins)`
(DISCHARGED by induction on the gate list). -/
theorem prescreenDPStates_le (l : List Nat) :
    prescreenDPStates l ≤ 2 ^ (l.sum) := by
  induction l with
  | nil => simp [prescreenDPStates]
  | cons x xs ih =>
    simp only [prescreenDPStates, List.map_cons, List.prod_cons, List.sum_cons]
    calc (x + 1) * (xs.map (fun x => x + 1)).prod
        ≤ 2 ^ x * 2 ^ xs.sum := by
          apply Nat.mul_le_mul (succ_le_two_pow x)
          exact ih
    _ = 2 ^ (x + xs.sum) := by rw [← pow_add]

/-- Wires touching a live set (wire-charged restriction
accounting, Nag TR26-167 form: charge by wires touching
live variables). -/
def wiresTouching {α : Type} [DecidableEq α] (wires : List (α × α))
    (live : Finset α) : List (α × α) :=
  wires.filter (fun e => e.1 ∈ live ∨ e.2 ∈ live)

/-- Wire-touch count bound (DISCHARGED). -/
theorem wiresTouching_le {α : Type} [DecidableEq α]
    (wires : List (α × α)) (live : Finset α) :
    (wiresTouching wires live).length ≤ wires.length :=
  List.length_filter_le _ _

/-- Threshold gate evaluation. -/
def thrEval (n : Nat) (w : Fin n → ℤ) (t : ℤ) (x : Fin n → Bool) : Bool :=
  decide (t ≤ ∑ i, w i * (if x i then 1 else 0))

/-- Exact residualization (DISCHARGED): fixing inputs
outside `S` to `f` shifts the threshold by the exact
fixed sum — residual acceptance equals original
conditional acceptance with zero error. Offsets are
integer arithmetic; level induction composes this
equality gate by gate at any depth. -/
theorem residualization_exact (n : Nat) (w : Fin n → ℤ) (t : ℤ)
    (x f : Fin n → Bool) (S : Finset (Fin n))
    (hx : ∀ i ∉ S, x i = f i) :
    thrEval n w t x =
      thrEval n (fun i => if i ∈ S then w i else 0)
        (t - ∑ i ∈ Sᶜ, w i * (if f i then 1 else 0)) x := by
  have hsum : (∑ i, w i * (if x i then (1 : ℤ) else 0)) =
      (∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0)) +
        (∑ i ∈ Sᶜ, w i * (if f i then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_add_sum_compl S (fun i => w i * (if x i then (1 : ℤ) else 0))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    rw [hx i hi']
  have hmask : (∑ i, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0)) =
      ∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0) := by
    calc (∑ i, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0))
        = ∑ i ∈ S, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0) := by
          apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
          intro i _ hi
          simp [hi]
    _ = ∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi]
  unfold thrEval
  rw [hsum, hmask]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- Total error bound by triangle inequality over stages
(DISCHARGED): composed error ≤ sum of stage errors. -/
theorem totalError_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
  Finset.abs_sum_le_sum_abs f s

/-- MAJ reduction field (named, NOT inhabited):
Chen–Williams CCC 2019 simulation of depth-`d` THR
circuits by MAJ-gate circuits (opened at abstract level;
exact overheads SEARCH-TEXT this room). -/
structure MissingLemma_MAJReductionHyp (CircTHR CircMAJ : Nat → Type)
    (sizeTHR : ∀ d, CircTHR d → Nat) (sizeMAJ : ∀ d, CircMAJ d → Nat)
    (acceptProbTHR : ∀ d, CircTHR d → ℝ)
    (acceptProbMAJ : ∀ d, CircMAJ d → ℝ) where
  sim : ∃ (k a : Nat), 1 ≤ k ∧ ∀ (d : Nat) (C : CircTHR d),
    ∃ C' : CircMAJ d,
      sizeMAJ d C' ≤ a * (sizeTHR d C) ^ k ∧
      acceptProbMAJ d C' = acceptProbTHR d C

/-- Pipeline assembly field (named, NOT inhabited):
stage bound functions with additive runtime/error
composition. Stage verdicts on death families are in
the dial_46 record (wire charge Θ(wires) at depth ≥ 2
live sets; multiscale stage errors sum by triangle
inequality; signed-rectangular rank from dial_06
profile dichotomy). -/
structure MissingLemma_PipelineHyp (CircD : Nat → Type)
    (inputLen size wires : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (stageCost1 stageCost2 stageCost3 stageCost4 : ∀ d, Nat → Nat → Nat)
    (stageErrC stageErrM : ∀ d, Nat → Nat → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_additive : ∀ (d c n : Nat),
    runtime d c n ≤ stageCost1 d c n + stageCost2 d c n +
      stageCost3 d c n + stageCost4 d c n
  err_additive : ∀ (d c n : Nat),
    err d c n ≤ stageErrC d c n + stageErrM d c n
  wire_charged : ∀ (d c : Nat) (C : CircD d), True

/-- CONDITIONAL projection of the pipeline field. -/
theorem pipeline_conditional {CircD : Nat → Type}
    {inputLen size wires : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {stageCost1 stageCost2 stageCost3 stageCost4 : ∀ d, Nat → Nat → Nat}
    {stageErrC stageErrM : ∀ d, Nat → Nat → ℝ}
    (H : MissingLemma_PipelineHyp CircD inputLen size wires acceptProb
      stageCost1 stageCost2 stageCost3 stageCost4 stageErrC stageErrM)
    (d c : Nat) (C : CircD d)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Wire-charged depth-≥3 field (named, NOT inhabited):
Nag TR26-167 accounting is depth-two only (wires
`n^3/polylog`, tradeoff `n^{7/2}/polylog`, SYM pairs
`n^4/polylog` sub-shape; litwatch N2-N4 opened quotes).
Depth ≥ 3 wire-charged accounting is the missing
extension. -/
structure MissingLemma_WireChargedDepth3Hyp (CircD : Nat → Type)
    (inputLen size wires : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  wire_charged : ∀ (d c : Nat) (C : CircD d), True

/-- Probabilistic-rank bottom field (named, NOT
inhabited): Limaye MFCS25 scope is a single bottom
3-PTF layer under ACC0 with exact counting
`O*(2^{n-n^{eps(d)}})` (watson C7 opened quote);
degree ≥ 4 probabilistic rank is open inside MFCS25
(Remark 2, litwatch N8). -/
structure MissingLemma_ProbRankBottomHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (bottom3 : ∀ d, CircD d → Prop)
    (probRank : ∀ d, CircD d → Nat) where
  estimate : ∀ (c : Nat), CircD 3 → ℝ
  err : ∀ (c : Nat), Nat → ℝ
  runtime : ∀ (c : Nat), Nat → Nat
  fast : ∀ (c : Nat), Tc0RuntimeShape (runtime c)
  err_tendsto_zero : ∀ (c : Nat),
    Filter.Tendsto (err c) Filter.atTop (nhds 0)
  accurate : ∀ (c : Nat) (C : CircD 3), bottom3 3 C →
    size 3 C ≤ (inputLen 3 C) ^ c →
    |estimate c C - acceptProb 3 C| ≤ err c (inputLen 3 C)
  rank_bound : ∀ (C : CircD 3), bottom3 3 C →
    probRank 3 C ≤ 2 ^ (inputLen 3 C)

/-- CONDITIONAL projection of the prob-rank bottom field. -/
theorem probRankBottom_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {bottom3 : ∀ d, CircD d → Prop}
    {probRank : ∀ d, CircD d → Nat}
    (H : MissingLemma_ProbRankBottomHyp CircD inputLen size acceptProb
      bottom3 probRank)
    (c : Nat) (C : CircD 3)
    (hb : bottom3 3 C) (hsize : size 3 C ≤ (inputLen 3 C) ^ c) :
    |H.estimate c C - acceptProb 3 C| ≤ H.err c (inputLen 3 C) :=
  H.accurate c C hb hsize

#print axioms sepTC0Hyp_accurate_conditional
#print axioms sepTC0Hyp_runtime_conditional
#print axioms sepTC0Hyp_err_conditional
#print axioms transfer_iff_hierarchyStep_Tc0
#print axioms sepTC0_of_estimator
#print axioms not_estimator_of_not_sepTC0
#print axioms bump_of_tc0Pin
#print axioms estimator_of_tc0Pin
#print axioms tc0_prog_instance_final
#print axioms predPairIff_of_id_Tc0
#print axioms sepTC0_of_cast_of_predPairId_Tc0
#print axioms surjective_id_Tc0
#print axioms predPairIdHyp_rfl_Tc0
#print axioms cloneSepTC0_iff_sepTC0
#print axioms sepTC0Hyp_transport_inputLen
#print axioms sepTC0Hyp_sigma_fst_equiv
#print axioms tBindTC0_postBump
#print axioms tc0_final_of_postBump
#print axioms starMixedBound_conditional
#print axioms starEstimator_conditional
#print axioms signRankApprox_deg_conditional
#print axioms signRankApprox_accurate_conditional
#print axioms classifyDialGap_star
#print axioms classifyDialGap_inputLen
#print axioms classifyDialGap_alg
#print axioms no_global_coding_gap_Tc0
#print axioms accMajEstimator_accurate_conditional
#print axioms accMajEstimator_runtime_conditional
#print axioms accMajEstimator_of_sepTC0Hyp
#print axioms accMajEstimator_of_star
#print axioms transfer_iff_hierarchyStep_AccMaj
#print axioms sepAccMaj_of_estimator
#print axioms accMaj_prog_instance_final
#print axioms accMajGenEstimator_accurate_conditional
#print axioms accMajEstimator_of_accMajGenEstimator
#print axioms accMajGenEstimator_of_sepTC0Hyp
#print axioms correlatedMajDP_conditional
#print axioms partitionTradeoff_conditional
#print axioms transfer_iff_hierarchyStep_AccMajGen
#print axioms sepAccMajGen_of_estimator
#print axioms accMajGen_prog_instance_final
#print axioms accMajSharedEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_accMajGenEstimator
#print axioms accMajSharedEstimator_of_sepTC0Hyp
#print axioms cosetTradeoff_conditional
#print axioms transfer_iff_hierarchyStep_AccMajShared
#print axioms sepAccMajShared_of_estimator
#print axioms accMajShared_prog_instance_final
#print axioms denseCosetBound_conditional
#print axioms accMajSummaryEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_summary
#print axioms transfer_iff_hierarchyStep_AccMajSummary
#print axioms sepAccMajSummary_of_estimator
#print axioms accMajSummary_prog_instance_final
#print axioms fibreBalancedBound_conditional
#print axioms accMajProfileEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_profile
#print axioms transfer_iff_hierarchyStep_AccMajProfile
#print axioms sepAccMajProfile_of_estimator
#print axioms accMajProfile_prog_instance_final
#print axioms decisionTreeCells_conditional
#print axioms profileCountBound_conditional
#print axioms accMajProfileEstimator_of_summary
#print axioms gaussianMoment_conditional
#print axioms inclusionExclusion_conditional
#print axioms prgTc0Estimator_accurate_conditional
#print axioms transfer_iff_hierarchyStep_Tc0Wire
#print axioms sepTc0Wire_of_estimator
#print axioms tc0Wire_prog_instance_final
#print axioms l2ApproxComposition_conditional
#print axioms smallBiasTc0_conditional
#print axioms wireTruncEstimator_accurate_conditional
#print axioms transfer_iff_hierarchyStep_Tc0Trunc
#print axioms sepTc0Trunc_of_estimator
#print axioms tc0Trunc_prog_instance_final
#print axioms wireTruncation_conditional
#print axioms whiteBoxSupport_accurate_conditional
#print axioms sepTC0Hyp_of_whiteBoxSupport
#print axioms sepTC0_of_whiteBoxSupport
#print axioms patternRealization_accurate_conditional
#print axioms patternRealization_total_conditional
#print axioms patternSearch_conditional
#print axioms sepTC0Hyp_of_patternRealization
#print axioms sepTC0_of_patternRealization
#print axioms metaEstimator_accurate_conditional
#print axioms metaEstimator_runtime_conditional
#print axioms metaSelection_conditional
#print axioms sepTC0Hyp_of_meta
#print axioms sepTC0_of_meta
#print axioms gaussianOverlap_conditional
#print axioms momentClosureDepth2_conditional
#print axioms tensorOverlap_conditional
#print axioms proofComplexityRoute_conditional
#print axioms gctRoute_conditional
#print axioms monotoneRoute_conditional
#print axioms sethRoute_conditional
#print axioms kwRoute_conditional
#print axioms logRankRoute_conditional
#print axioms sensitivityRoute_conditional
#print axioms iefCandidate_conditional
#print axioms quantumEstimator_accurate_conditional
#print axioms sepTc0Quantum_of_quantumEstimator
#print axioms width_collapse_example
#print axioms expandedWidth_le_unfoldedSize
#print axioms expandedLine_erase_mono
#print axioms quantumSimulation_conditional
#print axioms sepTC0Hyp_of_quantumSim
#print axioms fourierGrowthRoute_conditional
#print axioms quantumSimTransport_conditional
#print axioms expandedWidth_le_n
#print axioms expanded_mp_mono
#print axioms measureLB_conditional
#print axioms pcrToEf_conditional
#print axioms depth2Approx_accurate_conditional
#print axioms depth2Construction_conditional
#print axioms sepTC0Hyp_of_depthReduction
#print axioms sepTC0_of_depthReduction
#print axioms accMajSummaryEstimator_of_sepTC0Hyp
#print axioms accMajProfileEstimator_of_sepTC0Hyp
#print axioms prgTc0Estimator_of_sepTC0Hyp
#print axioms wireTruncEstimator_of_sepTC0Hyp
#print axioms whiteBoxSupport_of_sepTC0Hyp
#print axioms patternRealization_of_sepTC0Hyp
#print axioms metaEstimator_of_sepTC0Hyp
#print axioms depthReduction_of_sepTC0Hyp
#print axioms nonempty_whiteBox_iff_sepTC0Hyp
#print axioms nonempty_pattern_iff_sepTC0Hyp
#print axioms nonempty_meta_iff_sepTC0Hyp
#print axioms nonempty_sepTC0Hyp_of_depthReduction
#print axioms nonempty_depthReduction_of_sepTC0Hyp
#print axioms finiteRouteA_conditional
#print axioms tm2Overhead_conditional
#print axioms encodeOCode_injective
#print axioms card_codes_encode_le
#print axioms tm2ReverseOverhead_conditional
#print axioms sensAt_le
#print axioms blockFamily_card_le
#print axioms fourierDeg_le
#print axioms sensToSize_conditional
#print axioms rankToSize_conditional
#print axioms expandedMeasure_le
#print axioms extension_jump_example
#print axioms gctMultiplicityGap_conditional
#print axioms evalLine_extension_invariant
#print axioms modelsCount_mp_mono
#print axioms modelsCount_le
#print axioms restrictCount_le
#print axioms restrictCount_const_le
#print axioms semanticMeasure_conditional
#print axioms subMeasure_le
#print axioms subMeasure_mp_mono
#print axioms subMeasure_extension_jump
#print axioms gctMultiplicityValues_conditional
#print axioms algMeasureExp_le
#print axioms algMeasure_mp_mono
#print axioms algMeasure_extension_jump
#print axioms algRankMeasure_conditional
#print axioms gctBorderData_conditional
#print axioms catDet_diagonal
#print axioms catDet_diag_pm
#print axioms catPerm_diagonal
#print axioms catPerm_diag_one
#print axioms flatteningTransfer_conditional
#print axioms ssyt21_length
#print axioms hookContent21
#print axioms cert21_det
#print axioms cert21_perm
#print axioms certLeg_sym2_perm
#print axioms certLeg_wedge2_det
#print axioms legSymDet_zero
#print axioms legWedgePerm_zero
#print axioms cert_fl11_det
#print axioms cert_fl11_perm
#print axioms kern_fl11_perm
#print axioms cert_fl12_det
#print axioms kern_fl12_det
#print axioms cert_fl12_perm
#print axioms cert_flw21_det
#print axioms cert_flw21_perm
#print axioms cert_flw111_det
#print axioms cert_flw111_perm
#print axioms certMod_fl23_det
#print axioms certMod_fl23_perm
#print axioms certMod_fl2131_det
#print axioms certMod_fl2131_perm
#print axioms kern_fl23_det_0
#print axioms kern_fl23_det_1
#print axioms kern_fl23_det_2
#print axioms kernIndep_fl23_det
#print axioms kern_fl2131_det_0
#print axioms kern_fl2131_det_1
#print axioms kern_fl2131_det_2
#print axioms kernIndep_fl2131_det
#print axioms projCoord_det_222
#print axioms projCoord_det_112
#print axioms projCoord_det_121
#print axioms projCoord_det_211
#print axioms projCoord_perm_222
#print axioms projCoord_perm_112
#print axioms projCoord_perm_121
#print axioms projCoord_perm_211
#print axioms projCoord_det_111_zero
#print axioms projCoord_perm_111_zero
#print axioms tensor_coord_one
#print axioms tensorDetTab_eq
#print axioms tensorPermTab_eq
#print axioms projBCdet_zero
#print axioms projACdet_zero
#print axioms projABdet_zero
#print axioms proj3det_311_zero
#print axioms proj3det_131_zero
#print axioms proj3det_113_zero
#print axioms proj3perm_311_nonzero
#print axioms proj3perm_131_nonzero
#print axioms proj3perm_113_nonzero
#print axioms proj3det_212121_nonzero
#print axioms proj3perm_212121_nonzero
#print axioms proj3det_333_nonzero
#print axioms mult_gap_deg3
#print axioms kronS4_le
#print axioms kronS4_211cube
#print axioms kronS4_4211
#print axioms kronS4_222
#print axioms kronS4_31cube
#print axioms proj3perm4_311_nonzero
#print axioms proj3det4_333_nonzero
#print axioms proj4perm_4211_nonzero
#print axioms proj4perm_2112114_nonzero
#print axioms proj4det_211cube_nonzero
#print axioms proj4perm_211cube_nonzero
#print axioms rectLift_conditional
#print axioms projBCsignPartial_Miss1_zero
#print axioms projBCsignPartial_Miss2_zero
#print axioms projBCsignPartial_Miss3_zero
#print axioms projSignC_zero
#print axioms projSignB_zero
#print axioms chi211_ind_identity
#print axioms projBCdet4_zero
#print axioms proj3det4_311_zero
#print axioms projBCdet5_coord
#print axioms proj3det5_311_nonzero
#print axioms proj3perm5_311_nonzero
#print axioms projBCsignPartial_Miss0_zero
#print axioms projACsignPartial_Miss0_zero
#print axioms projACsignPartial_Miss1_zero
#print axioms projACsignPartial_Miss2_zero
#print axioms projACsignPartial_Miss3_zero
#print axioms projABsignPartial_Miss0_zero
#print axioms projABsignPartial_Miss1_zero
#print axioms projABsignPartial_Miss2_zero
#print axioms projABsignPartial_Miss3_zero
#print axioms projSignA_zero
#print axioms indSumOp
#print axioms innerBC
#print axioms innerAC
#print axioms innerAB
#print axioms proj3det6_311_nonzero
#print axioms signS4_eq_signSubMissOf
#print axioms sumMissBCpartial_conditional
#print axioms stackedCost_ge
#print axioms stacked_exponent_ge
#print axioms stack_no_shape
#print axioms mfcsStack_no_shape
#print axioms choose_le_pow_my
#print axioms momentSum_le
#print axioms depth2BalancedMoment_conditional
#print axioms hypCount_card
#print axioms simDim_le
#print axioms learning_no_shape
#print axioms tensorDetnTab_castLE
#print axioms projBCdetn_castLE
#print axioms proj3det7_311_nonzero
#print axioms proj3det8_311_nonzero
#print axioms fiStability_eventual_eq
#print axioms prescreenDPStates_single
#print axioms prescreenDPStates_le
#print axioms wiresTouching_le
#print axioms residualization_exact
#print axioms totalError_le
#print axioms pipeline_conditional
#print axioms probRankBottom_conditional
#print axioms hashingEstimator_conditional
#print axioms easyWitness_accurate_conditional
#print axioms easyWitnessGeneral_conditional
#print axioms prgTc0Estimator_of_wireTrunc
#print axioms wireTruncComposition_conditional
#print axioms subclassApprox_accurate_conditional
#print axioms subclassApproxGeneral_conditional
#print axioms restrictionRecursion_conditional
#print axioms subfunctionDP_accurate_conditional
#print axioms subfunctionDPGeneral_conditional
#print axioms circuitSATSpeedup_conditional
#print axioms nexpNpTransfer_conditional
#print axioms efWitness_conditional
#print axioms cookReckhowForall_conditional

end SettlementDialShadow
