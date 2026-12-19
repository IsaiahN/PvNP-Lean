import Mathlib.Tactic

/-!
# GenerableBridgeToy — ROOM GJ-2 GENERABLE-GRADE BridgeSpec correspondence attempt (FINITE)

ONE SCOPED CLAIM (registration, ROOM GJ-2): the CF ZK <-> mild-OWF BridgeSpec
correspondence at GENERABLE grade only. Full-bridge claim EXCLUDED by
construction. Premise split, named in every stamp below:

- UNIFORM premise -> GENERABLE conclusion only (upstream:
  `OneWay.exists_generableZKProof_of_mem_NP`, uniform `OneWay f`,
  `Cslib.Crypto.GenerableZeroKnowledge`).
- NONUNIFORM premise (`NonuniformOneWay f`) / `GMW.AdvicePRG` (novel premise,
  "not known to follow from a uniform PRG or one-way function") -> general
  auxiliary-input conclusion (`AuxiliaryInputZeroKnowledge`).
- `GenerableZeroKnowledge` is upstream-stated "incomparable" with Goldreich
  [Goldreich1998Fragments] Definition 4.3.8; it is NOT the full ZK bridge.

GRADE: finite / list-based facsimile of the upstream GENERABLE statement
SHAPE, self-contained (Mathlib only, SelectionToy discipline). Upstream
definitions are REPRODUCED as minimal shapes read in place from
`CslibFrontier/Crypto/Computational/ZeroKnowledge.lean` (not imported, not
vendored; see ROOM GJ-2 paper for verbatim quotes). Corridor shape is
reproduced from `OwfAcceptSpec.lean` / `ZkShapeSpec.lean` (Run 1528).
TOY/finite grade is never merged with upstream general grade; generable
facsimile is never merged with full (auxiliary-input) ZK. No P=NP / P!=NP
claim. Route ceiling intact. The kernel is the arbiter.

## WHAT IS BUILT (exactly the theorems below)

- `aux_imp_gen`: ToyAux -> ToyGenerable (the upstream direction
  `AuxiliaryInputZeroKnowledge.generableZeroKnowledge`, at facsimile grade).
- `gen_not_aux_pGood`: a protocol that is ToyGenerable and not ToyAux
  (premise split, finite counterexample).
- `not_gen_pBad`: a protocol that is not ToyGenerable (finite counterexample).
- Corridor-shape counterexamples: the genuine corridor shape
  (`piTableToy`) joined to `pBad` is not generable; joined to `pGood` is
  generable-but-not-aux. So corridor shape alone does not determine either
  conclusion for an arbitrary joined protocol.
- `advice_pGood`: with family-advice (simulator may depend on the whole
  triple of families) a simulator for `pGood` exists pointwise-in-n, while
  no witness-free pointwise simulator works on all triples (`not_aux_pGood`).
  Finite analogue of the advice premise shape ONLY; this is NOT
  `GMW.AdvicePRG` formalised.

## NAMED GAPS (never claimed)

- PPT, `ComputableInPolyTime`, `ComputationallyIndistinguishable`,
  negligible advantage, interactive prover/verifier programs: replaced by
  declared finite lists / exact equality of Bool views. The verifier is a
  dummy list entry (views are already post-interaction). No upstream import
  was built in this pass.
- Goldreich Definition 4.3.8 incomparability: upstream-quoted in the paper,
  NOT formalised here.
- No scalarization occurs in this file: no bits/actions price is summed;
  predicates are kept separate per object.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace GenerableBridgeToy

/-! ### 0. Corridor ZK shape, reproduced (OwfAcceptSpec / ZkShapeSpec, Run 1528) -/

abbrev W := Fin 16

/-- The candidate-inverter language, reproduced verbatim in shape from
`OwfAcceptSpec.candInv` (8 closed forms over `Fin 16`). -/
def candInvToy : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- The corridor one-way predicate at toy grade (reproduced shape). -/
@[reducible] def OneWayToyC (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInvToy i (f x) ≠ x

/-- THE CORRIDOR ZK SHAPE (ZkShapeSpec mating: the ZK shape IS the one-way
predicate at this grade). PREMISE SIDE ONLY: this is the UNIFORM-shaped
premise slot, never a ZK conclusion at any grade. -/
@[reducible] def CorridorZkShape (f : W → W) : Prop := OneWayToyC f

/-- The genuine corridor candidate, reproduced from `OwfAcceptSpec.piTable`. -/
def piTableToy : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

theorem piTable_shape : CorridorZkShape piTableToy := by decide

theorem id_not_shape : ¬ CorridorZkShape id := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [candInvToy] at hx

/-! ### 1. Upstream GENERABLE shape, finite facsimile (reproduced, not imported)

Upstream skeleton (`GenerableZeroKnowledge`, ZeroKnowledge.lean:171-185):
`∀ Vstar PPT, ∃ S PPT witness-free, ∀ a w z generable-from-1^n, valid →
indistinguishable(realView, S)`. Facsimile: `Vstar` ranges over the declared
singleton dummy list; generable families range over `genTriples`;
indistinguishability is exact equality of the Bool view; the simulator `g`
is witness-free by type (it receives `n, a, z`, never `w`). -/

/-- A triple of families `(a, w, z)`, each indexed by the security
parameter `n : Fin 2`. -/
abbrev Triple := (Fin 2 → Fin 2) × (Fin 2 → Bool) × (Fin 2 → Bool)

/-- A toy protocol: the real interaction view at `(n, a, w, z)`. -/
def ToyProtocol := Fin 2 → Fin 2 → Bool → Bool → Bool

/-- The declared (dummy) verifier class: one verifier, ignored by the views
(post-interaction views). Named simplification, never hidden. -/
def verifierList : List (Fin 2 → Fin 2 → Bool → Bool) := [fun _n _a z => z]

/-- Generable triples (declared): at `n = 1` the witness is determined by
`(a, z)`; at `n = 0` two triples share `(a, z)` with different `w`. -/
def t1 : Triple := (![0, 0], ![true, true], ![false, false])
def t2 : Triple := (![0, 1], ![false, true], ![false, false])
def t3 : Triple := (![1, 0], ![true, false], ![true, true])

/-- The non-generable triple: at `n = 1` it shares `(a, z) = (0, true)` with
`t3` but carries the opposite witness. -/
def t4 : Triple := (![0, 0], ![true, true], ![false, true])

/-- GENERABLE families (declared finite list). -/
def genTriples : List Triple := [t1, t2, t3]

/-- ALL families in the toy aux class (declared finite list): the generable
triples plus the non-generable `t4`. At toy grade "arbitrary polynomially
bounded" is replaced by this declared list. -/
def allTriples : List Triple := [t1, t2, t3, t4]

/-- TOY GENERABLE conclusion (upstream `GenerableZeroKnowledge` shape). -/
@[reducible] def ToyGenerable (P : ToyProtocol) : Prop :=
  ∀ _V ∈ verifierList, ∃ g : Fin 2 → Fin 2 → Bool → Bool,
    ∀ t ∈ genTriples, ∀ n : Fin 2,
      P n (t.1 n) (t.2.1 n) (t.2.2 n) = g n (t.1 n) (t.2.2 n)

/-- TOY AUXILIARY-INPUT conclusion (upstream `AuxiliaryInputZeroKnowledge`
shape): same, over all declared families. This is the FULL-side conclusion
the generable grade must never be merged with. -/
@[reducible] def ToyAux (P : ToyProtocol) : Prop :=
  ∀ _V ∈ verifierList, ∃ g : Fin 2 → Fin 2 → Bool → Bool,
    ∀ t ∈ allTriples, ∀ n : Fin 2,
      P n (t.1 n) (t.2.1 n) (t.2.2 n) = g n (t.1 n) (t.2.2 n)

/-- The bad protocol: the view is the witness itself, everywhere. -/
def pBad : ToyProtocol := fun _n _a w _z => w

/-- The good protocol: the view hides the witness at `n = 0` and leaks it
at `n = 1`. Generable (witness determined at `n = 1` on generable triples),
not aux (undetermined at `n = 1` on all triples). -/
def pGood : ToyProtocol := fun n _a w _z => if n = 0 then true else w

/-- The witness-free simulator for `pGood` on generable triples. -/
def gGood : Fin 2 → Fin 2 → Bool → Bool := fun n _a z => if n = 0 then true else !z

/-! ### 2. The premise split at facsimile grade -/

/-- **AUX -> GENERABLE** (upstream direction, facsimile grade): restriction
of the family list. UNIFORM/generable side only; no aux conclusion drawn. -/
theorem aux_imp_gen (P : ToyProtocol) (h : ToyAux P) : ToyGenerable P := by
  intro V hV
  obtain ⟨g, hg⟩ := h V hV
  refine ⟨g, fun t ht n => hg t ?_ n⟩
  simp only [genTriples, allTriples, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with rfl | rfl | rfl <;> simp

/-- **pGood IS GENERABLE** (facsimile grade, premise: generable families). -/
theorem gen_pGood : ToyGenerable pGood := by
  intro _V _hV
  refine ⟨gGood, ?_⟩
  intro t ht
  simp only [genTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · decide
  · decide
  · decide

/-- **pGood IS NOT AUX** (facsimile grade): `t3`/`t4` share `(n,a,z)` at
`n = 1` with opposite witnesses; no witness-free pointwise simulator matches
both. The generable conclusion does not buy the aux conclusion. -/
theorem not_aux_pGood : ¬ ToyAux pGood := by
  intro h
  obtain ⟨g, hg⟩ := h (fun _n _a z => z) (by simp [verifierList])
  have h3 := hg t3 (by simp [allTriples]) 1
  have h4 := hg t4 (by simp [allTriples]) 1
  simp [pGood, t3, t4] at h3 h4
  rw [h3] at h4
  exact (by decide : ¬ ((false : Bool) = true)) h4

/-- **GENERABLE DOES NOT IMPLY AUX** (facsimile grade, premise split):
`pGood` is the counterexample. -/
theorem gen_not_aux : ∃ P : ToyProtocol, ToyGenerable P ∧ ¬ ToyAux P :=
  ⟨pGood, gen_pGood, not_aux_pGood⟩

/-- **pBad IS NOT GENERABLE** (facsimile grade): `t1`/`t2` share `(n,a,z)`
at `n = 0` with opposite witnesses; no witness-free simulator matches the
leaking view even on generable triples. -/
theorem not_gen_pBad : ¬ ToyGenerable pBad := by
  intro h
  obtain ⟨g, hg⟩ := h (fun _n _a z => z) (by simp [verifierList])
  have h1 := hg t1 (by simp [genTriples]) 0
  have h2 := hg t2 (by simp [genTriples]) 0
  simp [pBad, t1, t2] at h1 h2
  rw [h1] at h2
  exact (by decide : ¬ ((true : Bool) = false)) h2

/-! ### 3. Corridor-shape joins: shape alone determines neither conclusion -/

/-- **CORRIDOR SHAPE \nRightarrow GENERABLE for an arbitrary joined protocol**
(facsimile grade): the genuine `piTableToy` joined to `pBad`. -/
theorem shape_not_imp_gen :
    ∃ (f : W → W) (P : ToyProtocol), CorridorZkShape f ∧ ¬ ToyGenerable P :=
  ⟨piTableToy, pBad, piTable_shape, not_gen_pBad⟩

/-- **CORRIDOR SHAPE + GENERABLE \nRightarrow AUX** (facsimile grade, premise
split in the stamp): the genuine shape joined to `pGood`. The uniform-shaped
corridor premise buys at most the generable conclusion for this join; the
aux conclusion fails. NONUNIFORM/advice premise is the named missing side. -/
theorem shape_gen_not_aux :
    ∃ (f : W → W) (P : ToyProtocol),
      CorridorZkShape f ∧ ToyGenerable P ∧ ¬ ToyAux P :=
  ⟨piTableToy, pGood, piTable_shape, gen_pGood, not_aux_pGood⟩

/-- **CORRIDOR SHAPE \nRightarrow AUX** (facsimile grade): same join. -/
theorem shape_not_imp_aux :
    ∃ (f : W → W) (P : ToyProtocol), CorridorZkShape f ∧ ¬ ToyAux P :=
  ⟨piTableToy, pGood, piTable_shape, not_aux_pGood⟩

/-! ### 4. Family-advice contrast (finite analogue of the advice shape ONLY) -/

/-- FAMILY-ADVICE simulator: `g` may depend on the whole triple of families
(the advice shape), unlike the witness-free pointwise `g` in
`ToyGenerable`/`ToyAux`. This is NOT `GMW.AdvicePRG` formalised; it only
exhibits, at facsimile grade, that the aux failure for `pGood` is exactly
the absence of family advice. -/
@[reducible] def ToyFamilyAdviceSim (P : ToyProtocol) : Prop :=
  ∃ g : Triple → Fin 2 → Bool,
    ∀ t ∈ allTriples, ∀ n : Fin 2, P n (t.1 n) (t.2.1 n) (t.2.2 n) = g t n

theorem advice_pGood : ToyFamilyAdviceSim pGood :=
  ⟨fun t n => pGood n (t.1 n) (t.2.1 n) (t.2.2 n), fun _t _ht _n => rfl⟩

/-- **ADVICE WITHOUT POINTWISE SIMULATION** (facsimile grade): family advice
exists for `pGood` on all triples, pointwise witness-free simulation does
not. Premise split, visible inside one file. -/
theorem advice_not_pointwise : ToyFamilyAdviceSim pGood ∧ ¬ ToyAux pGood :=
  ⟨advice_pGood, not_aux_pGood⟩

/-! ### 5. Counts (declared denominators, never averaged) -/

theorem genTriples_count : genTriples.length = 3 := by decide
theorem allTriples_count : allTriples.length = 4 := by decide

/-! ### 6. Capstone receipt (GENERABLE-facsimile grade; premises as stamped) -/

theorem generableBridgeReceipt :
    (∀ P : ToyProtocol, ToyAux P → ToyGenerable P) ∧
    (∃ P : ToyProtocol, ToyGenerable P ∧ ¬ ToyAux P) ∧
    (∃ P : ToyProtocol, ¬ ToyGenerable P) ∧
    (∃ (f : W → W) (P : ToyProtocol), CorridorZkShape f ∧ ¬ ToyGenerable P) ∧
    (∃ (f : W → W) (P : ToyProtocol),
      CorridorZkShape f ∧ ToyGenerable P ∧ ¬ ToyAux P) ∧
    ToyFamilyAdviceSim pGood ∧ ¬ ToyAux pGood ∧ ¬ CorridorZkShape id :=
  ⟨fun P h => aux_imp_gen P h, gen_not_aux,
   ⟨pBad, not_gen_pBad⟩, shape_not_imp_gen, shape_gen_not_aux,
   advice_pGood, not_aux_pGood, id_not_shape⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration) -/

#print axioms piTable_shape
#print axioms id_not_shape
#print axioms aux_imp_gen
#print axioms gen_pGood
#print axioms not_aux_pGood
#print axioms gen_not_aux
#print axioms not_gen_pBad
#print axioms shape_not_imp_gen
#print axioms shape_gen_not_aux
#print axioms shape_not_imp_aux
#print axioms advice_pGood
#print axioms advice_not_pointwise
#print axioms genTriples_count
#print axioms allTriples_count
#print axioms generableBridgeReceipt

#check @generableBridgeReceipt

end GenerableBridgeToy
