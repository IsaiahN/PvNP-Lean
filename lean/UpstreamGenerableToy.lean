import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification

/-!
# UpstreamGenerableToy — ROOM GK-2 upstream-generable correspondence attempt

ONE SCOPED CLAIM (registration, ROOM GK-2): correspondence between the corridor
ZK shape (`ZkShapeSpec`/`BridgeSpec` pattern) and the ACTUAL upstream
`Cslib.Crypto.GenerableZeroKnowledge` definitions, importing the upstream
module `CslibFrontier.Crypto.Computational.ZeroKnowledge` (and
`...ZeroKnowledge.Amplification` for the uniform builder) in the lake
environment. Upstream bodies are read in place under
`PvNP-Lean/lean/.lake/packages/cslib-frontier/`; nothing is vendored.

Premise split, named in every stamp (Run 1610):
- UNIFORM premise (`Cslib.Crypto.OneWay f`) -> GENERABLE conclusion only
  (`GenerableZeroKnowledge`; upstream
  `OneWay.exists_generableZKProof_of_mem_NP`, Amplification.lean:331).
- NONUNIFORM premise (`NonuniformOneWay f`) / `GMW.AdvicePRG` (novel premise,
  "not known to follow from a uniform PRG or one-way function",
  GMW/Simulator.lean:913-914) -> auxiliary-input conclusion
  (`AuxiliaryInputZeroKnowledge`).
- `GenerableZeroKnowledge` is upstream-stated "incomparable" with Goldreich
  [Goldreich1998Fragments] Definition 4.3.8 (ZeroKnowledge.lean:153-154);
  generable != full ZK. The full ZK bridge is EXCLUDED by construction.

GRADE: this file's upstream theorems are stated and proved over the ACTUAL
upstream definitions (applied, not reproduced) and are stamped GENERABLE,
never full ZK. The corridor side is reproduced at toy grade from
`OwfAcceptSpec`/`ZkShapeSpec` (Run 1528), following the `GenerableBridgeToy`
discipline (imports first, axiom audit at the bottom, decidable bases).

## WHAT IS BUILT (exactly the theorems below)

- `aux_imp_gen_upstream`: upstream `AuxiliaryInputZeroKnowledge` ->
  upstream `GenerableZeroKnowledge`, by applying the upstream theorem
  `AuxiliaryInputZeroKnowledge.generableZeroKnowledge`
  (ZeroKnowledge.lean:252-255). Direction only; no new protocol built.
- `uniformOneWay_generable_upstream`: upstream uniform `OneWay f` and
  `A ∈ NP enc` -> exists an upstream `ZKProof` whose bundled zero-knowledge
  property is `GenerableZeroKnowledge`, by applying the upstream uniform
  builder `OneWay.exists_generableZKProof_of_mem_NP`
  (Amplification.lean:331-337) and projecting `ZKProof.generableZeroKnowledge`
  (ZeroKnowledge.lean:374-376). GENERABLE stamp; the aux conclusion is NOT
  drawn (premise split).
- Corridor side (toy grade only): `piTableToy` carries `CorridorZkShape`;
  `id` is refused. No transport between `CorridorZkShape` (window `Fin 16`,
  8 closed-form inverters) and upstream `Cslib.Crypto.OneWay` (`List Bool`,
  all uniform strict PPT inverters, negligible failure) is proved or refuted
  in this file — the corridor-lift direction is NAMED, priced separately,
  never identified (GJ-2 §7).

## NAMED GAPS (never claimed)

- No theorem here concludes `AuxiliaryInputZeroKnowledge` from a uniform or
  generable premise; `GenerableZeroKnowledge` -> `AuxiliaryInputZeroKnowledge`
  is neither proved nor refuted upstream-grade in this file.
- Goldreich Definition 4.3.8 incomparability: upstream-quoted in the room
  paper, NOT formalised here.
- No scalarization occurs: no bits/actions price is summed; predicates are
  kept separate per object.
- No P=NP / P!=NP claim. Route ceiling intact. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace UpstreamGenerableToy

/-! ### 0. Corridor ZK shape, reproduced (OwfAcceptSpec / ZkShapeSpec, Run 1528;
`GenerableBridgeToy` precedent) -/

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
predicate at this grade). PREMISE SIDE ONLY at toy grade: this is the
uniform-shaped premise slot, never a ZK conclusion at any grade. No transport
to upstream `Cslib.Crypto.OneWay` is stated or proved here. -/
@[reducible] def CorridorZkShape (f : W → W) : Prop := OneWayToyC f

/-- The genuine corridor candidate, reproduced from `OwfAcceptSpec.piTable`. -/
def piTableToy : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

theorem piTable_shape : CorridorZkShape piTableToy := by decide

theorem id_not_shape : ¬ CorridorZkShape id := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [candInvToy] at hx

/-! ### 1. Upstream correspondence at GENERABLE grade (actual definitions)

Both theorems below APPLY upstream theorems over the actual upstream
definitions; neither constructs a protocol from the corridor candidate.
Stamp: GENERABLE only (premise split named), never full ZK. -/

/-- **AUX -> GENERABLE (upstream, actual definitions):** applies
`Cslib.Crypto.AuxiliaryInputZeroKnowledge.generableZeroKnowledge`
(ZeroKnowledge.lean:252-255). GENERABLE stamp; the converse (generable ->
aux) is NOT claimed anywhere in this file. -/
theorem aux_imp_gen_upstream {α : Type} {enc : α ↪ List Bool}
    {prover : ℕ → α → List Bool → Cslib.Complexity.Prover Unit}
    {isWitness : α → List Bool → Bool}
    (h : Cslib.Crypto.AuxiliaryInputZeroKnowledge enc prover isWitness) :
    Cslib.Crypto.GenerableZeroKnowledge enc prover isWitness :=
  Cslib.Crypto.AuxiliaryInputZeroKnowledge.generableZeroKnowledge h

/-- **UNIFORM OneWay -> GENERABLE (upstream, actual definitions):** applies
the uniform builder
`Cslib.Crypto.OneWay.exists_generableZKProof_of_mem_NP`
(Amplification.lean:331-337) and projects the bundled generable property
`Cslib.Crypto.ZKProof.generableZeroKnowledge` (ZeroKnowledge.lean:374-376).
Premise: UNIFORM `OneWay f`. Conclusion: GENERABLE only. The nonuniform /
`GMW.AdvicePRG` premise that buys the aux conclusion is absent by
construction and is never supplied here. -/
theorem uniformOneWay_generable_upstream {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {f : List Bool → List Bool}
    (hf : Cslib.Crypto.OneWay f) (hA : A ∈ Cslib.Complexity.NP enc) :
    ∃ zk : Cslib.Crypto.ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
      Cslib.Crypto.GenerableZeroKnowledge enc zk.prover zk.isWitness := by
  obtain ⟨zk, _hzk⟩ := hf.exists_generableZKProof_of_mem_NP hA
  exact ⟨zk, zk.generableZeroKnowledge⟩

/-! ### 2. Capstone receipt (GENERABLE stamp; premises as stamped) -/

/-- **UPSTREAM-GENERABLE RECEIPT:** the corridor shape held/refused at toy
grade, joined in one statement with the two upstream-generable directions
over the ACTUAL upstream definitions. No aux conclusion from a uniform or
generable premise appears; no corridor-to-upstream transport is asserted. -/
theorem upstreamGenerableReceipt :
    CorridorZkShape piTableToy ∧ ¬ CorridorZkShape id ∧
    (∀ {α : Type} {enc : α ↪ List Bool}
      {prover : ℕ → α → List Bool → Cslib.Complexity.Prover Unit}
      {isWitness : α → List Bool → Bool},
      Cslib.Crypto.AuxiliaryInputZeroKnowledge enc prover isWitness →
      Cslib.Crypto.GenerableZeroKnowledge enc prover isWitness) ∧
    (∀ {α : Type} {enc : α ↪ List Bool} {A : Set α} {f : List Bool → List Bool},
      Cslib.Crypto.OneWay f → A ∈ Cslib.Complexity.NP enc →
      ∃ zk : Cslib.Crypto.ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
        Cslib.Crypto.GenerableZeroKnowledge enc zk.prover zk.isWitness) :=
  ⟨piTable_shape, id_not_shape,
   fun h => aux_imp_gen_upstream h,
   fun hf hA => uniformOneWay_generable_upstream hf hA⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration) -/

#print axioms piTable_shape
#print axioms id_not_shape
#print axioms aux_imp_gen_upstream
#print axioms uniformOneWay_generable_upstream
#print axioms upstreamGenerableReceipt

#check @upstreamGenerableReceipt

end UpstreamGenerableToy
