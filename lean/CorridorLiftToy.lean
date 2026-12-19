import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification

/-!
# CorridorLiftToy — ROOM GK-3 corridor lift build (OneWayToyC -> upstream OneWay)

ONE SCOPED CLAIM (registration, ROOM GK-3; GK-2 Run 1759 §7 named next piece):
does corridor `OneWayToyC` (GenerableBridgeToy / UpstreamGenerableToy corridor
shape) map to the ACTUAL upstream `Cslib.Crypto.OneWay` under a named encoding
and a named lift? Outcomes named BEFORE the build: (a) lift proved at
generable grade, (b) lift refuted for the named lift, (c) lift not built.
This file lands (b) for the named lift below: corridor premise holds at toy
grade, the named lift is polynomial-time computable, and upstream `OneWay`
still fails for it, by an explicit PPT first-preimage inverter.

GRADE STRAIN (mandatory; never merged):
- GENERABLE != FULL auxiliary-input ZK. No ZK conclusion of any grade is
  drawn in this file. The upstream `OneWay` predicate is the uniform PREMISE
  of GK-2's generable builder (`OneWay.exists_generableZKProof_of_mem_NP`);
  refuting it for one named lift removes that builder's premise for that
  lift, nothing more (premise split Run 1610).
- Corridor shape (toy: `Fin 16`, 8 closed-form inverters, exact-recovery
  escape) != upstream `OneWay` (`List Bool`, all uniform strict PPT
  inverters, negligible ANY-preimage success over uniform `n`-bit inputs
  for every `n`). The mismatch is proved, not papered over (§1-§3 below).
- This refutation is scoped to the NAMED lift `liftPi`. It does not prove
  that every extension of `piTableToy` to `List Bool` fails `OneWay`;
  extensions differing off 4-bit words are a different named object and
  are NOT decided here (see NAMED GAPS).

## WHAT IS BUILT (exactly the theorems below)

- `lift_agrees`: the named lift agrees with the corridor candidate under
  the named encoding: `∀ k : Fin 16, liftPi (enc4 k) = enc4 (piTableToy k)`
  (by `decide`); `enc4` is injective (`enc4_injective`, by `decide`), so
  `liftPi` genuinely restricts to `piTableToy` on the encoded window.
- `liftPi_not_injective`: the lift is NOT injective on `List Bool`
  (witness data: `liftPi (enc4 1) = liftPi (enc4 3)`, since
  `piTableToy 1 = piTableToy 3 = 1`, but `enc4 1 ≠ enc4 3`). Upstream
  inversion accepts ANY preimage; corridor escape is exact recovery.
  This is one checked face of the mismatch.
- `liftPi_poly`, `liftInvPi_poly`: both the lift and the first-preimage
  table inverse are `ComputableInPolyTime … encBits encBits` over the
  ACTUAL upstream encodings, certified by upstream `fun_prop`. So the
  refutation is not vacuous: polynomial-time evaluation holds, security
  (the second `OneWay` field) is what fails.
- `liftInvPi_ppt`: the inverter `fun _ y => pure (liftInvPi y)` is
  `Cslib.Probability.IsPPT encBits`, via the upstream deterministic-to-PPT
  lift `ComputableInPolyTime.isPPT`.
- `hinv_rightInverse`: `∀ x, liftPi (liftInvPi (liftPi x)) = liftPi x`
  (the inverter always returns a preimage of the challenge).
- `lift_not_oneWay`: `¬ Cslib.Crypto.OneWay liftPi`, by applying the
  upstream refutation theorem `Cslib.Crypto.not_oneWay_of_inverse`
  (OneWay.lean:188-193) to the named lift and inverter above.
- `lift_implication_refuted`: `¬ (OneWayToyC piTableToy → OneWay liftPi)`.
  The corridor premise holds (`piTable_shape`), the upstream conclusion
  fails for the named lift. Outcome (b), corridor-lift-refuted, scoped
  to `liftPi` / `enc4` as named.

## NAMED GAPS (never claimed)

- Other lifts / extensions of `piTableToy` off 4-bit words: NOT PROVED,
  NOT REFUTED. A different extension could a priori satisfy `OneWay`
  only by being a genuine one-way function at large lengths, whose
  existence is not established anywhere in this file or its precedents.
- `Cslib.Crypto.OneWayOn` (declared-domain one-wayness, OneWay.lean:222):
  NOT decided here. The upstream bridge `OneWayOn.oneWay_of_injective`
  (OneWay.lean:288) requires injectivity, which `liftPi` fails
  (`liftPi_not_injective`); no `OneWayOn` statement is claimed.
- Generable ⇒ aux, full ZK bridge: EXCLUDED by construction. No protocol
  is built; no `GenerableZeroKnowledge` / `AuxiliaryInputZeroKnowledge`
  conclusion is drawn (grade strain, header above).
- No scalarization occurs: no bits/actions price is summed; predicates
  are kept separate per object.
- No P=NP / P!=NP claim. Route ceiling intact. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

open Turing.MultiTapeTM

namespace CorridorLiftToy

/-! ### 0. Corridor shape, reproduced (OwfAcceptSpec / ZkShapeSpec, Run 1528;
`GenerableBridgeToy` GJ-2 / `UpstreamGenerableToy` GK-2 precedent) -/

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

/-- The corridor one-way predicate at toy grade (reproduced shape):
exact-recovery escape against the 8 closed forms, on the 16-cell window. -/
@[reducible] def OneWayToyC (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInvToy i (f x) ≠ x

/-- THE CORRIDOR ZK SHAPE (ZkShapeSpec mating: the ZK shape IS the one-way
predicate at this grade). PREMISE SIDE ONLY at toy grade. -/
@[reducible] def CorridorZkShape (f : W → W) : Prop := OneWayToyC f

/-- The genuine corridor candidate, reproduced from `OwfAcceptSpec.piTable`. -/
def piTableToy : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

theorem piTable_shape : CorridorZkShape piTableToy := by decide

theorem id_not_shape : ¬ CorridorZkShape id := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [candInvToy] at hx

/-! ### 1. The named encoding and the named lift

`enc4` is the 4-bit MSB-first encoding of the corridor window. `liftPi`
is the canonical finite-table lift: on 4-bit words it is
`enc4 ∘ piTableToy ∘ decode`; off 4-bit words it is the identity. Both
clauses are part of the name: changing the off-window clause changes
the lift and is a different (undecided) object. -/

/-- The named 4-bit MSB-first encoding `Fin 16 ↪ List Bool` (written as a
plain function; injectivity and length are proved below). -/
def enc4 (k : Fin 16) : List Bool :=
  [k.val.testBit 3, k.val.testBit 2, k.val.testBit 1, k.val.testBit 0]

theorem enc4_length (k : Fin 16) : (enc4 k).length = 4 := rfl

theorem enc4_injective : Function.Injective enc4 := by decide

/-- THE NAMED LIFT of `piTableToy` to `List Bool → List Bool`: table
`enc4 (piTableToy ·)` on 4-bit words (table written out as nested
decidable equality tests, MSB-first patterns), identity elsewhere. -/
def liftPi : List Bool → List Bool := fun w =>
  if w.length = 4 then
    if w = [false, false, false, false] then [false, false, true, true]
    else if w = [false, false, false, true] then [false, false, false, true]
    else if w = [false, false, true, false] then [false, true, false, false]
    else if w = [false, false, true, true] then [false, false, false, true]
    else if w = [false, true, false, false] then [false, true, false, true]
    else if w = [false, true, false, true] then [true, false, false, true]
    else if w = [false, true, true, false] then [false, false, true, false]
    else if w = [false, true, true, true] then [false, true, true, false]
    else if w = [true, false, false, false] then [false, true, false, true]
    else if w = [true, false, false, true] then [false, false, true, true]
    else if w = [true, false, true, false] then [false, true, false, true]
    else if w = [true, false, true, true] then [true, false, false, false]
    else if w = [true, true, false, false] then [true, false, false, true]
    else if w = [true, true, false, true] then [false, true, true, true]
    else if w = [true, true, true, false] then [true, false, false, true]
    else if w = [true, true, true, true] then [false, false, true, true]
    else w
  else w

/-- **THE LIFT AGREES WITH THE CORRIDOR CANDIDATE** on the encoded window:
`liftPi (enc4 k) = enc4 (piTableToy k)` for all `k : Fin 16`, by `decide`.
With `enc4_injective`, `liftPi` restricts to `piTableToy` on `enc4 '' univ`. -/
theorem lift_agrees : ∀ k : Fin 16, liftPi (enc4 k) = enc4 (piTableToy k) := by
  decide

/-- **THE LIFT IS NOT INJECTIVE** (any-preimage vs exact-recovery face):
`liftPi (enc4 1) = liftPi (enc4 3)` because `piTableToy 1 = piTableToy 3 = 1`,
yet `enc4 1 ≠ enc4 3`. An upstream inverter answering `enc4 1` to the
challenge `liftPi (enc4 3)` WINS the upstream game (a preimage suffices)
while failing exact recovery of the sampled input `enc4 3`. -/
theorem liftPi_not_injective : ¬ Function.Injective liftPi := by
  intro h
  have heq : liftPi (enc4 1) = liftPi (enc4 3) := by decide
  exact (by decide : (1 : Fin 16) ≠ 3) (enc4_injective (h heq))

/-- The first-preimage table inverse of `piTableToy` (smallest preimage
index; `enc4 0` when the 4-bit value is outside the table image):
on 4-bit words the table lookup, identity elsewhere. -/
def liftInvPi : List Bool → List Bool := fun w =>
  if w.length = 4 then
    if w = [false, false, false, true] then [false, false, false, true]
    else if w = [false, false, true, false] then [false, true, true, false]
    else if w = [false, false, true, true] then [false, false, false, false]
    else if w = [false, true, false, false] then [false, false, true, false]
    else if w = [false, true, false, true] then [false, true, false, false]
    else if w = [false, true, true, false] then [false, true, true, true]
    else if w = [false, true, true, true] then [true, true, false, true]
    else if w = [true, false, false, false] then [true, false, true, true]
    else if w = [true, false, false, true] then [false, true, false, true]
    else [false, false, false, false]
  else w

lemma liftPi_ne {w : List Bool} (hw : w.length ≠ 4) : liftPi w = w := by
  simp [liftPi, hw]

lemma liftInvPi_ne {w : List Bool} (hw : w.length ≠ 4) : liftInvPi w = w := by
  simp [liftInvPi, hw]

/-! ### 2. Polynomial-time certificates over the ACTUAL upstream encodings
(upstream `fun_prop` calculus; these are the certificates that make the
refutation non-vacuous and the inverter a genuine upstream PPT inverter) -/

/-- **THE LIFT IS POLY-TIME**: `ComputableInPolyTime liftPi encBits encBits`
over the actual upstream `encBits`, by upstream `fun_prop` after unfolding
the named lift. Failure is therefore in the security field, not evaluation. -/
theorem liftPi_poly : ComputableInPolyTime liftPi encBits encBits := by
  unfold liftPi
  fun_prop

/-- **THE TABLE INVERSE IS POLY-TIME**: same certificate discipline. -/
theorem liftInvPi_poly : ComputableInPolyTime liftInvPi encBits encBits := by
  unfold liftInvPi
  fun_prop

/-- **THE INVERTER IS UPSTREAM PPT**: `IsPPT encBits (fun _ y => pure
(liftInvPi y))`, via the upstream lift `ComputableInPolyTime.isPPT`
(Parameter.lean:82-86 in the upstream tree). -/
theorem liftInvPi_ppt :
    Cslib.Probability.IsPPT encBits (fun _ y => pure (liftInvPi y)) :=
  liftInvPi_poly.isPPT

/-! ### 3. The checked mismatch: right inverse everywhere, `OneWay` fails -/

/-- **THE INVERTER ALWAYS RETURNS A PREIMAGE**: `liftPi (liftInvPi
(liftPi x)) = liftPi x` for every `x : List Bool`. Off 4-bit words both
maps are the identity; on 4-bit words this is the 16-case table check
(first-preimage choice). Note the upstream game accepts this answer at
every length `n`; the corridor predicate only ever asked about the
8 named closed forms at the single window length 4, exact recovery. -/
theorem hinv_rightInverse : ∀ x : List Bool,
    liftPi (liftInvPi (liftPi x)) = liftPi x := by
  intro x
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, x⟩⟩⟩⟩
  · simp [liftPi_ne, liftInvPi_ne]
  · simp [liftPi_ne, liftInvPi_ne]
  · simp [liftPi_ne, liftInvPi_ne]
  · simp [liftPi_ne, liftInvPi_ne]
  · by_cases hx : x = []
    · subst hx
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · have hlen : (a :: b :: c :: d :: x).length ≠ 4 := by
        simp [hx]
      simp [liftPi_ne hlen, liftInvPi_ne hlen]

/-- **CORRIDOR-LIFT-REFUTED (named lift)**: `¬ Cslib.Crypto.OneWay liftPi`
over the ACTUAL upstream definition (structure with `polyTime` +
`secure`, OneWay.lean:106-111), by applying the upstream theorem
`Cslib.Crypto.not_oneWay_of_inverse` (OneWay.lean:188-193) with witness
inverter `fun _ y => pure (liftInvPi y)`. GENERABLE-scope stamp only:
this removes the uniform-builder premise for `liftPi`; it does not
decide any ZK statement at any grade. -/
theorem lift_not_oneWay : ¬ Cslib.Crypto.OneWay liftPi :=
  Cslib.Crypto.not_oneWay_of_inverse liftPi (fun _ y => liftInvPi y)
    liftInvPi_ppt hinv_rightInverse

/-- **THE LIFT IMPLICATION FAILS**: corridor premise true, upstream
conclusion false, for the named encoding/lift pair. This is the formal
outcome-(b) statement `¬ (OneWayToyC piTableToy → OneWay liftPi)`. -/
theorem lift_implication_refuted :
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftPi) :=
  fun h => lift_not_oneWay (h piTable_shape)

/-! ### 4. Capstone receipt (outcome (b), scoped to the named lift) -/

/-- **CORRIDOR-LIFT RECEIPT:** corridor premise holds at toy grade; the
named encoding is injective and length-4; the named lift agrees with
`piTableToy` on the encoded window, is poly-time, is not injective, and
has a poly-time first-preimage right inverse on its image; upstream
`OneWay` fails for it; hence the corridor-to-upstream lift implication
fails for this named lift. No other lift, no `OneWayOn`, and no ZK
conclusion at any grade is asserted. -/
theorem corridorLiftReceipt :
    CorridorZkShape piTableToy ∧ ¬ CorridorZkShape id ∧
    Function.Injective enc4 ∧
    (∀ k : Fin 16, liftPi (enc4 k) = enc4 (piTableToy k)) ∧
    ComputableInPolyTime liftPi encBits encBits ∧
    ComputableInPolyTime liftInvPi encBits encBits ∧
    ¬ Function.Injective liftPi ∧
    (∀ x : List Bool, liftPi (liftInvPi (liftPi x)) = liftPi x) ∧
    ¬ Cslib.Crypto.OneWay liftPi ∧
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftPi) :=
  ⟨piTable_shape, id_not_shape, enc4_injective, lift_agrees,
   liftPi_poly, liftInvPi_poly, liftPi_not_injective, hinv_rightInverse,
   lift_not_oneWay, lift_implication_refuted⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration) -/

#print axioms piTable_shape
#print axioms id_not_shape
#print axioms enc4_length
#print axioms enc4_injective
#print axioms lift_agrees
#print axioms liftPi_not_injective
#print axioms liftPi_ne
#print axioms liftInvPi_ne
#print axioms liftPi_poly
#print axioms liftInvPi_poly
#print axioms liftInvPi_ppt
#print axioms hinv_rightInverse
#print axioms lift_not_oneWay
#print axioms lift_implication_refuted
#print axioms corridorLiftReceipt

#check @corridorLiftReceipt

end CorridorLiftToy
