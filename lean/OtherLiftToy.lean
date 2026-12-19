import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification

/-!
# OtherLiftToy — ROOM GM-2 other-lift classification + OneWayOn companion

ONE SCOPED BUILD (registration, ROOM GM-2; GK-3 Run 1761 §7 named next piece):
classify, per object and never averaged, the GK-3 named gaps.

NAMED CLAUSE FAMILIES (fixed BEFORE the build; lifts agreeing with the
banked GK-3 lift `liftPi` on 4-bit words):

- `liftPi` — identity off-window. BANKED GK-3 CONTROL: cited, NOT
  re-claimed as new here. Its definitions / poly / right-inverse steps
  are reproduced below only as the shared window clause and as the
  sub-steps the `OneWayOn` companion needs; no new `OneWay` verdict
  for identity is asserted in this file (GK-3 `lift_not_oneWay`,
  OLEAN `82759EC7E2A11BE0`, is the banked receipt).
- `liftConst` — constant off-window: table on 4-bit words, `[]` elsewhere.
- `liftNeg` — negation off-window: table on 4-bit words, bitwise
  negation (`List.map (fun b => !b)`) elsewhere.

For each non-identity family this file defines the lift and an explicit
right-inverse/table inverter, certifies both poly-time over the ACTUAL
upstream `encBits` (upstream `fun_prop`), certifies the inverter PPT,
and REFUTES upstream `OneWay` for that named lift by the upstream
route `Cslib.Crypto.not_oneWay_of_inverse` (OneWay.lean:188-193).

COMPANION OBJECT (own grade, never merged with `OneWay`):
`Cslib.Crypto.OneWayOn liftPi validLen` with the actual upstream
signature `validLen : ℕ → List Bool → Bool`,
`validLen n w := decide (w.length = n)` (OneWay.lean:222). This file
REFUTES it at its own grade (the same table inverter wins the
on-domain game at every length). The injective bridge
`OneWayOn.oneWay_of_injective` (OneWay.lean:288-294) is unavailable
(`liftPi_not_injective`, checked below) and decides nothing here;
no `OneWay` conclusion is drawn from the `OneWayOn` verdict, and
no `OneWayOn` conclusion is drawn from any `OneWay` verdict.

GRADE STRAIN (mandatory; never merged):
- Generable scope only: no ZK conclusion of any grade is drawn or
  denied. The upstream `OneWay` predicate is the uniform PREMISE of
  GK-2's generable builder; refuting it for named lifts removes that
  premise for those named lifts, nothing more.
- Named families != all lifts. Unnamed lifts/extensions remain
  NOT PROVED / NOT REFUTED, never ABSENT.
- No scalarization occurs. No P=NP / P!=NP claim. Route ceiling.
  The kernel is the arbiter. 0 `sorryAx` target.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

open Turing.MultiTapeTM
open scoped NNReal

namespace OtherLiftToy

/-! ### 0. Corridor shape, reproduced (standalone discipline: copied from
the GK-3 pattern in CorridorLiftToy.lean; no toy file is imported) -/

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

/-- The corridor ZK shape at toy grade (ZkShapeSpec mating). -/
@[reducible] def CorridorZkShape (f : W → W) : Prop := OneWayToyC f

/-- The genuine corridor candidate, reproduced from
`OwfAcceptSpec.piTable` / GK-3. -/
def piTableToy : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

theorem piTable_shape : CorridorZkShape piTableToy := by decide

theorem id_not_shape : ¬ CorridorZkShape id := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [candInvToy] at hx

/-! ### 1. The named encoding (shared by every family) -/

/-- The named 4-bit MSB-first encoding `Fin 16 → List Bool`. -/
def enc4 (k : Fin 16) : List Bool :=
  [k.val.testBit 3, k.val.testBit 2, k.val.testBit 1, k.val.testBit 0]

theorem enc4_length (k : Fin 16) : (enc4 k).length = 4 := rfl

theorem enc4_injective : Function.Injective enc4 := by decide

/-! ### 2. The three named lifts (shared 4-bit table clause;
only the off-window clause differs) -/

/-- CONTROL LIFT (banked GK-3 `liftPi`, reproduced as shared clause):
table on 4-bit words (`enc4 ∘ piTableToy ∘ decode`, as nested
decidable equality tests, MSB-first), identity off-window. -/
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

/-- CONSTANT-OFF LIFT (named family): same 4-bit table clause as
`liftPi`, but off-window (length ≠ 4) it maps every word to `[]`. -/
def liftConst : List Bool → List Bool := fun w =>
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
  else []

/-- NEGATION-OFF LIFT (named family): same 4-bit table clause as
`liftPi`, but off-window it is bitwise negation
`w.map (fun b => !b)`. -/
def liftNeg : List Bool → List Bool := fun w =>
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
  else w.map (fun b => !b)

/-- Every named lift agrees with the corridor candidate on the window
(control clause, reproduced for the companion; agreement by `decide`). -/
theorem liftPi_agrees : ∀ k : Fin 16, liftPi (enc4 k) = enc4 (piTableToy k) := by
  decide

/-- CONSTANT family agrees with the corridor candidate on the window. -/
theorem liftConst_agrees :
    ∀ k : Fin 16, liftConst (enc4 k) = enc4 (piTableToy k) := by
  decide

/-- NEGATION family agrees with the corridor candidate on the window. -/
theorem liftNeg_agrees :
    ∀ k : Fin 16, liftNeg (enc4 k) = enc4 (piTableToy k) := by
  decide

/-- The control lift is not injective (witnesses `enc4 1`, `enc4 3`):
the upstream injective bridge is therefore unavailable for it. -/
theorem liftPi_not_injective : ¬ Function.Injective liftPi := by
  intro h
  have heq : liftPi (enc4 1) = liftPi (enc4 3) := by decide
  exact (by decide : (1 : Fin 16) ≠ 3) (enc4_injective (h heq))

/-- The shared table lift is not injective either (same window
witnesses; every family shares the 4-bit clause). -/
theorem liftConst_not_injective : ¬ Function.Injective liftConst := by
  intro h
  have heq : liftConst (enc4 1) = liftConst (enc4 3) := by decide
  exact (by decide : (1 : Fin 16) ≠ 3) (enc4_injective (h heq))

/-- The negation lift is not injective either (same window witnesses). -/
theorem liftNeg_not_injective : ¬ Function.Injective liftNeg := by
  intro h
  have heq : liftNeg (enc4 1) = liftNeg (enc4 3) := by decide
  exact (by decide : (1 : Fin 16) ≠ 3) (enc4_injective (h heq))

/-! ### 3. Explicit right-inverse/table inverters per family -/

/-- First-preimage table inverse (control clause, reproduced):
smallest preimage index on 4-bit words (`enc4 0` off-image),
identity off-window. -/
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

/-- CONSTANT-family inverter: same first-preimage table on 4-bit
words, but off-window it answers `[]` (a preimage of the constant
off-window value `[]`, since `liftConst [] = []`). -/
def invConst : List Bool → List Bool := fun w =>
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
  else []

/-- NEGATION-family inverter: same first-preimage table on 4-bit
words, but off-window it is bitwise negation again (negation is an
involution, so it inverts the off-window negation clause). -/
def invNeg : List Bool → List Bool := fun w =>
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
  else w.map (fun b => !b)

lemma liftPi_ne {w : List Bool} (hw : w.length ≠ 4) : liftPi w = w := by
  simp [liftPi, hw]

lemma liftConst_ne {w : List Bool} (hw : w.length ≠ 4) : liftConst w = [] := by
  simp [liftConst, hw]

lemma liftNeg_ne {w : List Bool} (hw : w.length ≠ 4) :
    liftNeg w = w.map (fun b => !b) := by
  simp [liftNeg, hw]

lemma liftInvPi_ne {w : List Bool} (hw : w.length ≠ 4) : liftInvPi w = w := by
  simp [liftInvPi, hw]

lemma invConst_ne {w : List Bool} (hw : w.length ≠ 4) : invConst w = [] := by
  simp [invConst, hw]

lemma invNeg_ne {w : List Bool} (hw : w.length ≠ 4) :
    invNeg w = w.map (fun b => !b) := by
  simp [invNeg, hw]

/-- Bitwise negation (as `List.map (fun b => !b)`) is an involution. -/
theorem neg_involutive : ∀ w : List Bool,
    (w.map (fun b => !b)).map (fun b => !b) = w := by
  intro w
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-! ### 4. Polynomial-time certificates over the ACTUAL upstream
encodings (upstream `fun_prop`; nested-`if` presentation as in GK-3) -/

theorem liftPi_poly : ComputableInPolyTime liftPi encBits encBits := by
  unfold liftPi
  fun_prop

/-- CONSTANT lift is poly-time over actual upstream `encBits`. -/
theorem liftConst_poly : ComputableInPolyTime liftConst encBits encBits := by
  unfold liftConst
  fun_prop

/-- NEGATION lift is poly-time over actual upstream `encBits`
(table `if`s plus the upstream-certified `List.map` negation). -/
theorem liftNeg_poly : ComputableInPolyTime liftNeg encBits encBits := by
  unfold liftNeg
  fun_prop

theorem liftInvPi_poly : ComputableInPolyTime liftInvPi encBits encBits := by
  unfold liftInvPi
  fun_prop

/-- CONSTANT inverter is poly-time over actual upstream `encBits`. -/
theorem invConst_poly : ComputableInPolyTime invConst encBits encBits := by
  unfold invConst
  fun_prop

/-- NEGATION inverter is poly-time over actual upstream `encBits`. -/
theorem invNeg_poly : ComputableInPolyTime invNeg encBits encBits := by
  unfold invNeg
  fun_prop

theorem liftInvPi_ppt :
    Cslib.Probability.IsPPT encBits (fun _ y => pure (liftInvPi y)) :=
  liftInvPi_poly.isPPT

/-- CONSTANT inverter is upstream PPT (deterministic-to-PPT lift). -/
theorem invConst_ppt :
    Cslib.Probability.IsPPT encBits (fun _ y => pure (invConst y)) :=
  invConst_poly.isPPT

/-- NEGATION inverter is upstream PPT (deterministic-to-PPT lift). -/
theorem invNeg_ppt :
    Cslib.Probability.IsPPT encBits (fun _ y => pure (invNeg y)) :=
  invNeg_poly.isPPT

/-! ### 5. Right inverses everywhere, `OneWay` fails per family -/

/-- Control right inverse (reproduced GK-3 step; needed for the
`OneWayOn` companion's preimage fact — no new identity `OneWay`
verdict is claimed from it here). -/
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

/-- CONSTANT inverter always returns a preimage, at every length:
on 4-bit words the 16-case first-preimage table; off-window
`liftConst x = []`, `invConst [] = []`, `liftConst [] = []`. -/
theorem hinvConst_rightInverse : ∀ x : List Bool,
    liftConst (invConst (liftConst x)) = liftConst x := by
  intro x
  by_cases hlen : x.length = 4
  · rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, x⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · simp only [List.length_cons] at hlen
      omega
  · rw [liftConst_ne hlen, invConst_ne (by decide),
      liftConst_ne (by decide)]

/-- NEGATION inverter always returns a preimage, at every length:
on 4-bit words the 16-case first-preimage table; off-window
negation is an involution (`neg_involutive`). -/
theorem hinvNeg_rightInverse : ∀ x : List Bool,
    liftNeg (invNeg (liftNeg x)) = liftNeg x := by
  intro x
  by_cases hlen : x.length = 4
  · rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, x⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · simp only [List.length_cons] at hlen
      omega
  · have hlen2 : (x.map (fun b => !b)).length ≠ 4 := by
      simp [hlen]
    rw [liftNeg_ne hlen, invNeg_ne hlen2, neg_involutive, liftNeg_ne hlen]

/-- CONSTANT family REFUTED: `¬ Cslib.Crypto.OneWay liftConst` over
the ACTUAL upstream definition, by upstream
`Cslib.Crypto.not_oneWay_of_inverse` (OneWay.lean:188-193) with
witness inverter `fun _ y => pure (invConst y)`. Generable-scope
stamp only; named-family scope (`liftConst`) in the statement. -/
theorem liftConst_not_oneWay : ¬ Cslib.Crypto.OneWay liftConst :=
  Cslib.Crypto.not_oneWay_of_inverse liftConst (fun _ y => invConst y)
    invConst_ppt hinvConst_rightInverse

/-- NEGATION family REFUTED: `¬ Cslib.Crypto.OneWay liftNeg` over
the ACTUAL upstream definition, by upstream
`Cslib.Crypto.not_oneWay_of_inverse` (OneWay.lean:188-193) with
witness inverter `fun _ y => pure (invNeg y)`. Generable-scope
stamp only; named-family scope (`liftNeg`) in the statement. -/
theorem liftNeg_not_oneWay : ¬ Cslib.Crypto.OneWay liftNeg :=
  Cslib.Crypto.not_oneWay_of_inverse liftNeg (fun _ y => invNeg y)
    invNeg_ppt hinvNeg_rightInverse

/-- CONSTANT lift implication fails: corridor premise true at toy
grade, upstream conclusion false for the named constant lift. -/
theorem liftConst_implication_refuted :
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftConst) :=
  fun h => liftConst_not_oneWay (h piTable_shape)

/-- NEGATION lift implication fails: corridor premise true at toy
grade, upstream conclusion false for the named negation lift. -/
theorem liftNeg_implication_refuted :
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftNeg) :=
  fun h => liftNeg_not_oneWay (h piTable_shape)

/-! ### 6. Companion object: `OneWayOn liftPi` at its OWN grade
(actual upstream signature: `valid : ℕ → List Bool → Bool`,
OneWay.lean:222; `validLen n w := decide (w.length = n)`) -/

/-- The declared-domain predicate for the companion object, matching
the upstream form `valid n w = decide (w.length = n)`
(OneWay.lean:34-36, 202-205, 216-221). -/
def validLen (n : ℕ) (w : List Bool) : Bool := decide (w.length = n)

/-- The control table maps 4-bit words to 4-bit words. -/
theorem liftPi_length_four {y : List Bool} (hy : y.length = 4) :
    (liftPi y).length = 4 := by
  rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, y⟩⟩⟩⟩⟩
  · simp at hy
  · simp at hy
  · simp at hy
  · simp at hy
  · cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · simp only [List.length_cons] at hy
    omega

/-- The control table inverter maps 4-bit words to 4-bit words. -/
theorem liftInvPi_length_four {y : List Bool} (hy : y.length = 4) :
    (liftInvPi y).length = 4 := by
  rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, y⟩⟩⟩⟩⟩
  · simp at hy
  · simp at hy
  · simp at hy
  · simp at hy
  · cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · simp only [List.length_cons] at hy
    omega

/-- The companion inverter's answer always lies in the declared
domain at the sampled length: length 4 when `n = 4` (table clause),
the sampled word itself when `n ≠ 4` (identity off-window). -/
theorem liftInvPi_candidate_length {n : ℕ} {x : List Bool}
    (hx : x.length = n) : (liftInvPi (liftPi x)).length = n := by
  by_cases hn : n = 4
  · subst hn
    exact liftInvPi_length_four (liftPi_length_four hx)
  · have hxne : x.length ≠ 4 := by rw [hx]; exact hn
    rw [liftPi_ne hxne, liftInvPi_ne hxne]
    exact hx

/-- The companion inverter wins the on-domain game with probability
1 at every length: the eval of `inversionGameOn liftPi validLen`
with this inverter is constantly `PMF.pure true` (the answer is a
valid-length preimage of the challenge, at `n = 4` by the table
clause and at `n ≠ 4` by the identity clause). -/
theorem eval_liftPi_inversionGameOn_validLen (n : ℕ) :
    Cslib.ProbComp.eval (Cslib.Crypto.inversionGameOn liftPi validLen
      (fun _ y => pure (liftInvPi y)) n) = PMF.pure true := by
  simp only [Cslib.Crypto.inversionGameOn, Cslib.ProbComp.eval_bind,
    Cslib.ProbComp.eval_pure, Cslib.BitString.eval_sampleList]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure true) fun x hx => ?_).trans (PMF.bind_const _ _)
  have hxlen : x.length = n :=
    Cslib.BitString.length_of_mem_support_uniformList hx
  have hcandlen : (liftInvPi (liftPi x)).length = n :=
    liftInvPi_candidate_length hxlen
  have hpre : liftPi (liftInvPi (liftPi x)) = liftPi x :=
    hinv_rightInverse x
  simp [validLen, hcandlen, hpre]

/-- COMPANION REFUTED AT ITS OWN GRADE: `¬ OneWayOn liftPi validLen`
over the ACTUAL upstream definition (OneWay.lean:222-229), by the
constant-success route shaped like upstream
`not_oneWay_of_le_succProbability` (OneWay.lean:181-185) applied
through `OneWayOn.negligible` (OneWay.lean:233-237): the exhibited
PPT inverter's on-domain success probability is 1 at every `n`,
which is not negligible. This verdict is about `OneWayOn` only;
the injective bridge (`OneWayOn.oneWay_of_injective`) is
unavailable (`liftPi_not_injective`) and no `OneWay` verdict is
drawn from it in either direction. -/
theorem liftPi_not_oneWayOn_validLen :
    ¬ Cslib.Crypto.OneWayOn liftPi validLen := by
  intro h
  have hnegl := h.negligible (fun _ y => pure (liftInvPi y)) liftInvPi_ppt
  have hle : ∀ n, (1 : ℝ≥0) ≤ Cslib.Crypto.Game.succProbability
      (Cslib.ProbComp.eval (Cslib.Crypto.inversionGameOn liftPi validLen
        (fun _ y => pure (liftInvPi y)) n)) := by
    intro n
    have h1 : Cslib.Crypto.Game.succProbability
        (Cslib.ProbComp.eval (Cslib.Crypto.inversionGameOn liftPi validLen
          (fun _ y => pure (liftInvPi y)) n)) = 1 := by
      rw [Cslib.Crypto.Game.succProbability,
        eval_liftPi_inversionGameOn_validLen n, PMF.pure_apply_self,
        ENNReal.toNNReal_one]
    rw [h1]
  exact Cslib.Crypto.not_negligible_const one_ne_zero
    (Cslib.Crypto.negligible_of_le hnegl hle)

/-! ### 7. Capstone receipt (per-object stamps; no grade merge
behind the conjunction; identity `OneWay` verdict NOT re-claimed) -/

/-- **OTHER-LIFT RECEIPT:** corridor premise holds at toy grade; the
named encoding is injective and length-4; each named family agrees
with `piTableToy` on the encoded window and is poly-time with a
poly-time PPT right-inverse inverter; upstream `OneWay` fails for
the constant and negation families (`liftPi`/identity `OneWay`
verdict banked GK-3, cited not re-stated); and the companion
`OneWayOn liftPi validLen` fails at its own grade. No other lift,
no all-lifts closure, and no ZK conclusion at any grade asserted. -/
theorem otherLiftReceipt :
    CorridorZkShape piTableToy ∧ ¬ CorridorZkShape id ∧
    Function.Injective enc4 ∧
    (∀ k : Fin 16, liftPi (enc4 k) = enc4 (piTableToy k)) ∧
    (∀ k : Fin 16, liftConst (enc4 k) = enc4 (piTableToy k)) ∧
    (∀ k : Fin 16, liftNeg (enc4 k) = enc4 (piTableToy k)) ∧
    ComputableInPolyTime liftConst encBits encBits ∧
    ComputableInPolyTime invConst encBits encBits ∧
    ComputableInPolyTime liftNeg encBits encBits ∧
    ComputableInPolyTime invNeg encBits encBits ∧
    ¬ Function.Injective liftPi ∧
    (∀ x : List Bool, liftConst (invConst (liftConst x)) = liftConst x) ∧
    (∀ x : List Bool, liftNeg (invNeg (liftNeg x)) = liftNeg x) ∧
    ¬ Cslib.Crypto.OneWay liftConst ∧
    ¬ Cslib.Crypto.OneWay liftNeg ∧
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftConst) ∧
    ¬ (OneWayToyC piTableToy → Cslib.Crypto.OneWay liftNeg) ∧
    ¬ Cslib.Crypto.OneWayOn liftPi validLen :=
  ⟨piTable_shape, id_not_shape, enc4_injective, liftPi_agrees,
   liftConst_agrees, liftNeg_agrees, liftConst_poly, invConst_poly,
   liftNeg_poly, invNeg_poly, liftPi_not_injective,
   hinvConst_rightInverse, hinvNeg_rightInverse, liftConst_not_oneWay,
   liftNeg_not_oneWay, liftConst_implication_refuted,
   liftNeg_implication_refuted, liftPi_not_oneWayOn_validLen⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration) -/

#print axioms piTable_shape
#print axioms id_not_shape
#print axioms enc4_length
#print axioms enc4_injective
#print axioms liftPi_agrees
#print axioms liftConst_agrees
#print axioms liftNeg_agrees
#print axioms liftPi_not_injective
#print axioms liftConst_not_injective
#print axioms liftNeg_not_injective
#print axioms liftPi_ne
#print axioms liftConst_ne
#print axioms liftNeg_ne
#print axioms liftInvPi_ne
#print axioms invConst_ne
#print axioms invNeg_ne
#print axioms neg_involutive
#print axioms liftPi_poly
#print axioms liftConst_poly
#print axioms liftNeg_poly
#print axioms liftInvPi_poly
#print axioms invConst_poly
#print axioms invNeg_poly
#print axioms liftInvPi_ppt
#print axioms invConst_ppt
#print axioms invNeg_ppt
#print axioms hinv_rightInverse
#print axioms hinvConst_rightInverse
#print axioms hinvNeg_rightInverse
#print axioms liftConst_not_oneWay
#print axioms liftNeg_not_oneWay
#print axioms liftConst_implication_refuted
#print axioms liftNeg_implication_refuted
#print axioms liftPi_length_four
#print axioms liftInvPi_length_four
#print axioms liftInvPi_candidate_length
#print axioms eval_liftPi_inversionGameOn_validLen
#print axioms liftPi_not_oneWayOn_validLen
#print axioms otherLiftReceipt

#check @otherLiftReceipt

end OtherLiftToy
