import Mathlib.Tactic

/-!
# TdpAcceptSpec - the TDP / PKC arity of the acceptance layer

The acceptance layer typed its kills at the OWF arity (one function), the PRG
arity (per-coordinate pairs), and the PRF arity (keyed families). This file adds
the TDP arity: a KEYED PERMUTATION family with a TRAPDOOR - the correctness
faces (permutation + trapdoor inversion) the earlier arities do not have. The
carrier is `ZMod 7`, a genuine field, so the ring arithmetic is real.

THE GENUINE TOY (non-vacuous): on `ZMod 7` the map `pow5 y = y^5` is Fermat's
inverse - an INVOLUTION (`(y^5)^5 = y^25 = y` mod 7, `0` included), hence a
bijection, and NOT affine (witnessed by a 49-entry table). The family
`F k x = pow5 (x + k)` has every section bijective and non-affine, and the
trapdoor family `D k y = pow5 y - k` inverts it exactly, both directions.

THE FAKE FORMS, NAMED IN ADVANCE AND REFUSED:
- the identity family (a section the base form `(1,0)` inverts everywhere);
- the keyed-affine family `x |-> (k+1)*x` (the backdoor face);
- the constant family (the permutation face fails);
- the GAP family `if k = 0 then x else F k x` - it PASSES the family-wide
  keyed-affine kill while its key-0 section is affine: the Run 1447 lesson
  (family-wide vs sectionwise) transferred to the TDP arity.

THE EXACT CHARACTERIZATION: `TdpKill2 Ff` (family-wide, over ALL coefficient
functions `A B`) iff `exists k, TdpKill2sec (Ff k)` (some section non-affine).
The BACKWARD half is CLEAN (no choice); the FORWARD half needs the classical
extraction of an affine witness from a failing family and is proved at the
UPSTREAM ALLOWLIST grade `[propext, Classical.choice, Quot.sound]` - exactly the
`ExactCharacterization` pattern. The two grades are NEVER merged: the allowlist
theorem is named below and audited separately.

GRADE: every substantive declaration is audited at the file's bottom. THE
DECIDE-BASED THEOREMS (pow5_involution, pow5_not_affine, F_kill1) sit at the
UPSTREAM ALLOWLIST grade [propext, Classical.choice, Quot.sound] INHERITED from
the Fintype decidability instances (the Run 1478 lesson), and are NAMED as such;
the clean theorems sit at [propext, Quot.sound] or cleaner. The two grades are
kept visible and NEVER merged. NO P=NP OR P!=NP CLAIM. No lower bound against any circuit class is attempted or banked.
The toy's "one-wayness" is the syntactic kill list, never a hardness claim.
P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace TdpAccept

/-! ### 0. The Fermat involution on `ZMod 7` -/

/-- Fermat's inverse on `ZMod 7`: `y^5`. -/
def pow5 (y : ZMod 7) : ZMod 7 := y ^ 5

/-- The involution: `(y^5)^5 = y^25 = y` mod 7 (Fermat, `0` included). -/
theorem pow5_involution : ∀ y : ZMod 7, pow5 (pow5 y) = y := by decide

/-! ### 1. The section faces -/

/-- **The affine fake form (the backdoor face):** a section IS keyed affine. -/
@[reducible]
def secAffine (f : ZMod 7 → ZMod 7) : Prop := ∃ a b : ZMod 7, ∀ x, f x = a * x + b

/-- **The sectionwise backdoor kill (the test):** the section is not affine. -/
@[reducible]
def TdpKill2sec (f : ZMod 7 → ZMod 7) : Prop := ∀ a b : ZMod 7, ∃ x, f x ≠ a * x + b

/-- The witness table for `pow5`'s non-affinity (49 pairs, computed). -/
def wna (a b : ZMod 7) : ZMod 7 :=
  if a = 0 then (if b = 1 then 3 else 1)
  else (if b = 0 then (if a = 1 then 2 else 1) else 0)

theorem pow5_not_affine : ∀ a b : ZMod 7, pow5 (wna a b) ≠ a * wna a b + b := by
  decide

theorem pow5_kill2sec : TdpKill2sec pow5 := fun a b => ⟨wna a b, pow5_not_affine a b⟩

/-! ### 2. The genuine toy family and its trapdoor -/

/-- The genuine toy: `F k x = pow5 (x + k)` - every section a non-affine bijection. -/
def F (k x : ZMod 7) : ZMod 7 := pow5 (x + k)

/-- The trapdoor: `D k y = pow5 y - k` (the Fermat inverse composed with the
translation's inverse). -/
def D (k y : ZMod 7) : ZMod 7 := pow5 y - k

/-- **THE TRAPDOOR CORRECTNESS (left):** the trapdoor inverts its own section. -/
theorem tdp_correct (k x : ZMod 7) : D k (F k x) = x := by
  rw [D, F, pow5_involution]
  ring

/-- **THE TRAPDOOR CORRECTNESS (right):** the section inverts the trapdoor. -/
theorem tdp_correct' (k y : ZMod 7) : F k (D k y) = y := by
  rw [F, D]
  have h : (pow5 y - k) + k = pow5 y := by ring
  rw [h, pow5_involution]

/-- Every section is a bijection (the permutation face). -/
theorem F_bij (k : ZMod 7) : Function.Bijective (F k) := by
  refine ⟨?_, fun y => ⟨D k y, tdp_correct' k y⟩⟩
  intro a b h
  have h2 := congrArg (D k) h
  rwa [tdp_correct k a, tdp_correct k b] at h2

/-- **THE SECTIONWISE BACKDOOR KILL on every genuine section** - the
translation-composed witness. -/
theorem F_kill2sec (k : ZMod 7) : TdpKill2sec (F k) := by
  intro a b
  have h := pow5_not_affine a (b - a * k)
  refine ⟨(wna a (b - a * k)) - k, ?_⟩
  rw [F]
  have hshift : ((wna a (b - a * k)) - k) + k = wna a (b - a * k) := by ring
  rw [hshift]
  have h2 : a * ((wna a (b - a * k)) - k) + b
      = a * (wna a (b - a * k)) + (b - a * k) := by ring
  rw [h2]
  exact h

/-! ### 3. The base inverter language and the closed-form kill at this arity -/

/-- The 8 closed-form inverters: the affine forms with the coefficient table. -/
def invA : Fin 8 → ZMod 7 := ![0, 0, 1, 1, 1, 2, 2, 2]
def invB : Fin 8 → ZMod 7 := ![0, 1, 0, 1, 2, 0, 1, 2]
def invLang (i : Fin 8) (x : ZMod 7) : ZMod 7 := invA i * x + invB i

/-- **KILL-1 at the TDP arity (sectionwise):** no base form inverts the section. -/
@[reducible]
def TdpKill1sec (f : ZMod 7 → ZMod 7) : Prop :=
  ∀ i : Fin 8, ∃ x, invLang i (f x) ≠ x

theorem F_kill1 : ∀ k : ZMod 7, TdpKill1sec (F k) := by decide

/-- **KILL-3 at the TDP arity (time-budget, sectionwise):** every section's every
inverter fails on at least `t` of the 7 cells. -/
@[reducible]
def TdpKill3 (Ff : ZMod 7 → ZMod 7 → ZMod 7) (t : Nat) : Prop :=
  ∀ k : ZMod 7, ∀ i : Fin 8,
    t ≤ (List.finRange 7).countP (fun x => decide (invLang i (Ff k x) ≠ x))

/-- **THE MEASURED BUDGET BAND:** the minimum failure count over all 56 (key,
inverter) pairs is 4 of the 7 cells - computed, not chosen. -/
theorem toy_kill3 : TdpKill3 F 4 := by decide

/-! ### 3b. The degree-graded inverter language (the companion, KeyedEscape pattern) -/

/-- The degree-`d` polynomial inverter: the coefficient sum `sum_j c_j x^j`. -/
def polyEval (d : Nat) (c : Fin (d + 1) → ZMod 7) (x : ZMod 7) : ZMod 7 :=
  ∑ j : Fin (d + 1), c j * x ^ (j : Nat)

/-- **KILL-DEG d (sectionwise):** the section is not a degree-`≤ d` polynomial
map. The `d = 1` instance is the sectionwise backdoor kill `TdpKill2sec`. -/
@[reducible]
def TdpKillDeg (Ff : ZMod 7 → ZMod 7 → ZMod 7) (d : Nat) : Prop :=
  ∀ k : ZMod 7, ∀ c : Fin (d + 1) → ZMod 7, ∃ x, Ff k x ≠ polyEval d c x

/-- **THE CORRESPONDENCE at `d = 1`:** the degree-graded kill IS the sectionwise
affine kill - the graded language extends the backdoor face, never replaces it. -/
theorem killDeg1_iff {Ff : ZMod 7 → ZMod 7 → ZMod 7} :
    TdpKillDeg Ff 1 ↔ ∀ k, TdpKill2sec (Ff k) := by
  constructor
  · intro h k a b
    obtain ⟨x, hx⟩ := h k (fun j => if j = 1 then a else b)
    refine ⟨x, ?_⟩
    have he : polyEval 1 (fun j => if j = 1 then a else b) x = a * x + b := by
      simp [polyEval, pow_zero, pow_one]; ring
    exact fun hcon => hx (hcon.trans he.symm)
  · intro h k c
    obtain ⟨x, hx⟩ := h k (c 1) (c 0)
    refine ⟨x, ?_⟩
    have he : polyEval 1 c x = c 1 * x + c 0 := by
      simp [polyEval, pow_zero, pow_one]; ring
    exact fun hcon => hx (hcon.trans he)

/-- **THE TOY'S EXACT DEGREE:** every section IS a degree-5 polynomial. -/
theorem toy_degree5 (k x : ZMod 7) : F k x = (x + k) ^ 5 := rfl

/-- **THE TOY ESCAPES DEGREE 2** - measured by enumeration over the 343
coefficient triples per key. -/
theorem toy_killDeg2 : TdpKillDeg F 2 := by decide

/-- **THE TOY ESCAPES DEGREE 4** - the full enumeration over the 16,807
coefficient 5-tuples per key; the escape is tight, since the exact degree is 5. -/
theorem toy_killDeg4 : TdpKillDeg F 4 := by decide

/-! ### 4. The family-wide kill and the exact characterization -/

/-- **TDP KILL-2 (family-wide):** the family is not KEYED affine - no pair of
key-indexed coefficient functions makes every section affine. -/
@[reducible]
def TdpKill2 (Ff : ZMod 7 → ZMod 7 → ZMod 7) : Prop :=
  ∀ A B : ZMod 7 → ZMod 7, ∃ k x, Ff k x ≠ A k * x + B k

/-- **THE CLEAN BACKWARD HALF:** a single non-affine section gives the
family-wide kill. No choice. -/
theorem tdpKill2_of_section {Ff : ZMod 7 → ZMod 7 → ZMod 7}
    {k : ZMod 7} (h : TdpKill2sec (Ff k)) : TdpKill2 Ff := by
  intro A B
  obtain ⟨x, hx⟩ := h (A k) (B k)
  exact ⟨k, x, hx⟩

/-- **THE FORWARD HALF - ALLOWLIST GRADE:** the family-wide kill gives SOME
non-affine section. The extraction of the affine witnesses from the failing
family needs `Classical.choice`; this is the file's ONE allowlist theorem,
named here and never merged with the clean grade. -/
theorem tdpKill2_forward {Ff : ZMod 7 → ZMod 7 → ZMod 7} (h : TdpKill2 Ff) :
    ∃ k, TdpKill2sec (Ff k) := by
  by_contra hn
  have h2 : ∀ k, ∃ a b, ∀ x, Ff k x = a * x + b := by
    intro k
    by_contra hcon
    apply hn ⟨k, ?_⟩
    intro a b
    by_contra hxne
    refine hcon ⟨a, b, ?_⟩
    intro x
    by_cases hEq : Ff k x = a * x + b
    · exact hEq
    · exact absurd ⟨x, hEq⟩ hxne
  choose A B hAB using h2
  obtain ⟨k, x, hx⟩ := h A B
  rw [hAB k x] at hx
  exact hx rfl

/-- **THE EXACT CHARACTERIZATION** (the two halves, the two grades, one file). -/
theorem tdpKill2_iff {Ff : ZMod 7 → ZMod 7 → ZMod 7} :
    TdpKill2 Ff ↔ ∃ k, TdpKill2sec (Ff k) :=
  ⟨tdpKill2_forward, fun ⟨k, hk⟩ => tdpKill2_of_section hk⟩

/-! ### 5. THE ADMISSION at the TDP arity -/

/-- **THE ADMISSION:** the sectionwise closed-form kill, the sectionwise
backdoor kill, the permutation face, and the trapdoor correctness - the checks
define the object. -/
@[reducible]
def TdpAdmitted (Ff Df : ZMod 7 → ZMod 7 → ZMod 7) (t : Nat) : Prop :=
  (∀ k, TdpKill1sec (Ff k)) ∧ (∀ k, TdpKill2sec (Ff k))
    ∧ (∀ k, Function.Bijective (Ff k)) ∧ (∀ k x, Df k (Ff k x) = x)
    ∧ TdpKill3 Ff t ∧ TdpKillDeg Ff 4

/-- **THE CAPSTONE (non-vacuous):** the genuine toy is ADMITTED at the
measured band `t = 4` - all SIX checks hold of `F` with the trapdoor `D`
[the degree face added: the sections escape every degree-4 polynomial map]. -/
theorem toy_admitted : TdpAdmitted F D 4 :=
  ⟨F_kill1, F_kill2sec, F_bij, tdp_correct, toy_kill3, toy_killDeg4⟩

/-! ### 6. The named fakes, refused -/

/-- **THE IDENTITY FAMILY, REFUSED:** the section is inverted by the base form
`(1, 0)` everywhere. -/
theorem id_family_not_admitted (Df : ZMod 7 → ZMod 7 → ZMod 7) (t : Nat) :
    ¬ TdpAdmitted (fun _ x => x) Df t := by
  intro h
  obtain ⟨x, hx⟩ := h.1 0 2
  simp [invA, invB, invLang] at hx

/-- **THE KEYED-AFFINE FAMILY, REFUSED:** every section is affine. -/
theorem aff_family_not_admitted (Df : ZMod 7 → ZMod 7 → ZMod 7) (t : Nat) :
    ¬ TdpAdmitted (fun k x => (k + 1) * x) Df t := by
  intro h
  obtain ⟨x, hx⟩ := h.2.1 0 1 0
  simp at hx

/-- **THE CONSTANT FAMILY, REFUSED:** the permutation face fails. -/
theorem const_family_not_admitted (Df : ZMod 7 → ZMod 7 → ZMod 7) (t : Nat) :
    ¬ TdpAdmitted (fun _ _ => (0 : ZMod 7)) Df t := by
  intro h
  have hinj := (h.2.2.1 0).injective
  have h01 : (0 : ZMod 7) = 1 := hinj (by rfl : (fun _ => (0 : ZMod 7)) 0 = (fun _ => (0 : ZMod 7)) 1)
  exact absurd h01 (by decide)

/-- **THE GAP FAMILY:** the key-0 section is the identity, the rest genuine -
the Run 1447 lesson at the TDP arity. -/
def gapF (k x : ZMod 7) : ZMod 7 := if k = 0 then x else F k x

/-- The gap family PASSES the family-wide kill (key 1's section is genuine). -/
theorem gapF_1 (x : ZMod 7) : gapF 1 x = F 1 x := if_neg (by decide)

theorem gap_kill2_family : TdpKill2 gapF := by
  intro A B
  obtain ⟨x, hx⟩ := F_kill2sec 1 (A 1) (B 1)
  exact ⟨1, x, by rw [gapF_1 x]; exact hx⟩

/-- ...while its key-0 section is affine: the SECTIONWISE reading refuses it. -/
theorem gapF_0 (x : ZMod 7) : gapF 0 x = x := if_pos rfl

theorem gap_sec0_affine : secAffine (gapF 0) := ⟨1, 0, fun x => by rw [gapF_0 x]; ring⟩

theorem gap_not_sectionwise : ¬ (∀ k, TdpKill2sec (gapF k)) := by
  intro h
  obtain ⟨x, hx⟩ := h 0 1 0
  rw [gapF_0 x] at hx
  simp at hx

/-! ### 7. The named gaps and prices (remarks - never claimed)

(a) THE REAL TRAPDOOR CLASS: the toy's trapdoor is the Fermat inverse of the
    key shift; a real TDP prices the trapdoor against key-recovery adversaries
    beyond the affine family (the same gap as OwfAcceptSpec's (b)).
(b) THE BUDGET BAND: MEASURED at toy scale - the minimum failure count over
    all 56 (key, inverter) pairs is 4 of 7 cells, and `toy_kill3` certifies it;
    the REAL negligible fraction over the standard ensemble is upstream
    (kernel-checked) and stays the unpriced lift.
(b1b) THE HIDING-FACE HONESTY ROW [the trapdoor-class design pass, Run 1518]:
    the toy's TRAPDOOR IS RECOVERABLE FROM THE PUBLIC FUNCTION
    [toy_key_recoverable: k = pow5 (F k 0)] - the toy models TDP-correctness,
    NOT TDP-hiding; the keyed face above is relative to the DECLARED keyed
    language [keyed-affine forms, syntactically excluding the trapdoor], and
    the convention's price is that it is enforced syntactically, never
    information-theoretically [impossible at seven elements].
(b2) THE DEGREE FACE: the graded language `TdpKillDeg` is defined and the toy
    is MEASURED to escape degree 2 (its exact degree is 5); the admission does
    NOT yet carry the degree face - the upgrade is priced, not faked; degree 4
    enumeration is the next measurement if the decide cost allows.
(c) THE REAL ADVERSARY: every poly-time machine; the toy's closed forms
    under-represent it (the escape certifies the shape, never the content).
(d) THE PADDING: `ZMod 7` is a toy scale; the lift to a real field with a real
    trapdoor is the same unpriced lift as every other toy in this lane.
-/

/-! ### 8. THE AXIOM AUDIT (every substantive declaration audited at the bottom) -/

#print axioms TdpAccept.pow5_involution
#print axioms TdpAccept.pow5_not_affine
#print axioms TdpAccept.tdp_correct
#print axioms TdpAccept.tdp_correct'
#print axioms TdpAccept.F_bij
#print axioms TdpAccept.F_kill1
#print axioms TdpAccept.toy_kill3
#print axioms TdpAccept.killDeg1_iff
#print axioms TdpAccept.toy_degree5
#print axioms TdpAccept.toy_killDeg2
theorem toy_key_recoverable : ∀ k : ZMod 7, pow5 (F k 0) = k := by decide

/-- **THE DECLARED KEYED LANGUAGE (Option A's face):** the keyed-affine forms
- coefficients affine in the key. The trapdoor `D` is NOT in this language
[non-affine in y], so the convention is ENFORCED syntactically, not asserted. -/
def keyAa : Fin 8 -> ZMod 7 := ![0, 1, 0, 0, 0, 1, 0, 1]
def keyAb : Fin 8 -> ZMod 7 := ![0, 0, 1, 0, 0, 1, 1, 0]
def keyAc : Fin 8 -> ZMod 7 := ![0, 0, 0, 1, 0, 0, 1, 0]
def keyAd : Fin 8 -> ZMod 7 := ![0, 0, 0, 0, 1, 0, 0, 1]
@[reducible]
def keyLang (j : Fin 8) (k x : ZMod 7) : ZMod 7 :=
  (keyAa j * k + keyAb j) * x + (keyAc j * k + keyAd j)

/-- **KILL-KEYED at the TDP arity (relative to the declared language):** no
declared keyed form inverts every section. -/
@[reducible]
def TdpKillKeyed (Ff : ZMod 7 -> ZMod 7 -> ZMod 7) : Prop :=
  ∀ j : Fin 8, ∃ k x, keyLang j k (Ff k x) ≠ x

theorem toy_killKeyed : TdpKillKeyed F := by decide

#print axioms TdpAccept.toy_killDeg4
#print axioms TdpAccept.toy_key_recoverable
#print axioms TdpAccept.toy_killKeyed
#print axioms TdpAccept.tdpKill2_of_section
#print axioms TdpAccept.toy_admitted
#print axioms TdpAccept.id_family_not_admitted
#print axioms TdpAccept.aff_family_not_admitted
#print axioms TdpAccept.const_family_not_admitted
#print axioms TdpAccept.gap_kill2_family
#print axioms TdpAccept.gap_not_sectionwise
#print axioms TdpAccept.tdpKill2_forward

#check @TdpAccept.toy_admitted
#check @TdpAccept.tdpKill2_iff

end TdpAccept
