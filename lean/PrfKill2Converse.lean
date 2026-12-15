import Mathlib.Tactic
import ArityAcceptSpec

/-!
# PrfKill2Converse - IS THE SECTIONWISE CONDITION FOR THE KEYED BACKDOOR KILL NECESSARY?

THE ONE QUESTION (the named gap of `ArityAcceptSpec`, its Section 4(b)):
`PrfKill2 F` quantifies over arbitrary coefficient functions `A B : W -> W`
[the keyed inverter's affine form], so it is NOT brute-force decidable;
admission was proved only through the sectionwise SUFFICIENT condition
`prfKill2_of_sections`. Does the keyed kill IMPLY the sectionwise condition -
`PrfKill2 F -> forall k, Kill2 (F k)` - or is the sectionwise reading only
sufficient?

THE DECISION: **NOT NECESSARY - REFUTED.** `SectionwiseNecessary` is FALSE
(`sectionwise_not_necessary`), with an explicit witness at the toy scale
`W = Fin 16`: the gap family `k |-> (if k = 0 then id else x |-> x * x)`
PASSES `PrfKill2` (`gapFamily_prfKill2`) while its key-`0` section is the
identity, which IS affine - so that section FAILS `Kill2`
(`gapFamily_zero_not_kill2`). The key-`1` section (squaring) is non-affine
(`gapFamily_one_kill2`), and that single escaping section is what forces the
keyed kill.

THE POSITIVE HALF: one non-affine section already suffices
(`prfKill2_of_exists_section`), which strictly sharpens the banked
sectionwise condition `prfKill2_of_sections` (`prfKill2_of_sections'` proves
the banked form is the special case "every section escapes"). The reason the
converse fails is structural: `PrfKill2` is EXISTENTIAL in the key
(`exists k x, ...`), while the sectionwise condition is UNIVERSAL
(`forall k, ...`).

THE PRICE (Section 3): the exact characterization is
`PrfKill2 F <-> exists k, Kill2 (F k)`. The `<-` direction is PROVED here;
the `->` direction needs the classical extraction of coefficients from
`forall k, not Kill2 (F k)` (`not forall a b, ...` to `exists a b, forall x,
...`), so it carries `Classical.choice` and is PRICED, never claimed - this
file's own theorems stay at [propext, Quot.sound] or cleaner.

FALSIFIER DISCIPLINE: this is the corridor's own rule applied - the named gap
was a fake form (a family passing the keyed kill with an affine section); it
is exhibited, and the kill's exact shape (existential in the key) is the
finding. No P = NP or P != NP claim anywhere. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace PrfKill2Converse

/-- The toy domain, definitionally the spec's `W`. -/
abbrev W := Fin 16

/-! ### 0. THE QUESTION, STATED PRECISELY -/

/-- **THE NAMED GAP:** the sectionwise condition is NECESSARY for `PrfKill2`
iff every keyed family passing the keyed backdoor kill has EVERY section
passing the base backdoor kill. This is the exact converse of
`ArityAccept.prfKill2_of_sections`. -/
def SectionwiseNecessary : Prop :=
  ∀ F : W → W → W, ArityAccept.PrfKill2 F → ∀ k : W, OwfAccept.Kill2 (F k)

/-! ### 1. THE POSITIVE HALF: ONE NON-AFFINE SECTION ALREADY SUFFICES -/

/-- **ONE SECTION SUFFICES:** if a SINGLE section escapes the affine language,
the keyed kill passes - no key-indexed affine family can match the family at
that key. This is strictly weaker than the sectionwise condition and is the
sharp sufficient form. -/
theorem prfKill2_of_exists_section {F : W → W → W}
    (h : ∃ k : W, OwfAccept.Kill2 (F k)) : ArityAccept.PrfKill2 F := by
  obtain ⟨k, hk⟩ := h
  intro A B
  obtain ⟨x, hx⟩ := hk (A k) (B k)
  exact ⟨k, x, hx⟩

/-- The banked sectionwise condition is the special case: all sections
non-affine gives, in particular, one. -/
theorem prfKill2_of_sections' {F : W → W → W}
    (h : ∀ k : W, OwfAccept.Kill2 (F k)) : ArityAccept.PrfKill2 F :=
  prfKill2_of_exists_section ⟨0, h 0⟩

/-! ### 2. THE COUNTEREXAMPLE: A PASSING FAMILY WITH AN AFFINE SECTION -/

/-- **THE GAP FAMILY:** key `0` is the identity section (affine), every other
key squares (non-affine). -/
@[reducible] def gapFamily : W → W → W := fun k x => if k = 0 then x else x * x

/-- The key-`0` section IS affine (`a = 1`, `b = 0`): the sectionwise
condition FAILS at `k = 0`. -/
theorem gapFamily_zero_not_kill2 : ¬ OwfAccept.Kill2 (gapFamily 0) := by
  intro h
  obtain ⟨x, hx⟩ := h 1 0
  exact hx (by simp [gapFamily])

/-- The key-`1` section (squaring) is NOT affine: no `a, b` match `x * x` on
all 16 cells (it already fails at `x = 0, 1, 2`). -/
theorem gapFamily_one_kill2 : OwfAccept.Kill2 (gapFamily 1) := by decide

/-- The gap family PASSES the keyed backdoor kill: its key-`1` section is
non-affine, so no key-indexed affine family matches everywhere. -/
theorem gapFamily_prfKill2 : ArityAccept.PrfKill2 gapFamily :=
  prfKill2_of_exists_section ⟨1, gapFamily_one_kill2⟩

/-- **THE CONVERSE IS REFUTED:** `SectionwiseNecessary` is FALSE - the gap
family passes `PrfKill2` while its key-`0` section is affine. The sectionwise
condition is SUFFICIENT ONLY, never necessary. -/
theorem sectionwise_not_necessary : ¬ SectionwiseNecessary := by
  intro h
  exact gapFamily_zero_not_kill2 (h gapFamily gapFamily_prfKill2 0)

/-- The refutation bundled with its witness: a passing family whose section
set is not all-passing. -/
theorem prfKill2_not_sectionwise :
    ∃ F : W → W → W, ArityAccept.PrfKill2 F ∧ ¬ ∀ k : W, OwfAccept.Kill2 (F k) :=
  ⟨gapFamily, gapFamily_prfKill2, fun h => gapFamily_zero_not_kill2 (h 0)⟩

/-! ### 3. THE EXACT FORM OF THE KILL (remark - priced, never claimed)

The witness above pins the exact reading: `PrfKill2 F` holds exactly when
SOME section escapes, `PrfKill2 F <-> exists k, Kill2 (F k)`. The `<-`
direction is `prfKill2_of_exists_section` [PROVED]. The `->` direction needs
the classical extraction of coefficients from `forall k, not Kill2 (F k)`
(`not forall a b, ...` to `exists a b, forall x, ...`), so it carries
`Classical.choice` and is PRICED here, not claimed - the corridor keeps its
own theorems at [propext, Quot.sound] or cleaner. What the refutation
settles: the sectionwise condition is a SUFFICIENT condition
(`prfKill2_of_sections`), and its converse fails because `PrfKill2` is
EXISTENTIAL in the key, not universal.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: finite arguments over `Fin 16` - [propext, Quot.sound] or
cleaner; 0 sorryAx; 0 Classical.choice. The record banks whatever the audit
returns, per theorem. -/

#print axioms prfKill2_of_exists_section
#print axioms prfKill2_of_sections'
#print axioms gapFamily_zero_not_kill2
#print axioms gapFamily_one_kill2
#print axioms gapFamily_prfKill2
#print axioms sectionwise_not_necessary
#print axioms prfKill2_not_sectionwise

#check @SectionwiseNecessary
#check @gapFamily
#check @ArityAccept.PrfKill2
#check @OwfAccept.Kill2

end PrfKill2Converse
