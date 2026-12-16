import Mathlib.Tactic
import ArityAcceptSpec

/-!
# ExactCharacterization - THE EXACT FORMS OF THE KEYED AND PAIR BACKDOOR KILLS
(the `->` directions priced by `ArityAcceptSpec` Section 4(b), now PROVED)

THE ONE QUESTION: `ArityAcceptSpec` (its Section 4(b), and the two converse
files) PRICED the exact readings of the two backdoor kills -
`PrfKill2 F <-> exists k, Kill2 (F k)` at PRF arity and
`PrgKill2 g <-> Kill2 g.1 or Kill2 g.2` at PRG arity - because their `->`
directions need the CLASSICAL extraction of an affine witness from a failing
key/coordinate. `PrfKill2Converse` and `PrgKill2Converse` refuted the
sectionwise converses and left exactly these `->` directions priced, never
claimed. This file PAYS the price: BOTH exact characterizations are PROVED.

THE TWO-GRADE DECLARATION (the corridor's own rule, carried):

- **THIS FILE IS AT THE UPSTREAM ALLOWLIST GRADE
  `[propext, Classical.choice, Quot.sound]`.** It proves the `->` directions by
  classical extraction, so its headline theorems carry `Classical.choice`.
  THIS GRADE IS NEVER MERGED INTO THE CORRIDOR'S CLEAN GRADE: no theorem here
  is claimed as a clean theorem, and the allowlist grade is declared, not
  inherited silently.

- The `<-` directions are the corridor's own CLEAN theorems (finite arguments
  over `Fin 16`): they are RE-STATED here - `prfKill2_of_exists_section` and
  `prgKill2_of_coord` - and audited SEPARATELY at `[propext, Quot.sound]` or
  cleaner, so the two grades are visibly separated in one file. The exact
  characterizations are then PROVED WITH those clean halves as one side.

- EVERY theorem that uses `Classical.choice` is NAMED (Section 2 and the
  tier list below) and audited at the bottom:
  `affine_of_not_kill2`, `exists_section_of_prfKill2`,
  `prfKill2_iff_exists_section`, `coord_of_prgKill2`, `prgKill2_iff_coord`.

THE EXTRACTION (the price, now paid): a map FAILING the base backdoor kill IS
affine - `not (forall a b, exists x, f x != a*x+b)` classically simplifies to
`exists a b, forall x, f x = a*x+b` - and the coefficient functions are then
CHOSEN key-by-key (`Classical.choose`). The chosen family refutes the keyed
kill, so a family passing the keyed kill has one escaping section; dually a
pair passing the PRG kill has one escaping coordinate.

FALSIFIER DISCIPLINE: an exact iff is the strongest form a kill's reading can
take - it can be refuted by a single family passing one side and failing the
other, and none exists by the proofs below. No P = NP or P != NP claim
anywhere. The kills remain filters. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace ExactCharacterization

/-- The toy domain, definitionally the spec's `W`. -/
abbrev W := Fin 16

/-! ### 1. THE CLEAN HALF - THE `<-` DIRECTIONS, RE-STATED AT THE CLEAN GRADE

These are the corridor's own grade: finite arguments, no classical extraction.
They are re-stated here so the exact characterizations below have their clean
side explicitly separated from the allowlist side. -/

/-- **THE KEYED HALF, CLEAN** (the `<-` direction of the exact form): one
escaping section already forces the keyed kill - no key-indexed affine family
can match the family at that key. Re-stated from
`PrfKill2Converse.prfKill2_of_exists_section`; stays at [propext, Quot.sound]
or cleaner. -/
theorem prfKill2_of_exists_section {F : W → W → W}
    (h : ∃ k : W, OwfAccept.Kill2 (F k)) : ArityAccept.PrfKill2 F := by
  obtain ⟨k, hk⟩ := h
  intro A B
  obtain ⟨x, hx⟩ := hk (A k) (B k)
  exact ⟨k, x, hx⟩

/-- **THE PAIR HALF, CLEAN** (the `<-` direction of the exact form): one
escaping coordinate already forces the pair kill. Re-stated from
`PrgKill2Converse.prgKill2_of_coords`; stays at [propext, Quot.sound] or
cleaner. -/
theorem prgKill2_of_coord {g : W → W × W}
    (h : OwfAccept.Kill2 (fun x => (g x).1) ∨ OwfAccept.Kill2 (fun x => (g x).2)) :
    ArityAccept.PrgKill2 g := by
  rcases h with h1 | h2
  · intro a1 b1 a2 b2
    obtain ⟨x, hx⟩ := h1 a1 b1
    exact ⟨x, fun heq => hx (congrArg Prod.fst heq)⟩
  · intro a1 b1 a2 b2
    obtain ⟨x, hx⟩ := h2 a2 b2
    exact ⟨x, fun heq => hx (congrArg Prod.snd heq)⟩

/-! ### 2. THE CLASSICAL EXTRACTION - THE PRICE, PAID [ALLOWLIST GRADE]

The single classical step both `->` directions share: from the FAILURE of the
base backdoor kill, extract the affine coefficients. This is exactly the step
`PrfKill2Converse` and `PrgKill2Converse` priced and declined to claim. -/

/-- **THE EXTRACTION** [ALLOWLIST: `Classical.choice`]: a map failing the base
backdoor kill is affine - the coefficients are extracted from the negated kill
(`not forall` to `exists`, classically, then `not not`). -/
theorem affine_of_not_kill2 {f : W → W} (h : ¬ OwfAccept.Kill2 f) :
    ∃ a b : W, ∀ x : W, f x = a * x + b := by
  by_contra hne
  apply h
  intro a b
  by_contra hall
  exact hne ⟨a, b, fun x => by_contra fun hx => hall ⟨x, hx⟩⟩

/-! ### 3. THE KEYED BACKDOOR KILL, EXACTLY [ALLOWLIST GRADE]

`PrfKill2 F <-> exists k, Kill2 (F k)` - the kill is EXISTENTIAL in the key
exactly, not merely sufficiently. -/

/-- **THE KEYED CONVERSE, CLASSICALLY** [ALLOWLIST: `Classical.choice`]: a
family passing the keyed kill has an escaping section. By contradiction: if
every section were affine, choosing coefficients key-by-key would give a
key-indexed affine family matching everywhere. -/
theorem exists_section_of_prfKill2 {F : W → W → W} (h : ArityAccept.PrfKill2 F) :
    ∃ k : W, OwfAccept.Kill2 (F k) := by
  by_contra hne
  have hk : ∀ k : W, ∃ a b : W, ∀ x : W, F k x = a * x + b :=
    fun k => affine_of_not_kill2 (fun hk => hne ⟨k, hk⟩)
  choose A B hAB using hk
  obtain ⟨k, x, hx⟩ := h A B
  exact hx (hAB k x)

/-- **THE EXACT CHARACTERIZATION (keyed)** [ALLOWLIST: `Classical.choice` via
the `->` direction]: `PrfKill2 F` holds EXACTLY when some section escapes the
base language. The `<-` direction is the clean
`prfKill2_of_exists_section`; only the `->` direction is allowlist. -/
theorem prfKill2_iff_exists_section (F : W → W → W) :
    ArityAccept.PrfKill2 F ↔ ∃ k : W, OwfAccept.Kill2 (F k) :=
  ⟨exists_section_of_prfKill2, prfKill2_of_exists_section⟩

/-! ### 4. THE PAIR BACKDOOR KILL, EXACTLY [ALLOWLIST GRADE]

`PrgKill2 g <-> Kill2 g.1 or Kill2 g.2` - the kill is DISJUNCTIVE over the
coordinates exactly. -/

/-- **THE PAIR CONVERSE, CLASSICALLY** [ALLOWLIST: `Classical.choice`]: a pair
passing the PRG kill has an escaping coordinate. By contradiction: if both
coordinates were affine, the extracted coefficients would form a
coordinatewise affine pair matching `g` everywhere. -/
theorem coord_of_prgKill2 {g : W → W × W} (h : ArityAccept.PrgKill2 g) :
    OwfAccept.Kill2 (fun x => (g x).1) ∨ OwfAccept.Kill2 (fun x => (g x).2) := by
  by_contra hc
  have hc1 : ¬ OwfAccept.Kill2 (fun x => (g x).1) := fun hh => hc (Or.inl hh)
  have hc2 : ¬ OwfAccept.Kill2 (fun x => (g x).2) := fun hh => hc (Or.inr hh)
  obtain ⟨a1, b1, h1⟩ := affine_of_not_kill2 hc1
  obtain ⟨a2, b2, h2⟩ := affine_of_not_kill2 hc2
  obtain ⟨x, hx⟩ := h a1 b1 a2 b2
  exact hx (Prod.ext (h1 x) (h2 x))

/-- **THE EXACT CHARACTERIZATION (pair)** [ALLOWLIST: `Classical.choice` via
the `->` direction]: `PrgKill2 g` holds EXACTLY when a coordinate section
escapes. The `<-` direction is the clean `prgKill2_of_coord`; only the `->`
direction is allowlist. -/
theorem prgKill2_iff_coord (g : W → W × W) :
    ArityAccept.PrgKill2 g ↔
      OwfAccept.Kill2 (fun x => (g x).1) ∨ OwfAccept.Kill2 (fun x => (g x).2) :=
  ⟨coord_of_prgKill2, prgKill2_of_coord⟩

/-! ### 5. THE GRADE LEDGER (declared, never merged)

CLEAN [propext, Quot.sound] or cleaner - the corridor's own grade:
  * `prfKill2_of_exists_section`  (the keyed `<-`)
  * `prgKill2_of_coord`           (the pair `<-`)

ALLOWLIST [propext, Classical.choice, Quot.sound] - declared, named, audited:
  * `affine_of_not_kill2`         (the extraction)
  * `exists_section_of_prfKill2`  (the keyed `->`)
  * `prfKill2_iff_exists_section` (the keyed exact form)
  * `coord_of_prgKill2`           (the pair `->`)
  * `prgKill2_iff_coord`          (the pair exact form)

The allowlist theorems are ALLOWLIST because of `Classical.choice` alone; no
theorem here uses `sorryAx` and none uses an axiom outside the allowlist. The
two grades live in one file only to be seen apart - they are never merged.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited, SPLIT BY GRADE)

THE EXPECTATION:
- CLEAN: `prfKill2_of_exists_section`, `prgKill2_of_coord` -
  [propext, Quot.sound] or cleaner.
- ALLOWLIST: `affine_of_not_kill2`, `exists_section_of_prfKill2`,
  `prfKill2_iff_exists_section`, `coord_of_prgKill2`, `prgKill2_iff_coord` -
  [propext, Classical.choice, Quot.sound].
- 0 sorryAx everywhere. The record banks whatever the audit returns, per
  theorem. -/

-- CLEAN: the `<-` directions (the corridor's own grade)
#print axioms prfKill2_of_exists_section
#print axioms prgKill2_of_coord

-- ALLOWLIST: the classical extraction and the exact characterizations
#print axioms affine_of_not_kill2
#print axioms exists_section_of_prfKill2
#print axioms prfKill2_iff_exists_section
#print axioms coord_of_prgKill2
#print axioms prgKill2_iff_coord

#check @ArityAccept.PrfKill2
#check @ArityAccept.PrgKill2
#check @OwfAccept.Kill2

end ExactCharacterization
