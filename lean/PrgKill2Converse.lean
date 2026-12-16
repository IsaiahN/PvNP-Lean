import Mathlib.Tactic
import ArityAcceptSpec

/-!
# PrgKill2Converse - IS THE SECTIONWISE CONDITION FOR THE PRG BACKDOOR KILL NECESSARY?

THE ONE QUESTION (the PRG-arity dual of `PrfKill2Converse`'s): at PRG arity a
candidate is a pair map `g : W -> W x W` and an inverter is a PER-COORDINATE
pair `prgInv (i, j)` (`ArityAcceptSpec`). The backdoor kill is
`PrgKill2 g = forall a1 b1 a2 b2, exists x, g x != (a1*x+b1, a2*x+b2)` - the
candidate is not a COORDINATEWISE affine pair. The SECTIONWISE condition is the
PRG dual of `forall k, Kill2 (F k)`: EACH coordinate section of the pair passes
the base backdoor kill (`PairSectionwise g = Kill2 g.1 and Kill2 g.2`). The
question: does `PrgKill2 g` IMPLY `PairSectionwise g`?

THE DECISION: **NOT NECESSARY - REFUTED**, the same verdict as the PRF side and
for the same structural reason. `SectionwiseNecessary` is FALSE
(`sectionwise_not_necessary`), witnessed at `W = Fin 16` by the pair
`gapPair x = (x, x * x)`: its SECOND coordinate squares (non-affine,
`square_kill2`), so `PrgKill2` passes (`gapPair_prgKill2`), while its FIRST
coordinate is the identity, which IS affine - that section FAILS the base kill
(`id_not_kill2`, hence `gapPair_not_sectionwise`).

THE STRUCTURE: the sufficient direction - ONE escaping coordinate already
forces the pair kill - is proved (`prgKill2_of_coords`), and the sectionwise
condition is its special case (`prgKill2_of_sections`). The readable content is
that the pair kill is EXISTENTIAL over the coordinate, while the sectionwise
condition is UNIVERSAL (a conjunction) - the product structure plays exactly the
key's role on the PRF side. **The product structure does NOT change the answer:**
the converse is refuted here just as it is for the keyed kill.

THE PRICE (Section 4(b) - the same price as the PRF side): the exact
characterization `PrgKill2 g <-> Kill2 g.1 or Kill2 g.2` needs the classical
extraction of an affine witness from a failing coordinate (`not forall` to
`exists`), so it is PRICED, never claimed - this file's own theorems stay at
[propext, Quot.sound] or cleaner.

FALSIFIER DISCIPLINE: the named gap was a fake form (a pair passing the backdoor
kill with an affine section); it is exhibited, and the kill's shape
(disjunctive over the coordinates) is the finding. No P = NP or P != NP claim
anywhere. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace PrgKill2Converse

/-- The toy domain, definitionally the spec's `W`. -/
abbrev W := Fin 16

/-! ### 0. THE QUESTION, STATED PRECISELY

A pair inverter `prgInv (i, j)` is a PAIR of base inverters; its two SECTIONS are
the coordinate inverters `candInv i` (first) and `candInv j` (second). For the
backdoor kill the inverter is an affine pair `(a1*x+b1, a2*x+b2)` whose sections
are the two affine forms. The sectionwise condition asks each section to pass the
base kill on its own. -/

/-- **THE SECTIONWISE CONDITION (PRG arity):** both coordinate sections of the
pair candidate pass the base backdoor kill - the pair's `PrfKill2`-analogue of
`forall k, Kill2 (F k)`, with the two coordinate sections playing the keys'
role. -/
def PairSectionwise (g : W → W × W) : Prop :=
  OwfAccept.Kill2 (fun x => (g x).1) ∧ OwfAccept.Kill2 (fun x => (g x).2)

/-- **THE NAMED GAP:** the sectionwise condition is NECESSARY for the PRG
backdoor kill iff every pair passing `PrgKill2` has EVERY coordinate section
passing the base kill. This is the exact converse of `prgKill2_of_sections`. -/
def SectionwiseNecessary : Prop :=
  ∀ g : W → W × W, ArityAccept.PrgKill2 g → PairSectionwise g

/-! ### 1. THE POSITIVE HALF: ONE ESCAPING COORDINATE ALREADY SUFFICES -/

/-- **ONE COORDINATE SUFFICES:** a single non-affine coordinate forces the pair
kill - if every coordinatewise affine pair matched `g`, that affine form would
match the escaping coordinate. The `PrfKill2Converse` analogue is
`prfKill2_of_exists_section`. -/
theorem prgKill2_of_coords {g : W → W × W}
    (h : OwfAccept.Kill2 (fun x => (g x).1) ∨ OwfAccept.Kill2 (fun x => (g x).2)) :
    ArityAccept.PrgKill2 g := by
  rcases h with h1 | h2
  · intro a1 b1 a2 b2
    obtain ⟨x, hx⟩ := h1 a1 b1
    exact ⟨x, fun heq => hx (congrArg Prod.fst heq)⟩
  · intro a1 b1 a2 b2
    obtain ⟨x, hx⟩ := h2 a2 b2
    exact ⟨x, fun heq => hx (congrArg Prod.snd heq)⟩

/-- The sectionwise condition is the special case: both coordinates non-affine
gives, in particular, one. This is the PRG dual of `prfKill2_of_sections`. -/
theorem prgKill2_of_sections {g : W → W × W} (h : PairSectionwise g) :
    ArityAccept.PrgKill2 g :=
  prgKill2_of_coords (Or.inl h.1)

/-- **THE SECOND-COORDINATE LIFT** (the missing dual of `ArityAcceptSpec`'s
`prgKill2_of_fst`): a non-affine SECOND coordinate refuses every coordinatewise
affine pair. -/
theorem prgKill2_of_snd {f c : W → W} (hc : OwfAccept.Kill2 c) :
    ArityAccept.PrgKill2 (fun x => (f x, c x)) := by
  intro a1 b1 a2 b2
  obtain ⟨x, hx⟩ := hc a2 b2
  exact ⟨x, fun heq => hx (congrArg Prod.snd heq)⟩

/-! ### 2. THE COUNTEREXAMPLE: A PASSING PAIR WITH AN AFFINE SECTION -/

/-- **THE GAP PAIR:** first coordinate the identity (affine), second coordinate
squaring (non-affine) - the pair form of `PrfKill2Converse`'s `gapFamily`. -/
@[reducible] def gapPair : W → W × W := fun x => (x, x * x)

/-- Squaring is NOT affine: no `a, b` match `x * x` on all 16 cells. -/
theorem square_kill2 : OwfAccept.Kill2 (fun x : W => x * x) := by decide

/-- The identity IS affine (`a = 1`, `b = 0`): the first section FAILS the base
kill. -/
theorem id_not_kill2 : ¬ OwfAccept.Kill2 (fun x : W => x) := by
  intro h
  obtain ⟨x, hx⟩ := h 1 0
  exact hx (by simp)

/-- The gap pair PASSES the PRG backdoor kill: its second coordinate squares,
so no coordinatewise affine pair matches everywhere. -/
theorem gapPair_prgKill2 : ArityAccept.PrgKill2 gapPair := by
  intro a1 b1 a2 b2
  obtain ⟨x, hx⟩ := square_kill2 a2 b2
  exact ⟨x, fun heq => hx (congrArg Prod.snd heq)⟩

/-- The gap pair FAILS the sectionwise condition: its first coordinate is the
identity, which is affine. -/
theorem gapPair_not_sectionwise : ¬ PairSectionwise gapPair := by
  intro h
  exact id_not_kill2 h.1

/-- **THE CONVERSE IS REFUTED:** `SectionwiseNecessary` is FALSE - the gap pair
passes the PRG backdoor kill while its first section is affine. The sectionwise
condition is SUFFICIENT ONLY, never necessary - the PRG dual of
`PrfKill2Converse.sectionwise_not_necessary`. -/
theorem sectionwise_not_necessary : ¬ SectionwiseNecessary := by
  intro h
  exact gapPair_not_sectionwise (h gapPair gapPair_prgKill2)

/-- The refutation bundled with its witness: a passing pair whose section set is
not all-passing. -/
theorem prgKill2_not_sectionwise :
    ∃ g : W → W × W, ArityAccept.PrgKill2 g ∧ ¬ PairSectionwise g :=
  ⟨gapPair, gapPair_prgKill2, gapPair_not_sectionwise⟩

/-! ### 3. THE NAMED PRICES (remarks - never claimed)

(a) THE ANSWER IS THE PRF SIDE'S: the pair kill is existential over the
    coordinate, the sectionwise condition universal (a conjunction) - so the
    converse fails, exactly as `PrfKill2`'s does. The product structure does not
    change the verdict; the second coordinate plays the key's role.
(b) THE PRICE IS THE PRF SIDE'S TOO: the exact characterization
    `PrgKill2 g <-> Kill2 g.1 or Kill2 g.2` needs the classical extraction of an
    affine witness from a failing coordinate (`not forall a b, exists x, ...` to
    `exists a b, forall x, ...`), so it carries `Classical.choice` and is priced,
    never claimed - as `PrfKill2Converse` priced its exact form. What IS proved:
    the sufficient direction (`prgKill2_of_coords`) and the refutation above.
(c) THE REAL ADVERSARY: every poly-time machine - the toy's 64 pair forms
    UNDER-represent it; the kernel-checked real form is upstream
    (`PaperLib.Computability.IsAverageCaseOneWay`-grade vocabulary).
(d) THE REAL BACKDOOR CLASS: key-recovery adversaries beyond coordinatewise
    affine; the toy's affine pair is the shape's stand-in.
(e) THE TWO GRADES: this file imports `ArityAcceptSpec`, an ALLOWLIST-GRADE
    dependency. Its own theorems are finite arguments over `Fin 16` and stay
    [propext, Quot.sound] or cleaner. Never merged.
No theorem here claims P = NP, P != NP, or that any one-way function, PRG or
PRF exists. The filters remain filters. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: finite arguments over `Fin 16` - [propext, Quot.sound] or
cleaner; 0 sorryAx; 0 Classical.choice. The record banks whatever the audit
returns, per theorem. -/

#print axioms prgKill2_of_coords
#print axioms prgKill2_of_sections
#print axioms prgKill2_of_snd
#print axioms square_kill2
#print axioms id_not_kill2
#print axioms gapPair_prgKill2
#print axioms gapPair_not_sectionwise
#print axioms sectionwise_not_necessary
#print axioms prgKill2_not_sectionwise

#check @PairSectionwise
#check @SectionwiseNecessary
#check @gapPair
#check @ArityAccept.PrgKill2
#check @OwfAccept.Kill2

end PrgKill2Converse
