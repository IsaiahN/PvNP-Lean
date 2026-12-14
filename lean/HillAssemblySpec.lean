import Mathlib.Tactic
import PaperLib.Computability.Complexity.Negligible
import PaperLib.Computability.Complexity.HardcoreLemma
import PaperLib.Computability.Complexity.ComputationalIndistinguishability
import PaperLib.Computability.Complexity.PseudorandomFunction
import PaperLib.Computability.Complexity.StatisticalDifference
import PaperLib.Computability.Complexity.OneWayFunctions.Basic

/-!
# HillAssemblySpec - THE HILL ASSEMBLY: THE FORWARD-CHAIN FACE OWF -> PRG,
ASSEMBLED OVER THE VERIFIED UPSTREAM CLOSURE
(the cryptomania default lane; the forward-chain assembly of CryptoChainSpec's
H-OWF2PRG link, now stated as an ASSEMBLY over kernel-checked upstream pieces)

THE ONE QUESTION: CAN THE HILL LINK'S CERTIFIABLE FACE BE ASSEMBLED AT THE
CORRIDOR'S STANDARD - the pseudoentropy-generator iteration (OWF -> PRG) and
the GGM tree (PRG -> PRF) stated as EXPLICIT crossings, each crossing's
hypothesis list inhabited at toy scale, the correspondence face to the
upstream predicates stated definitionally, the two genuinely missing atoms
NAMED AND PRICED as hypotheses (never faked), and the whole spec non-vacuous
at toy scale?

WHAT THIS FILE IS (the one-way rule, carried): this is an ASSEMBLY over a
VERIFIED UPSTREAM CLOSURE, not a from-scratch build. The pinned upstream
PaperLib (materialized at lean/.lake/packages/FormalPapers, the lakefile's
requires set) carries the HILL pieces kernel-checked:

- `PaperLib.Computability.Complexity.Negligible` / `ComputationalIndistinguishability`:
  `Computability.IsNegligible` (the inverse-polynomial bound), the closure
  laws (`IsNegligible.add`, `IsNegligible.zero`, `IsNegligible.mul_isPolyBounded`),
  `Computability.ComputationallyIndistinguishable` and its `refl/symm/trans`,
  `Computability.statisticalDistance`, `distinguishingAdvantage`.
- `PaperLib.Computability.Complexity.HardcoreLemma`: `PaperLib.Complexity.IsDenseMeasure`,
  `PaperLib.Complexity.isDenseMeasure_uniform`, `PaperLib.Complexity.IsDenseMeasure.sum_ge`
  (the GLM bit's dense-measure core).
- `PaperLib.Computability.Complexity.PseudorandomFunction`: `Computability.IsSecurePRF`,
  `Computability.IsPRFIndistinguishableWith`, `Computability.PseudorandomFunctionHypothesis`.
- `PaperLib.Computability.Complexity.StatisticalDifference`:
  `PaperLib.Computability.Complexity.statisticalDistance_eq_dist`,
  `PaperLib.Computability.Complexity.dist_iid_sandwich`,
  `PaperLib.Computability.Complexity.one_sub_exp_le_dist_iid`.
- `PaperLib.Computability.Complexity.OneWayFunctions.Basic`:
  `PaperLib.Computability.IsAverageCaseOneWay`.

Those theorems are CONSUMED as data, at the upstream's grade (the verified
upstream allowlist is exactly [propext, Classical.choice, Quot.sound], 0
sorryAx). The corridor's OWN new theorems (the correspondence face, the toy
instances, the capstone) are pure definitional/finite arguments and must stay
[propext, Quot.sound] or cleaner. The grades are NEVER merged: a consumption
theorem that inherits the upstream's Classical.choice is reported with that
delta named; the local toy theorems are reported separately.

THE TWO MISSING ATOMS (KNOWN GAPS - STATED AS HYPOTHESES AND PRICED, NEVER
FAKED):

(a) THE PSEUDOENTROPY-GENERATOR ITERATION (OWF -> PRG, HILL). The HILL
    construction builds a next-block pseudoentropy generator from a one-way
    function (the hardcore-predicate machinery, the leftover length lemma),
    then ITERATES it to a genuine PRG (the pseudoentropy-to-pseudorandomness
    step, the entropy accumulation). The upstream closure carries the
    hardcore bit's dense-measure core - the GLM piece - but NOT the iteration.
    This file states the crossing `HillCrossing : OWFExists -> PRGExists` and
    PRICES it; it does not prove it.
(b) THE GGM TREE (PRG -> PRF, GGM). The tree construction: rec stretching
    along the key path, the hybrid argument over the leaves (each internal
    node's children computationally indistinguishable from uniform, the
    hybrids chained by transitivity, the total advantage a finite sum of
    negligible gaps). The upstream closure carries the PRF SECURITY PREDICATE
    (`IsSecurePRF`) and the indistinguishability/negligibility laws the hybrid
    argument consumes - but NOT the tree. This file states
    `GgmCrossing : PRGExists -> PRFExists` and PRICES it.

WHAT IS PROVED HERE (the composition shapes provable at the consumption
grade, each by CONSUMING upstream, never re-deriving):
- the correspondence face: each spec predicate is DEFINITIONALLY the upstream
  predicate (Iff.rfl), bundled as `CorrespondenceFace`;
- the hybrid-argument telescope for negligibility: a finite list of negligible
  hybrid gaps sums to a negligible gap (upstream `IsNegligible.add`/`.zero`);
- the indistinguishability chain: a three-link hybrid chain closes by upstream
  `.trans`;
- the direct-product statistical-distance upper bound (upstream
  `dist_iid_sandwich`), the amplification shape GGM's hybrids use;
- the dense-measure total-mass lower bound at the uniform measure (upstream
  `isDenseMeasure_uniform` + `IsDenseMeasure.sum_ge`), the GLM bit's shape;
- the statistical-distance bridge `statisticalDistance = dist` (upstream
  `statisticalDistance_eq_dist`).

WHAT IS NOT PROVED (named, priced, never claimed): the two atoms above. No
theorem here or downstream claims that a one-way function, a PRG or a PRF
exists; no P = NP and no P != NP claim of any kind.

FALSIFIER DISCIPLINE: each atom carries its pre-registered refuter (HILL: a
candidate stretch construction whose toy image test fails - refused at the
toy grade, a banked negative; GGM: a keyed family whose separation face fails
at a toy cell - a banked negative). A link that fails is a banked negative.

THE HONEST SCOPE: every hypothesis, instance, gap and price is a FILTER on
the receipts, never a claim about SAT, circuits, or the world. The two-grade
discipline holds: the formal grade (a FIXED family with PROVEN average-case
inversion hardness) stays formally open; the manufactured grade is the
acceptance layer's object (OwfAcceptSpec/MatingSpec). Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

open Cslib.Probability.PMF

namespace HillAssembly

/-! ### 0. THE CORRESPONDENCE FACE (the spec's predicates vs the upstream ones)

Each spec predicate below is DEFINITIONALLY the upstream predicate - the
correspondence is `Iff.rfl`, not a re-derivation. This is the face that says
what this file's words MEAN in the upstream closure's vocabulary. -/

/-- The spec's negligible predicate is the upstream `Computability.IsNegligible`
(the inverse-polynomial bound over `ℕ → ℝ`). -/
abbrev SpecNegligible : (ℕ → ℝ) → Prop := Computability.IsNegligible

theorem specNegligible_iff (f : ℕ → ℝ) :
    SpecNegligible f ↔ Computability.IsNegligible f := Iff.rfl

/-- The spec's one-way predicate is the upstream `IsAverageCaseOneWay` (a
fixed family with proven average-case inversion hardness over the standard
ensemble). -/
abbrev SpecOwf (f : List Bool → List Bool) : Prop :=
  PaperLib.Computability.IsAverageCaseOneWay f

theorem specOwf_iff (f : List Bool → List Bool) :
    SpecOwf f ↔ PaperLib.Computability.IsAverageCaseOneWay f := Iff.rfl

/-- The spec's computational-indistinguishability predicate is the upstream
`Computability.ComputationallyIndistinguishable` (non-uniform, poly-size
circuit distinguishers, negligible advantage). -/
abbrev SpecIndist {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)) : Prop :=
  Computability.ComputationallyIndistinguishable X Y

theorem specIndist_iff {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)) :
    SpecIndist X Y ↔
      Computability.ComputationallyIndistinguishable X Y := Iff.rfl

/-- The spec's PRF-security predicate is the upstream `Computability.IsSecurePRF`
(efficient poly-size evaluation + indistinguishability from random against
every poly-size oracle-circuit distinguisher). -/
abbrev SpecPrfSecure {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)) : Prop :=
  Computability.IsSecurePRF F

theorem specPrfSecure_iff {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)) :
    SpecPrfSecure F ↔ Computability.IsSecurePRF F := Iff.rfl

/-- The spec's dense-measure predicate is the upstream
`PaperLib.Complexity.IsDenseMeasure` (the GLM bit's weight function). -/
abbrev SpecDenseMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (μ : (α → Bool) → ℝ) : Prop :=
  PaperLib.Complexity.IsDenseMeasure δ μ

theorem specDenseMeasure_iff {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (μ : (α → Bool) → ℝ) :
    SpecDenseMeasure δ μ ↔
      PaperLib.Complexity.IsDenseMeasure δ μ := Iff.rfl

/-- **THE CORRESPONDENCE FACE, BUNDLED:** every spec predicate is the upstream
predicate it names - the five definitional equivalences simultaneously. This
is the assembly's interface to the verified closure: nothing here re-derives
an upstream proof, everything says what the spec's words mean upstream. -/
def CorrespondenceFace : Prop :=
  (∀ f : ℕ → ℝ, SpecNegligible f ↔ Computability.IsNegligible f) ∧
  (∀ f : List Bool → List Bool,
    SpecOwf f ↔ PaperLib.Computability.IsAverageCaseOneWay f) ∧
  (∀ {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)),
    SpecIndist X Y ↔ Computability.ComputationallyIndistinguishable X Y) ∧
  (∀ {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)),
    SpecPrfSecure F ↔ Computability.IsSecurePRF F) ∧
  (∀ {α : Type*} [Fintype α] [DecidableEq α] (δ : ℝ) (μ : (α → Bool) → ℝ),
    SpecDenseMeasure δ μ ↔ PaperLib.Complexity.IsDenseMeasure δ μ)

/-- The correspondence face, proved: each clause is `Iff.rfl`. -/
theorem correspondenceFace : CorrespondenceFace :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩

/-! ### 1. THE EXISTENCE OBJECTS (the chain's vocabulary, over the upstream
predicates - no existence is claimed) -/

/-- The one-way-function premise at the corpus's formal grade: SOME fixed
family is average-case one-way (upstream `IsAverageCaseOneWay`). Nobody has
exhibited one - the premise is formally open; this is a Prop, never a
witness. -/
def OWFExists : Prop := ∃ f : List Bool → List Bool, SpecOwf f

/-- The generator's output ensemble: the uniform seed pushed through `g`. -/
noncomputable def genOut (k m : ℕ → ℕ)
    (g : (n : ℕ) → (Fin (k n) → Bool) → (Fin (m n) → Bool)) :
    (n : ℕ) → PMF (Fin (m n) → Bool) :=
  fun n => (PMF.uniformFintype (Fin (k n) → Bool)).map (g n)

/-- The uniform output ensemble at the stretched width. -/
noncomputable def uniformOut (m : ℕ → ℕ) : (n : ℕ) → PMF (Fin (m n) → Bool) :=
  fun n => PMF.uniformFintype (Fin (m n) → Bool)

/-- The pseudorandom-generator conclusion at spec grade: a length-STRETCHING
family (`k n < m n`) whose output ensemble is computationally
INDISTINGUISHABLE from uniform - exactly the upstream
`ComputationallyIndistinguishable` on the two ensembles. -/
def PRGExists : Prop :=
  ∃ (k m : ℕ → ℕ)
    (g : (n : ℕ) → (Fin (k n) → Bool) → (Fin (m n) → Bool)),
    (∀ n, k n < m n) ∧
    Computability.ComputationallyIndistinguishable (genOut k m g) (uniformOut m)

/-- The pseudorandom-function conclusion at spec grade: a keyed family that is
`IsSecurePRF` (the upstream predicate). -/
def PRFExists : Prop :=
  ∃ (k d m : ℕ → ℕ)
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)),
    Computability.IsSecurePRF F

/-! ### 2. THE TWO MISSING ATOMS (stated as hypotheses, priced, never faked)

Each atom is an IMPLICATION between the existence objects above. Neither is
proved here; each carries its price (the construction a real proof would
have to build) and its pre-registered refuter. -/

/-- **THE HILL ATOM (a): the pseudoentropy-generator iteration.** OWF -> PRG.
THE PRICE: (i) the hardcore-predicate bit from the one-way function (the GLM
dense-measure core is upstream - the rest is not), (ii) the next-block
pseudoentropy generator (the leftover length lemma), (iii) the ITERATION from
pseudoentropy to pseudorandomness (entropy accumulation over blocks). THE
REFUTER: a candidate stretch construction whose toy image test fails - the
construction refused at the toy grade, a banked negative. -/
def HillCrossing : Prop := OWFExists → PRGExists

/-- **THE GGM ATOM (b): the GGM tree.** PRG -> PRF. THE PRICE: (i) the tree
construction (rec stretching along the key path), (ii) the hybrid argument
over the leaves (children indistinguishable from uniform at every node), (iii)
the finite-sum telescope of the hybrid advantages (the shape proved below).
THE REFUTER: a keyed family whose separation face fails at a toy cell - a
banked negative. -/
def GgmCrossing : Prop := PRGExists → PRFExists

/-- The two atoms together are the forward-chain assembly's hypothesis set. -/
def HillGgmHypotheses : Prop := HillCrossing ∧ GgmCrossing

/-! ### 3. THE ASSEMBLY (the composition shape - pure propositional
composition of the stated crossings; nothing about existence is claimed) -/

/-- **THE HILL-GGM CHAIN:** if the HILL atom holds and the GGM atom holds,
then a one-way function's existence yields a pseudorandom function family.
This is the assembly's certified shape: the chain's CONTENT is the two atoms,
its FORM is proved here. -/
theorem hill_ggm_chain (hHill : HillCrossing) (hGgm : GgmCrossing) :
    OWFExists → PRFExists :=
  fun h => hGgm (hHill h)

/-- The chain's intermediate landing: both a PRG and a PRF exist from a OWF,
under the two atoms. -/
theorem hill_ggm_landing (hHill : HillCrossing) (hGgm : GgmCrossing)
    (hOwf : OWFExists) : PRGExists ∧ PRFExists :=
  ⟨hHill hOwf, hGgm (hHill hOwf)⟩

/-! ### 4. THE CONSUMPTION SHAPES (proved by CITING upstream, never re-deriving)

These are the composition shapes the two atoms' real proofs would use, proved
here at the consumption grade: the hybrid telescope, the indistinguishability
chain, the direct-product distance bound, the dense-measure mass bound, and
the distance bridge. Each theorem's axioms are the upstream theorem's axioms
plus nothing. -/

/-- **THE HYBRID TELESCOPE (negligibility):** a finite list of negligible
hybrid gaps sums to a negligible gap - the shape every hybrid argument's
"total advantage is a finite sum of negligible terms" step uses. Proved by
induction consuming upstream `IsNegligible.add` and `IsNegligible.zero`. -/
theorem negligible_list_sum (l : List (ℕ → ℝ))
    (h : ∀ f ∈ l, Computability.IsNegligible f) :
    Computability.IsNegligible (fun n => (l.map (fun f => f n)).sum) := by
  induction l with
  | nil => simpa using Computability.IsNegligible.zero
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun f hf => h f (by simp [hf])))

/-- **THE INDISTINGUISHABILITY CHAIN:** a three-link hybrid chain closes by
upstream `.trans` (the transitivity GGM's leaf-hybrid argument consumes). -/
theorem indist_chain {ι : ℕ → Type} {X Y Z W : (n : ℕ) → PMF (ι n → Bool)}
    (hXY : Computability.ComputationallyIndistinguishable X Y)
    (hYZ : Computability.ComputationallyIndistinguishable Y Z)
    (hZW : Computability.ComputationallyIndistinguishable Z W) :
    Computability.ComputationallyIndistinguishable X W :=
  (hXY.trans hYZ).trans hZW

/-- **THE DIRECT-PRODUCT DISTANCE UPPER BOUND:** `k` independent draws amplify
the statistical distance at most linearly - the upper half of upstream
`dist_iid_sandwich`. This is the amplification shape GGM's hybrids price. -/
theorem iid_dist_upper {α : Type*} [Fintype α] (μ ν : PMF α) (k : ℕ) :
    dist (iid μ k) (iid ν k) ≤ (k : ℝ) * dist μ ν :=
  (PaperLib.Computability.Complexity.dist_iid_sandwich μ ν k).2

/-- **THE DIRECT-PRODUCT DISTANCE LOWER BOUND:** the exponential lower half of
upstream `dist_iid_sandwich` - independent draws separate at least as fast as
the exponential bound. -/
theorem iid_dist_lower {α : Type*} [Fintype α] (μ ν : PMF α) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) ≤
      dist (iid μ k) (iid ν k) :=
  PaperLib.Computability.Complexity.one_sub_exp_le_dist_iid μ ν k

/-- **THE DISTANCE BRIDGE:** the upstream `statisticalDistance` is the
canonical PMF metric `dist` - the correspondence between the corridor's
statistical-distance vocabulary and the metric one. -/
theorem spec_statisticalDistance_eq_dist {α : Type*} [Fintype α]
    (P Q : PMF α) : Computability.statisticalDistance P Q = dist P Q :=
  PaperLib.Computability.Complexity.statisticalDistance_eq_dist P Q

/-- **THE DENSE-MEASURE MASS BOUND:** for `0 ≤ δ ≤ 1`, the uniform weight is
`δ`-dense and its total mass is at least `δ * |(α → Bool)|` - the GLM bit's
mass face, consuming upstream `isDenseMeasure_uniform` and
`IsDenseMeasure.sum_ge`. -/
theorem denseMeasure_uniform_total {α : Type*} [Fintype α] [DecidableEq α]
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ * (Fintype.card (α → Bool) : ℝ) ≤ ∑ _x : α → Bool, δ :=
  PaperLib.Complexity.IsDenseMeasure.sum_ge
    (PaperLib.Complexity.isDenseMeasure_uniform h0 h1)

/-! ### 5. THE TOY WORLD (the spec grade's finite stand-in)

The toy domain: 4-bit strings (`Fin 16`). The real faces (unbounded inputs
under a poly-time machine model; negligible inversion hardness averaged over
the standard ensemble) are the NAMED GAPS throughout; the toy certifies the
spec's SHAPE and the links' TOY INHABITATION, never the real faces. -/

abbrev W := Fin 16

/-- The toy adversary's candidate-inverter language (a FIXED FINITE LIST of
closed forms; the real adversary is every poly-time machine - the toy
language UNDER-represents it). -/
def candInv : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- The one-way predicate at toy grade, over the candidate language.
REDUCIBLE so `decide` unfolds it, classical-free. -/
@[reducible] def OneWayToy (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInv i (f x) ≠ x

/-- The toy forward map: an explicit table. -/
def piTable : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

/-- **THE TOY OWF INSTANCE (PROVED):** the table escapes every candidate
inverter form. -/
theorem oneWay_toy : OneWayToy piTable := by decide

/-- The toy PRG predicate: the stretch (`W -> W × W`) plus a MARKED point of
the codomain outside the image (the toy test language). -/
def PRGToy (g : W → W × W) (outside : W × W) : Prop :=
  Function.Injective g ∧ outside ∉ Set.range g

/-- **THE TOY PRG INSTANCE (PROVED):** the doubling stretch with a fixed
offset, injective, with `(2, 2)` outside the image. -/
theorem prg_toy : PRGToy (fun x => (x, x + 3)) (2, 2) := by
  refine ⟨fun a b h => ?_, fun hmem => ?_⟩
  · have h' : (a, a + 3) = (b, b + 3) := h
    exact congrArg Prod.fst h'
  · obtain ⟨x, hx⟩ := Set.mem_range.mp hmem
    have h2 : x = 2 ∧ x + 3 = 2 := by simpa using hx
    have hx2 : x = 2 := h2.1
    subst hx2
    exact absurd h2.2 (by decide)

/-- The toy PRF predicate: distinct keys yield functions that differ
somewhere (the separation face's toy stand-in). -/
def PRFToy (F : W → W → W) : Prop :=
  ∀ k l : W, k ≠ l → ∃ x : W, F k x ≠ F l x

/-- **THE TOY PRF INSTANCE (PROVED):** the constant family separates. -/
theorem prf_toy : PRFToy (fun k _ => k) := fun _k _l h => ⟨0, h⟩

/-- **THE TOY DENSE-MEASURE INSTANCE (PROVED - upstream consumption):** on the
2-bit space, the uniform weight `1/2` is `1/2`-dense and its total mass is at
least `1/2 * 4 = 2`. This is the GLM bit's shape at the smallest non-trivial
scale, witnessed by the upstream dense-measure facts. -/
theorem denseMeasure_toy :
    (1 / 2 : ℝ) * (Fintype.card (Fin 2 → Bool) : ℝ) ≤
      ∑ _x : Fin 2 → Bool, (1 / 2 : ℝ) :=
  denseMeasure_uniform_total (by norm_num) (by norm_num)

/-! ### 6. THE SPECIFICATION'S TOY-SOUNDNESS (the capstone) -/

/-- **THE SPECIFICATION'S CAPSTONE:** the three local toy instances are
SIMULTANEOUSLY inhabited - the one-way face, the PRG face, and the PRF face -
so the assembly's specification is NON-VACUOUS at toy scale, every clause over
self-contained vocabulary. (The GLM dense-measure instance is proved
separately above: it is a CONSUMPTION theorem and is never merged into this
capstone's grade.) This certifies the SPECIFICATION (each real-instance proof
is a priced extension of a stated crossing whose toy shape is inhabited),
never the real crossings: the filters remain filters. -/
def HillAssemblySound : Prop :=
  OneWayToy piTable ∧
  PRGToy (fun x => (x, x + 3)) (2, 2) ∧
  PRFToy (fun k _ => k)

/-- The capstone, proved by the three local toy instances. -/
theorem hillAssembly_sound_toy : HillAssemblySound :=
  ⟨oneWay_toy, prg_toy, prf_toy⟩

/-! ### 7. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE HILL ITERATION (atom a): the pseudoentropy generator + its iteration.
    The GLM dense-measure core is upstream; the hardcore bit's construction
    from a OWF, the leftover length lemma, and the pseudoentropy-to-
    pseudorandomness iteration are NOT. Priced as `HillCrossing`.
(b) THE GGM TREE (atom b): the tree + the leaf-hybrid argument. The PRF
    security PREDICATE and the hybrid laws (transitivity, negligible finite
    sums, direct-product distance) are upstream and consumed above; the tree
    is NOT. Priced as `GgmCrossing`.
(c) THE REAL ADVERSARY: every poly-time machine, negligible average-case
    failure over the standard ensemble - the toy's 8 closed forms
    UNDER-represent it; the upstream `IsAverageCaseOneWay` is the real form.
(d) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or that
    any one-way function, PRG or PRF exists. The formal grade stays open; the
    manufactured grade is the acceptance layer's object.
(e) THE UPSTREAM GRADE: every consumed upstream theorem carries exactly
    [propext, Classical.choice, Quot.sound], 0 sorryAx. The consumption
    theorems above inherit whatever subset of that allowlist their cited
    theorem uses - reported per theorem by the audit, never merged with the
    local toy theorems' grades. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the correspondence face and the toy proofs are
definitional/finite - EMPTY or [propext] (the corridor's clean standard). The
consumption theorems inherit the upstream grade at the cited theorem (the
upstream allowlist [propext, Classical.choice, Quot.sound]); each delta is
named in the record. 0 sorryAx throughout. -/

#print axioms specNegligible_iff
#print axioms specOwf_iff
#print axioms specIndist_iff
#print axioms specPrfSecure_iff
#print axioms specDenseMeasure_iff
#print axioms correspondenceFace
#print axioms hill_ggm_chain
#print axioms hill_ggm_landing
#print axioms negligible_list_sum
#print axioms indist_chain
#print axioms iid_dist_upper
#print axioms iid_dist_lower
#print axioms spec_statisticalDistance_eq_dist
#print axioms denseMeasure_uniform_total
#print axioms oneWay_toy
#print axioms prg_toy
#print axioms prf_toy
#print axioms denseMeasure_toy
#print axioms hillAssembly_sound_toy

#check @CorrespondenceFace
#check @OWFExists
#check @PRGExists
#check @PRFExists
#check @HillCrossing
#check @GgmCrossing
#check @HillGgmHypotheses
#check @HillAssemblySound

end HillAssembly
