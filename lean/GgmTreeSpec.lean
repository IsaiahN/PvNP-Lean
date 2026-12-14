import Mathlib.Tactic
import PaperLib.Computability.Complexity.Negligible
import PaperLib.Computability.Complexity.ComputationalIndistinguishability
import PaperLib.Computability.Complexity.PseudorandomFunction

/-!
# GgmTreeSpec - THE GGM TREE: PRG -> PRF, THE SECOND ATOM OF THE HILL ASSEMBLY
(the tree construction DEFINED, the hybrid argument STATED, the toy PROVED, the
hybrid bound PRICED as a hypothesis with a pre-registered refuter - never faked)

THE ONE QUESTION: CAN THE GGM LINK'S CERTIFIABLE FACE BE FORMALIZED AT THE
CORRIDOR'S STANDARD - the binary tree of PRG labels DEFINED, the pruning lemma
and the level-wise replacement PROVED, the hybrid telescope PROVED, the
PRG-advantage bound PRICED, and the whole spec NON-VACUOUS at toy scale over a
concrete finite generator?

WHAT THIS FILE IS (the one-way rule, carried): an ASSEMBLY over the VERIFIED
UPSTREAM CLOSURE, not a from-scratch build. The pinned upstream PaperLib
(materialized at lean/.lake/packages/FormalPapers) carries the PRF target and the
indistinguishability vocabulary kernel-checked:

- `PaperLib.Computability.Complexity.PseudorandomFunction`:
  `Computability.IsSecurePRF`, `Computability.IsPRFIndistinguishableWith`,
  `Computability.PseudorandomFunctionHypothesis`, the unconditional
  `isSecurePRF_singleton_domain`, the insecurity `not_isSecurePRF_const`, and the
  Shannon-counting separation `exists_not_isPolyCircuitDistinguisherFamily`.
- `PaperLib.Computability.Complexity.ComputationalIndistinguishability`:
  `Computability.ComputationallyIndistinguishable` and its `refl/symm/trans`,
  `Computability.distinguishingAdvantage` with `distinguishingAdvantage_triangle`
  and `distinguishingAdvantage_le_statisticalDistance`.
- `PaperLib.Computability.Complexity.Negligible`:
  `Computability.IsNegligible`, `Computability.prfAdvantage` and
  `prfAdvantage_le_statisticalDistance`, `Computability.IsPolyBounded`.

Those theorems are CONSUMED as data, at the upstream's grade (the verified
upstream allowlist is exactly [propext, Classical.choice, Quot.sound], 0
sorryAx). The corridor's OWN new theorems (the tree lemmas, the hybrid
telescope, the toy instances, the capstone, the refuter link) are pure
definitional/finite/combinatorial arguments and must stay [propext, Quot.sound]
or cleaner. The grades are NEVER merged.

THE GGM CONSTRUCTION (defined below): from a length-doubling generator
`G : α → α × α`, the tree assigns to each node `w` the label
`x_ε = k`, `x_{w b} = (G x_w)_b` (the `b`-th half of the parent's output). The
depth-`d` PRF is `F_k(x) = x_x` - the leaf label at the path `x : Fin d → Bool`.

THE HYBRID ARGUMENT (stated and partly proved): the level-`i` hybrid replaces
the labels at depth `i` by uniform and expands below with `G`. Level `i + 1`
differs from level `i` by ONE PRG application per node at depth `i` (the
level-wise replacement, proved at the label level); the total advantage
telescopes over the `d` levels (proved by the triangle inequality); at `i = d`
the hybrid is the uniform random function and at `i = 0` it is the GGM function.

WHAT IS PROVED HERE (the shapes provable at the corridor grade):
- the correspondence face: each spec predicate is DEFINITIONALLY the upstream
  predicate (Iff.rfl), bundled as `CorrespondenceFace`;
- the tree: unfolding lemmas, the PRUNING lemma
  `ggmLabel G k (w ++ v) = ggmLabel G (ggmLabel G k w) v` (the subtree at `w`
  is the same tree rooted at `x_w` - tree well-definedness),
  `ggmLabel_prefix`, and the LEVEL-WISE REPLACEMENT
  `ggmLabel G k (w ++ b :: u) = ggmLabel G (sel b (G (ggmLabel G k w))) u`;
- the depth induction: `GgmF` is defined recursively on the depth and the bridge
  `GgmF G d k x = ggmLabel G k (List.ofFn x)` is proved;
- the hybrid endpoints: `ggmExpand G 0 ρ v = ggmLabel G (ρ []) v` and
  `ggmExpand G v.length ρ v = ρ v`;
- the HYBRID TELESCOPE: the distinguishing advantage between the first and last
  member of a finite hybrid sequence is at most the sum of the consecutive gaps;
- the tree count `∑_{i<d} 2^i = 2^d - 1` (the per-level distinguisher count);
- toy instances over the concrete generator `toyG b = (!b, b)`: injectivity, a
  marked point outside the image, the computed PRF outputs (`F k [0,0] = k`),
  key separation, and a non-vacuous capstone;
- the refuter link: `GgmHybridBoundRefuter -> ¬ GgmHybridBound`.

WHAT IS NOT PROVED (named, priced, never claimed): `GgmHybridBound` - the
per-level reduction that turns a PRF distinguisher into `2^i` PRG distinguishers
whose advantages dominate the `i`-th hybrid gap. This is the heavy face of GGM.
It is STATED as a hypothesis and PRICED; its pre-registered refuter is
`GgmHybridBoundRefuter` (a toy generator, depth, distinguisher and budget for
which every per-level PRG distinguisher family is dominated). No theorem here
claims that a PRG or a PRF exists; no P = NP and no P != NP claim of any kind.

FALSIFIER DISCIPLINE: `GgmHybridBoundRefuter` is the pre-registered refuter. A
proof of it is a banked NEGATIVE for the hybrid bound (and is proved above to
refute `GgmHybridBound`); no such proof is claimed here.

THE HONEST SCOPE: every hypothesis, instance, gap and price is a FILTER on the
receipts, never a claim about SAT, circuits, or the world. The two-grade
discipline holds: the formal grade stays open; the manufactured grade is the
acceptance layer's object. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace GgmTree

/-! ### 0. THE CORRESPONDENCE FACE (the spec's predicates vs the upstream ones)

Each spec predicate below is DEFINITIONALLY the upstream predicate - the
correspondence is `Iff.rfl`, not a re-derivation. -/

/-- The spec's PRF-security predicate is the upstream `Computability.IsSecurePRF`. -/
abbrev SpecPrfSecure {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)) : Prop :=
  Computability.IsSecurePRF F

theorem specPrfSecure_iff {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)) :
    SpecPrfSecure F ↔ Computability.IsSecurePRF F := Iff.rfl

/-- The spec's computational-indistinguishability predicate is the upstream
`Computability.ComputationallyIndistinguishable`. -/
abbrev SpecIndist {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)) : Prop :=
  Computability.ComputationallyIndistinguishable X Y

theorem specIndist_iff {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)) :
    SpecIndist X Y ↔ Computability.ComputationallyIndistinguishable X Y := Iff.rfl

/-- The spec's negligible predicate is the upstream `Computability.IsNegligible`. -/
abbrev SpecNegligible : (ℕ → ℝ) → Prop := Computability.IsNegligible

theorem specNegligible_iff (f : ℕ → ℝ) :
    SpecNegligible f ↔ Computability.IsNegligible f := Iff.rfl

/-- **THE CORRESPONDENCE FACE, BUNDLED:** every spec predicate is the upstream
predicate it names - the three definitional equivalences simultaneously. -/
def CorrespondenceFace : Prop :=
  (∀ {k d m : ℕ → ℕ}
    (F : (lam : ℕ) → (Fin (k lam) → Bool) → (Fin (d lam) → Bool) →
      (Fin (m lam) → Bool)),
    SpecPrfSecure F ↔ Computability.IsSecurePRF F) ∧
  (∀ {ι : ℕ → Type} (X Y : (n : ℕ) → PMF (ι n → Bool)),
    SpecIndist X Y ↔ Computability.ComputationallyIndistinguishable X Y) ∧
  (∀ f : ℕ → ℝ, SpecNegligible f ↔ Computability.IsNegligible f)

theorem correspondenceFace : CorrespondenceFace :=
  ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

/-! ### 1. THE TREE (labels, the PRF, the pruning lemma, the level step) -/

section Tree

variable {α : Type*}

/-- Select the `b`-th coordinate of a pair (`false` = first half, `true` = second). -/
def sel (b : Bool) (p : α × α) : α := if b then p.2 else p.1

theorem sel_false (p : α × α) : sel false p = p.1 := rfl

theorem sel_true (p : α × α) : sel true p = p.2 := rfl

/-- The GGM tree label at a node reached by the bit-path `w`, from seed `k`:
`x_ε = k` and `x_{w b} = (G x_w)_b`. -/
def ggmLabel (G : α → α × α) : α → List Bool → α
  | k, [] => k
  | k, b :: bs => ggmLabel G (sel b (G k)) bs

theorem ggmLabel_nil (G : α → α × α) (k : α) : ggmLabel G k [] = k := rfl

theorem ggmLabel_cons (G : α → α × α) (k : α) (b : Bool) (bs : List Bool) :
    ggmLabel G k (b :: bs) = ggmLabel G (sel b (G k)) bs := rfl

/-- **THE PRUNING LEMMA (tree well-definedness):** the subtree at node `w` is the
same GGM tree rooted at the label `x_w`. Equivalently, expanding along `w` then
`v` is expanding along `v` from `x_w`. -/
theorem ggmLabel_append (G : α → α × α) (k : α) (w v : List Bool) :
    ggmLabel G k (w ++ v) = ggmLabel G (ggmLabel G k w) v := by
  induction w generalizing k with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, ggmLabel_cons]; exact ih _

/-- The label at `w` depends on the prefix only through the subtree root: the
`take`-`drop` split of the path. -/
theorem ggmLabel_prefix (G : α → α × α) (k : α) (w : List Bool) (n : ℕ) :
    ggmLabel G k w = ggmLabel G (ggmLabel G k (w.take n)) (w.drop n) := by
  have h := ggmLabel_append G k (w.take n) (w.drop n)
  rwa [List.take_append_drop n w] at h

/-- **THE LEVEL-WISE REPLACEMENT:** expanding along `w`, then one more bit `b`,
then `u` equals applying ONE PRG step at the node labelled by `w` (select the
`b`-half of `G x_w`) and expanding `u`. This is the per-level step of the hybrid
argument: one PRG application per node replaces one level of the tree. -/
theorem ggmLabel_level_step (G : α → α × α) (k : α) (w : List Bool) (b : Bool)
    (u : List Bool) :
    ggmLabel G k (w ++ b :: u) = ggmLabel G (sel b (G (ggmLabel G k w))) u := by
  rw [ggmLabel_append, ggmLabel_cons]

/-- The depth-`d` GGM PRF: `F_k(x) = x_x`, the leaf label at the path
`x : Fin d → Bool`, defined recursively on the depth. -/
def GgmF (G : α → α × α) : (d : ℕ) → α → (Fin d → Bool) → α
  | 0, k, _ => k
  | d + 1, k, x => GgmF G d (sel (x 0) (G k)) (fun i => x i.succ)

theorem GgmF_zero (G : α → α × α) (k : α) (x : Fin 0 → Bool) :
    GgmF G 0 k x = k := rfl

theorem GgmF_succ (G : α → α × α) (d : ℕ) (k : α) (x : Fin (d + 1) → Bool) :
    GgmF G (d + 1) k x =
      GgmF G d (sel (x 0) (G k)) (fun i => x i.succ) := rfl

/-- **THE DEPTH INDUCTION (the bridge):** the recursively-defined PRF is the tree
label at the corresponding path - the reduction structure is the tree itself. -/
theorem GgmF_eq_label (G : α → α × α) :
    ∀ (d : ℕ) (k : α) (x : Fin d → Bool),
      GgmF G d k x = ggmLabel G k (List.ofFn x)
  | 0, k, _ => rfl
  | d + 1, k, x => by
      rw [GgmF_succ, List.ofFn_succ, ggmLabel_cons]
      exact GgmF_eq_label G d (sel (x 0) (G k)) (fun i => x i.succ)

end Tree

/-! ### 2. THE HYBRID (the level-`i` expansion and its endpoints)

The level-`i` hybrid: assign a uniform label to every node at depth `i` (the
assignment `ρ`), then expand the remaining `d - i` levels with `G`. -/

section Hybrid

variable {α : Type*}

/-- The level-`i` expansion of a label assignment `ρ` along a path `v`: the label
at the depth-`i` prefix `v.take i`, expanded along the remaining `v.drop i`. -/
def ggmExpand (G : α → α × α) (i : ℕ) (ρ : List Bool → α) (v : List Bool) : α :=
  ggmLabel G (ρ (v.take i)) (v.drop i)

/-- Hybrid endpoint `i = 0`: a single root label - the GGM function. -/
theorem ggmExpand_zero (G : α → α × α) (ρ : List Bool → α) (v : List Bool) :
    ggmExpand G 0 ρ v = ggmLabel G (ρ []) v := by
  simp [ggmExpand]

/-- Hybrid endpoint `i = |v|`: the assignment at the leaf - the free (uniform)
function. -/
theorem ggmExpand_full (G : α → α × α) (ρ : List Bool → α) (v : List Bool) :
    ggmExpand G v.length ρ v = ρ v := by
  rw [ggmExpand, List.take_length, List.drop_length]
  rfl

/-- The `i = 0` hybrid on a `Fin`-path is the GGM PRF: the hybrid argument starts
at the function it analyzes. -/
theorem ggmExpand_zero_prf (G : α → α × α) (d : ℕ) (k : α) (x : Fin d → Bool) :
    ggmExpand G 0 (fun _ => k) (List.ofFn x) = GgmF G d k x := by
  rw [ggmExpand_zero]
  exact (GgmF_eq_label G d k x).symm

/-- The `i = d` hybrid on a `Fin`-path is the free assignment: the hybrid
argument ends at the uniform random function. -/
theorem ggmExpand_full_prf (G : α → α × α) (d : ℕ) (ρ : List Bool → α)
    (x : Fin d → Bool) :
    ggmExpand G d ρ (List.ofFn x) = ρ (List.ofFn x) := by
  have h := ggmExpand_full G ρ (List.ofFn x)
  rwa [List.length_ofFn] at h

end Hybrid

/-! ### 3. THE HYBRID TELESCOPE (the pruning of the distinguishers)

The distinguishing advantage between the first and last member of a finite
hybrid sequence is at most the sum of the consecutive gaps - the shape every
hybrid argument's "total advantage is a finite sum of negligible terms" step
uses. Proved by induction with the upstream triangle inequality. -/

section Telescope

/-- **THE HYBRID TELESCOPE:** for any finite sequence of distributions
`P 0, …, P d` and any Boolean distinguisher `D`, the advantage between the
endpoints is at most the sum of the consecutive advantages. -/
theorem distingAdvantage_telescope {γ : Type*} (P : ℕ → PMF γ) (D : γ → Bool)
    (d : ℕ) :
    Computability.distinguishingAdvantage (P 0) (P d) D ≤
      ∑ i ∈ Finset.range d,
        Computability.distinguishingAdvantage (P i) (P (i + 1)) D := by
  induction d with
  | zero => simp
  | succ d ih =>
      have htri :=
        Computability.distinguishingAdvantage_triangle (P 0) (P d) (P (d + 1)) D
      rw [Finset.sum_range_succ]
      linarith

/-- The number of nodes at depth `i` is `2 ^ i`; summing over the levels of a
depth-`d` tree gives `2 ^ d - 1` - the hybrid argument's per-level
distinguisher count (stated over `List.range` to stay clear of the `Finset`
machinery's upstream `Classical.choice`). -/
theorem sum_two_pow (d : ℕ) :
    ((List.range d).map (fun i => 2 ^ i)).sum = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, pow_succ]
      have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega

end Telescope

/-! ### 4. THE PRG/PRF ADVANTAGES AND THE PRICED HYBRID BOUND (the heavy face)

`prgAdvantage` is the advantage of a Boolean distinguisher against the
length-doubling generator's output versus uniform; `ggmAdvantage` is the
advantage of a Boolean distinguisher against the depth-`d` GGM PRF versus a
uniform random function. The hybrid argument's conclusion - each level gap is
charged to `2 ^ i` PRG distinguishers - is `GgmHybridBound`, PRICED as a
hypothesis and never proved here. -/

section Security

/-- The one-step PRG advantage: distinguish `G`'s output on a uniform seed from
uniform on `α × α`. -/
noncomputable def prgAdvantage (α : Type*) [Fintype α] [Nonempty α]
    (G : α → α × α) (D : α × α → Bool) : ℝ :=
  Computability.distinguishingAdvantage ((PMF.uniformFintype α).map G)
    (PMF.uniformFintype (α × α)) D

/-- The depth-`d` GGM PRF advantage: distinguish `F_k` (uniform key) from a
uniform random function `(Fin d → Bool) → α`. -/
noncomputable def ggmAdvantage (α : Type*) [Fintype α] [Nonempty α]
    (G : α → α × α) (d : ℕ) (D : ((Fin d → Bool) → α) → Bool) : ℝ :=
  Computability.distinguishingAdvantage
    ((PMF.uniformFintype α).map (fun k => GgmF G d k))
    (PMF.uniformFintype ((Fin d → Bool) → α)) D

theorem prgAdvantage_nonneg (α : Type*) [Fintype α] [Nonempty α]
    (G : α → α × α) (D : α × α → Bool) : 0 ≤ prgAdvantage α G D :=
  Computability.distinguishingAdvantage_nonneg _ _ _

theorem ggmAdvantage_nonneg (α : Type*) [Fintype α] [Nonempty α]
    (G : α → α × α) (d : ℕ) (D : ((Fin d → Bool) → α) → Bool) :
    0 ≤ ggmAdvantage α G d D :=
  Computability.distinguishingAdvantage_nonneg _ _ _

/-- **THE GGM HYBRID BOUND (the heavy face, PRICED, never faked):** for every
length-doubling generator, depth and PRF distinguisher, there is a family `E` of
per-level PRG distinguishers whose `2 ^ i`-weighted advantages dominate the PRF
advantage. THE PRICE: the per-level reduction (from a PRF distinguisher to a PRG
distinguisher at each of the `2 ^ i` nodes), the hybrid chaining, and the
telescope (proved above). THE REFUTER: `GgmHybridBoundRefuter`. -/
def GgmHybridBound : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (G : α → α × α) (d : ℕ)
    (D : ((Fin d → Bool) → α) → Bool),
    ∃ (E : ℕ → α × α → Bool),
      ggmAdvantage α G d D ≤
        ∑ i ∈ Finset.range d, (2 : ℝ) ^ i * prgAdvantage α G (E i)

/-- **THE PRE-REGISTERED REFUTER for `GgmHybridBound`** (toy alphabet `Bool`): a
concrete generator, depth, PRF distinguisher and budget `ε` such that the PRF
advantage exceeds `ε` while EVERY per-level PRG distinguisher family is
`2 ^ i`-weighted dominated by `ε`. A proof is a banked NEGATIVE; none is claimed. -/
def GgmHybridBoundRefuter : Prop :=
  ∃ (G : Bool → Bool × Bool) (d : ℕ) (D : ((Fin d → Bool) → Bool) → Bool) (ε : ℝ),
    ε < ggmAdvantage Bool G d D ∧
    ∀ (E : ℕ → Bool × Bool → Bool),
      (∑ i ∈ Finset.range d, (2 : ℝ) ^ i * prgAdvantage Bool G (E i)) ≤ ε

/-- **THE REFUTER LINK (proved):** an exhibited refuter refutes the priced hybrid
bound. This is the falsifier discipline made formal - the price and its negative
are on the same statement. -/
theorem refuter_refutes (h : GgmHybridBoundRefuter) : ¬ GgmHybridBound := by
  rintro hb
  obtain ⟨G, d, D, ε, hε, hbound⟩ := h
  obtain ⟨E, hE⟩ := hb Bool G d D
  exact absurd (hE.trans (hbound E)) (not_le.mpr hε)

end Security

/-! ### 5. THE TOY WORLD (the spec grade's finite stand-in)

The toy generator on one bit: `toyG b = (!b, b)` - injective, with a marked point
outside the image. The depth-2 GGM PRF over it is computed by reduction. -/

section Toy

/-- The toy length-doubling generator on one bit. -/
def toyG : Bool → Bool × Bool := fun b => (!b, b)

/-- **THE TOY GENERATOR IS INJECTIVE (PROVED).** -/
theorem toyG_injective : Function.Injective toyG := by
  intro a b h
  have hs := congrArg Prod.snd h
  simpa [toyG] using hs

/-- **THE TOY GENERATOR HAS A MARKED POINT OUTSIDE ITS IMAGE (PROVED).** -/
theorem toyG_outside : (true, true) ∉ Set.range toyG := by
  rintro ⟨b, hb⟩
  cases b <;> simp [toyG] at hb

/-- **THE TOY PRF COMPUTED (PROVED):** at the all-zero path the toy GGM PRF
returns the key - `F_k(0,0) = k`. This is the two-level reduction made explicit. -/
theorem toyF_zero_path (k : Bool) : GgmF toyG 2 k (fun _ => false) = k := by
  cases k <;> rfl

/-- **THE TOY PRF SEPARATES KEYS (PROVED):** distinct keys differ at the
all-zero path. -/
theorem toyF_separates (k l : Bool) (h : k ≠ l) :
    ∃ x : Fin 2 → Bool, GgmF toyG 2 k x ≠ GgmF toyG 2 l x :=
  ⟨fun _ => false, by rw [toyF_zero_path, toyF_zero_path]; exact h⟩

/-- **THE TOY CAPSTONE:** the toy generator is a valid length-doubling stretch
(injective with a marked outside point), it separates keys, and the PRF outputs
at the all-zero path are the two distinct keys - the specification is
NON-VACUOUS at toy scale, every clause over self-contained vocabulary. -/
def GgmToySound : Prop :=
  Function.Injective toyG ∧
  (true, true) ∉ Set.range toyG ∧
  (∀ k l : Bool, k ≠ l → ∃ x : Fin 2 → Bool, GgmF toyG 2 k x ≠ GgmF toyG 2 l x) ∧
  GgmF toyG 2 false (fun _ => false) = false ∧
  GgmF toyG 2 true (fun _ => false) = true

theorem ggmToy_sound : GgmToySound :=
  ⟨toyG_injective, toyG_outside, toyF_separates, toyF_zero_path false,
    toyF_zero_path true⟩

end Toy

/-! ### 6. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE PER-LEVEL REDUCTION: turning a distinguisher between hybrid `i` and
    hybrid `i + 1` into `2 ^ i` PRG distinguishers. The telescope is proved; the
    reduction is NOT. Priced as `GgmHybridBound`.
(b) THE REAL ADVERSARY: every poly-size oracle-circuit distinguisher, negligible
    advantage - the toy's one-bit generator UNDER-represents it; the upstream
    `IsSecurePRF` / `IsPRFIndistinguishableWith` is the real form.
(c) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or that
    any PRG or PRF exists. The formal grade stays open; the manufactured grade is
    the acceptance layer's object.
(d) THE UPSTREAM GRADE: every consumed upstream theorem carries exactly
    [propext, Classical.choice, Quot.sound], 0 sorryAx; the local theorems are
    reported separately by the audit. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE MEASURED PROFILES (from the build below):
- EMPTY: `sel_false`, `sel_true`, `ggmLabel_nil`, `ggmLabel_cons`,
  `ggmLabel_append`, `ggmLabel_prefix`, `ggmLabel_level_step`, `toyG_injective`.
- [propext]: `GgmF_zero`, `GgmF_succ`, `ggmExpand_zero`, `ggmExpand_full`,
  `ggmExpand_full_prf`, `toyG_outside`, `toyF_zero_path`, `toyF_separates`,
  `ggmToy_sound`.
- [propext, Quot.sound]: `GgmF_eq_label`, `ggmExpand_zero_prf`, `sum_two_pow`.
- [propext, Classical.choice, Quot.sound] (the upstream allowlist, never merged
  with the local proofs): `specPrfSecure_iff`, `specIndist_iff`,
  `specNegligible_iff`, `correspondenceFace` (Iff.rfl - the allowance is the
  upstream predicates' own definitional cost), `distingAdvantage_telescope`
  (consumes `distinguishingAdvantage_triangle`), `prgAdvantage_nonneg`,
  `ggmAdvantage_nonneg` (consume upstream), `refuter_refutes` (mentions the
  noncomputable advantage definitions).
0 sorryAx throughout. No grade exceeds the upstream allowlist. -/

#print axioms specPrfSecure_iff
#print axioms specIndist_iff
#print axioms specNegligible_iff
#print axioms correspondenceFace
#print axioms sel_false
#print axioms sel_true
#print axioms ggmLabel_nil
#print axioms ggmLabel_cons
#print axioms ggmLabel_append
#print axioms ggmLabel_prefix
#print axioms ggmLabel_level_step
#print axioms GgmF_zero
#print axioms GgmF_succ
#print axioms GgmF_eq_label
#print axioms ggmExpand_zero
#print axioms ggmExpand_full
#print axioms ggmExpand_zero_prf
#print axioms ggmExpand_full_prf
#print axioms distingAdvantage_telescope
#print axioms sum_two_pow
#print axioms prgAdvantage_nonneg
#print axioms ggmAdvantage_nonneg
#print axioms refuter_refutes
#print axioms toyG_injective
#print axioms toyG_outside
#print axioms toyF_zero_path
#print axioms toyF_separates
#print axioms ggmToy_sound

#check @CorrespondenceFace
#check @ggmLabel
#check @GgmF
#check @ggmExpand
#check @GgmHybridBound
#check @GgmHybridBoundRefuter
#check @GgmToySound

end GgmTree
