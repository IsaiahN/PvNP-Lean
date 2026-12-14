import Mathlib.Tactic
import PaperLib.Computability.KolmogorovComplexity.Invariance
import HillAssemblySpec

/-!
# MetaComplexitySpec - THE META-COMPLEXITY CORRESPONDENCE: THE LIU-PASS SHAPE
(K^t mild hardness <-> one-way functions) STATED OVER THE VERIFIED UPSTREAM
KOLMOGOROV-COMPLEXITY CLOSURE, TOY FACES PROVED, THE EQUIVALENCE PRICED

THE ONE QUESTION: CAN THE LIU-PASS CHARACTERIZATION (FOCS 2020) BE STATED AS A
CORRESPONDENCE FACE over the upstream kernel-checked Kolmogorov-complexity
library - "for every polynomial t(n) >= (1+eps)n, OWF exists iff the t-time
bounded prefix complexity K^t is mildly hard on average (no PPT algorithm
computes K^t on more than a 1 - 1/p(n) fraction of n-bit strings)" - with the
toy faces proved from the definitions, and the EQUIVALENCE ITSELF never proved
by faking but carried as a NAMED, PRICED HYPOTHESIS with a pre-registered
refuter?

WHAT THIS FILE IS (the one-way rule, carried): an ASSEMBLY over a VERIFIED
UPSTREAM CLOSURE, never a from-scratch build. The pinned upstream PaperLib
(materialized at lean/.lake/packages/FormalPapers) carries the
Kolmogorov-complexity library kernel-checked:

- `PaperLib.Computability.KolmogorovComplexity.Invariance`:
  `Computability.prefixComplexity` (K), `Computability.prefixComplexityCond`,
  `Computability.prefixComplexity_le` (every halting program upper-bounds K),
  `Computability.exists_prog_prefixComplexity` (an optimal program attains K),
  and, through its public import of `PrefixMachine`,
  `Computability.evalPrefixStage` (the stage evaluator whose stage `s` carries
  an explicit step budget `s.unpair.1`), `Computability.evalPrefixCode`,
  `Computability.evalPrefixCode_univPrefixCode`,
  `Computability.mem_evalPrefixCode_iff`, and the prefix-free universal
  machine `Computability.univPrefixMachine`.
- `PaperLib.Computability.KolmogorovComplexity.PrefixCode` (via Invariance):
  `Computability.stringsOfLength`, `Computability.card_stringsOfLength`,
  `Computability.mem_stringsOfLength` (the n-bit strings, cardinality 2^n).

Those theorems are CONSUMED as data, at the upstream's grade (the verified
upstream allowlist is exactly [propext, Classical.choice, Quot.sound], 0
sorryAx). The corridor's OWN new theorems are audited at the bottom; the
consumption theorems inherit whatever subset of the allowlist their cited
theorem uses, and the two grades are NEVER merged.

`MetaComplexitySpec` also imports the sibling `HillAssemblySpec` (a root-level
spec, consumed at its own grade) for `HillAssembly.OWFExists` - the corpus's
one-way-function existence object over the upstream
`PaperLib.Computability.IsAverageCaseOneWay`. Per the two-grade rule this is an
allowlist-grade dependency: `SpecOwfHard` is DEFINITIONALLY `OWFExists`, and
the bundle `CorrespondenceFace` records that by `Iff.rfl`.

THE K^t VOCABULARY: the upstream library carries no separate time-bounded K, so
this file names the TIME-BOUNDED PROGRAM RELATION over the upstream stage
evaluator: `SpecKtLe t l x` means x has a prefix-free program p of length <= l
that halts with output x at a stage whose step budget s.unpair.1 is <= t. The
least such l (when it exists) is the time-bounded value, carried relationally
as `SpecKt t x l` ("l is K^t(x)"). This is the Liu-Pass K^t shape: more time
only enlarges the program set, and at unbounded time the optimum is exactly K.

THE PRICED EQUIVALENCE (STATED, NEVER FAKED):

  LiuPassEquiv t  :=  OWFExists  <->  K^t is mildly hard on average

for every t with t(n) >= n (the spec's analogue of Liu-Pass's t(n) >=
(1+eps)n; the polynomial growth and time-constructibility of t are part of the
price). The two directions are named separately (`SpecLiuPassForward`,
`SpecLiuPassBackward`), their conjunction is assembled (`SpecLiuPassTheorem`,
proved from the directions), and the refuter is pre-registered
(`SpecLiuPassRefuter`): an oracle world, or a t with t(n) >= n together with a
polynomial-time solver of K^{t(n)} on every n-bit string in a world where
OWFExists holds, would refute it - the last shape is PROVED below
(`liuPassEquiv_false_of_solver_and_owf`).

WHAT IS PROVED HERE:
- the correspondence face (definitional: SpecK is upstream K, SpecKtLe is the
  named relation over evalPrefixStage, SpecOwfHard is HillAssembly.OWFExists);
- the refinement `SpecKtLe t l x -> K x <= l` (a time-bounded program is a
  program for the unbounded K, by upstream `prefixComplexity_le`);
- K^t is a well-defined least value when it exists (`exists_specKt`) and is
  unique (`specKt_unique`);
- monotonicity: more time and more length preserve `SpecKtLe`;
- totality in time: every x has some (t, l) with SpecKt t x l, and some t with
  K^t(x) = K(x) (the unbounded limit, by `exists_prog_prefixComplexity`);
- K^t(x) = 0 forces K(x) = 0;
- the toy hardness instance `SpecKtHard (fun _ => 0)` (at zero steps nothing
  halts, so every algorithm is wrong everywhere - hardness is non-vacuous);
- the refuter shape: a full polynomial-time solver of K^t refutes
  `SpecKtHard t`, hence (with OWFExists) refutes the Liu-Pass equivalence.

WHAT IS NOT PROVED (named, priced, never claimed): the Liu-Pass equivalence.
No theorem here claims P = NP, P != NP, or that a one-way function exists.

ROUTE-CEILING: this is a CORRESPONDENCE, never a lower-bound campaign. No lower
bound against any circuit class is attempted or banked anywhere below. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace MetaComplexity

open Computability

/-! ### 0. THE CORRESPONDENCE FACE (the spec's vocabulary vs the upstream one)

Each spec predicate below is DEFINITIONALLY the upstream object it names - the
correspondence is `Iff.rfl`, not a re-derivation. This is the face that says
what this file's words MEAN in the upstream closure's vocabulary. -/

/-- The spec's unbounded prefix complexity is the upstream
`Computability.prefixComplexity` (K). -/
noncomputable abbrev SpecK (x : List Bool) : ℕ := Computability.prefixComplexity x

/-- Definitional correspondence for the unbounded K. -/
theorem specK_eq (x : List Bool) : SpecK x = Computability.prefixComplexity x := rfl

/-- The time-bounded program relation: there is a prefix-free program `p` of
length at most `l` that halts with output `x` at a stage `s` whose step budget
`s.unpair.1` is at most `t`. This is the upstream stage evaluator's own time
parameter - the K^t vocabulary of the Liu-Pass shape. -/
def SpecKtLe (t l : ℕ) (x : List Bool) : Prop :=
  ∃ (p : List Bool) (s : ℕ), p.length ≤ l ∧ s.unpair.1 ≤ t ∧
    Computability.evalPrefixStage Computability.univPrefixCode p [] s = some x

/-- Definitional unfolding of `SpecKtLe`. -/
theorem specKtLe_iff (t l : ℕ) (x : List Bool) :
    SpecKtLe t l x ↔
      ∃ (p : List Bool) (s : ℕ), p.length ≤ l ∧ s.unpair.1 ≤ t ∧
        Computability.evalPrefixStage Computability.univPrefixCode p [] s = some x :=
  Iff.rfl

/-- **THE REFINEMENT (the correspondence's content):** a program that halts
within time `t` with output `x` and length `l` is a program for the unbounded K,
so `K(x) <= l`. Proved by consuming upstream `prefixComplexity_le` - the
time-bounded relation refines the unbounded value, never re-derives it. -/
theorem prefixComplexity_le_of_specKtLe {t l : ℕ} {x : List Bool}
    (h : SpecKtLe t l x) : Computability.prefixComplexity x ≤ l := by
  obtain ⟨p, s, hlen, -, hs⟩ := h
  have hmem : x ∈ Computability.univPrefixMachine p [] := by
    rw [← Computability.evalPrefixCode_univPrefixCode]
    exact Computability.mem_evalPrefixCode_iff.mpr ⟨s, by simpa using hs⟩
  exact (Computability.prefixComplexity_le hmem).trans hlen

/-- The spec's one-way-function existence object is the sibling assembly's
`HillAssembly.OWFExists` (itself over upstream `IsAverageCaseOneWay`). -/
abbrev SpecOwfHard : Prop := HillAssembly.OWFExists

/-- Definitional correspondence to the sibling spec's object. -/
theorem specOwfHard_iff : SpecOwfHard ↔ HillAssembly.OWFExists := Iff.rfl

/-- Transitive correspondence to the upstream one-way predicate. -/
theorem specOwfHard_iff_upstream :
    SpecOwfHard ↔ ∃ f : List Bool → List Bool,
      PaperLib.Computability.IsAverageCaseOneWay f := Iff.rfl

/-- **THE CORRESPONDENCE FACE, BUNDLED:** every spec object is the upstream
object it names, and the time-bounded relation refines the unbounded K. This
is the interface to the verified closure: nothing here re-derives upstream. -/
def CorrespondenceFace : Prop :=
  (∀ x : List Bool, SpecK x = Computability.prefixComplexity x) ∧
  (∀ (t l : ℕ) (x : List Bool), SpecKtLe t l x ↔
    ∃ (p : List Bool) (s : ℕ), p.length ≤ l ∧ s.unpair.1 ≤ t ∧
      Computability.evalPrefixStage Computability.univPrefixCode p [] s = some x) ∧
  (SpecOwfHard ↔ HillAssembly.OWFExists) ∧
  (∀ (t l : ℕ) (x : List Bool), SpecKtLe t l x →
    Computability.prefixComplexity x ≤ l)

/-- The correspondence face, proved: each clause is `Iff.rfl` or the
refinement above. -/
theorem correspondenceFace : CorrespondenceFace :=
  ⟨fun _ => rfl, fun _ _ _ => Iff.rfl, Iff.rfl,
    fun _ _ _ => prefixComplexity_le_of_specKtLe⟩

/-! ### 1. THE TIME-BOUNDED VALUE K^t (relational: `l` is the least length) -/

/-- `SpecKt t x l` says `l` is the least program length achieving `x` within
time `t` - i.e. `l = K^t(x)`. Relational to avoid a junk default when no
program halts within `t`. -/
def SpecKt (t : ℕ) (x : List Bool) (l : ℕ) : Prop :=
  SpecKtLe t l x ∧ ∀ l', SpecKtLe t l' x → l ≤ l'

/-- The value is achieved. -/
theorem specKt_le {t l : ℕ} {x : List Bool} (h : SpecKt t x l) : SpecKtLe t l x := h.1

/-- The value is least. -/
theorem specKt_minimal {t l l' : ℕ} {x : List Bool} (h : SpecKt t x l)
    (h' : SpecKtLe t l' x) : l ≤ l' := h.2 l' h'

/-- **UNIQUENESS:** K^t is a function where it is defined. -/
theorem specKt_unique {t l l' : ℕ} {x : List Bool} (h : SpecKt t x l)
    (h' : SpecKt t x l') : l = l' :=
  le_antisymm (h.2 l' h'.1) (h'.2 l h.1)

/-- **MONOTONICITY:** more time and more length only enlarge the program set. -/
theorem specKtLe_mono {t t' l l' : ℕ} {x : List Bool} (h : SpecKtLe t l x)
    (ht : t ≤ t') (hl : l ≤ l') : SpecKtLe t' l' x := by
  obtain ⟨p, s, hlen, hs, hev⟩ := h
  exact ⟨p, s, hlen.trans hl, hs.trans ht, hev⟩

/-- **TOTALITY:** every word has a time-bounded program at some time and length
(the optimal program of K, which halts at some stage). -/
theorem specKtLe_exists (x : List Bool) : ∃ t l, SpecKtLe t l x := by
  obtain ⟨p, -, hmem⟩ := Computability.exists_prog_prefixComplexity x
  have hmem' : x ∈ Computability.evalPrefixCode Computability.univPrefixCode p [] := by
    rwa [Computability.evalPrefixCode_univPrefixCode]
  obtain ⟨s, hs⟩ := Computability.mem_evalPrefixCode_iff.mp hmem'
  exact ⟨s.unpair.1, p.length, p, s, le_rfl, le_rfl, hs⟩

/-- **THE UNBOUNDED LIMIT:** some time bound already achieves K(x). -/
theorem specKtLe_eventually_K (x : List Bool) : ∃ t, SpecKtLe t (SpecK x) x := by
  obtain ⟨p, hlen, hmem⟩ := Computability.exists_prog_prefixComplexity x
  have hmem' : x ∈ Computability.evalPrefixCode Computability.univPrefixCode p [] := by
    rwa [Computability.evalPrefixCode_univPrefixCode]
  obtain ⟨s, hs⟩ := Computability.mem_evalPrefixCode_iff.mp hmem'
  exact ⟨s.unpair.1, p, s, hlen.le, le_rfl, hs⟩

/-- The least value exists whenever any bounded program does (well-ordering). -/
theorem exists_specKt {t : ℕ} {x : List Bool} (h : ∃ l, SpecKtLe t l x) :
    ∃ l, SpecKt t x l := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun l' hl' => Nat.find_min' h hl'⟩

/-- Non-vacuity of the K^t vocabulary: every word is assigned a value at some
time bound. -/
theorem exists_specKt_some_time (x : List Bool) : ∃ t l, SpecKt t x l := by
  obtain ⟨t, l, h⟩ := specKtLe_exists x
  obtain ⟨l', hl'⟩ := exists_specKt ⟨l, h⟩
  exact ⟨t, l', hl'⟩

/-- A zero-length K^t value forces K(x) = 0. -/
theorem prefixComplexity_eq_zero_of_specKt_zero {t : ℕ} {x : List Bool}
    (h : SpecKt t x 0) : Computability.prefixComplexity x = 0 :=
  Nat.le_zero.mp (prefixComplexity_le_of_specKtLe h.1)

/-! ### 2. THE MILD HARDNESS PREDICATE OVER THE K^t VOCABULARY

`SpecKtHard t` is the Liu-Pass hardness: SOME polynomial p such that no
polynomial-time algorithm computes K^{t(n)} on more than a `1 - 1/p(n)` fraction
of n-bit strings (eventually). -/

/-- The n-bit strings on which the polynomial-time algorithm `A` outputs the
correct K^{t(n)} value, as a finset. -/
noncomputable def successSet (t n : ℕ) (A : List Bool → List Bool) :
    Finset (List Bool) := by
  classical
  exact (Computability.stringsOfLength n).filter
    (fun x => SpecKt t x (Computability.ofBits (A x)))

/-- The success fraction of `A` at length `n`. -/
noncomputable def ktAdvantage (t n : ℕ) (A : List Bool → List Bool) : ℝ :=
  ((successSet t n A).card : ℝ) / (2 : ℝ) ^ n

/-- **THE LIU-PASS HARDNESS PREDICATE:** there is a polynomial `p` such that
every polynomial-time algorithm `A` eventually succeeds on at most a
`1 - 1/p(n)` fraction of n-bit strings in computing K^{t(n)}. -/
def SpecKtHard (t : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ A : List Bool → List Bool,
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id A →
        ∀ᶠ n in Filter.atTop, ktAdvantage (t n) n A ≤ 1 - 1 / ((p.eval n : ℕ) : ℝ)

/-- **A FULL SOLVER REFUTES HARDNESS:** if some polynomial-time algorithm `A`
computes K^{t(n)} correctly on every n-bit string, then `t` is not mildly hard.
This is the refuter shape's engine - it never asserts that such an `A` exists. -/
theorem not_specKtHard_of_solver {t : ℕ → ℕ}
    (hA : ∃ A : List Bool → List Bool,
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id A ∧
        ∀ n x, x ∈ Computability.stringsOfLength n →
          SpecKt (t n) x (Computability.ofBits (A x))) :
    ¬ SpecKtHard t := by
  rintro ⟨p, hp, hAll⟩
  obtain ⟨A, hApt, hAc⟩ := hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hAll A hApt)
  have hle := hN N le_rfl
  have hset : successSet (t N) N A = Computability.stringsOfLength N := by
    classical
    exact Finset.filter_true_of_mem (fun x hx => hAc N x hx)
  have hcard : (successSet (t N) N A).card = 2 ^ N := by
    rw [hset, Computability.card_stringsOfLength]
  have hAdv : ktAdvantage (t N) N A = 1 := by
    rw [ktAdvantage, hcard, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (pow_ne_zero N (by norm_num))
  rw [hAdv] at hle
  have hpos : (0 : ℝ) < ((p.eval N : ℕ) : ℝ) := by exact_mod_cast hp N
  have hfrac : (0 : ℝ) < 1 / ((p.eval N : ℕ) : ℝ) := by positivity
  linarith

/-! ### 3. THE LIU-PASS EQUIVALENCE (NAMED, PRICED, NEVER FAKED)

THE PRICE (the two directions):
(a) FORWARD (OWF -> K^t hardness): from a one-way function, the Liu-Pass coding
    that turns a would-be K^t solver into an inverter - the reconstruction of a
    string from a short time-bounded program/witness, plus the distributional
    argument that a solver succeeding on most strings inverts the function.
(b) BACKWARD (K^t hardness -> OWF): the Liu-Pass one-way function built from
    K^t itself - the witness map x |-> (short program for x, K^t(x)), the
    proof that inverting it recovers x, and the hardness that makes inversion
    fail on a non-negligible fraction.
Neither direction is proved here. -/

/-- The Liu-Pass equivalence at a fixed time bound `t`. -/
def SpecLiuPassEquiv (t : ℕ → ℕ) : Prop := SpecOwfHard ↔ SpecKtHard t

/-- The forward direction: OWF -> K^t mild hardness (for every `t` above the
identity). THE PRICE: the Liu-Pass reduction from a K^t solver to an inverter
of the one-way function. THE REFUTER: a t >= n and a polynomial-time solver of
K^{t(n)} on most n-bit strings in a world with OWFExists. -/
def SpecLiuPassForward : Prop :=
  ∀ t : ℕ → ℕ, (∀ n, n ≤ t n) → SpecOwfHard → SpecKtHard t

/-- The backward direction: K^t mild hardness -> OWF. THE PRICE: the Liu-Pass
one-way function from K^t and its inversion analysis. THE REFUTER: an oracle
world where K^t is mildly hard but no one-way function exists. -/
def SpecLiuPassBackward : Prop :=
  ∀ t : ℕ → ℕ, (∀ n, n ≤ t n) → SpecKtHard t → SpecOwfHard

/-- **THE LIU-PASS THEOREM, STATED:** for every `t` above the identity, OWF
exists iff K^t is mildly hard. A NAMED HYPOTHESIS - never proved by faking. -/
def SpecLiuPassTheorem : Prop :=
  ∀ t : ℕ → ℕ, (∀ n, n ≤ t n) → SpecLiuPassEquiv t

/-- **THE PRE-REGISTERED REFUTER:** a `t` above the identity at which the
equivalence fails. A refuter is a banked negative, never a patch. -/
def SpecLiuPassRefuter : Prop :=
  ∃ t : ℕ → ℕ, (∀ n, n ≤ t n) ∧ ¬ SpecLiuPassEquiv t

/-- **THE ASSEMBLY:** the theorem holds once both priced directions do. Its
CONTENT is the two directions; its FORM is proved here. -/
theorem liuPassTheorem_of_directions (hf : SpecLiuPassForward)
    (hb : SpecLiuPassBackward) : SpecLiuPassTheorem :=
  fun t ht => ⟨hf t ht, hb t ht⟩

/-- **THE REFUTER SHAPE, PROVED:** a polynomial-time algorithm that computes
K^{t(n)} correctly on every n-bit string refutes the hardness side, hence -
in a world where OWFExists holds - refutes the Liu-Pass equivalence. This is
the pre-registered refuter made precise, never a claim that such an `A` exists. -/
theorem liuPassEquiv_false_of_solver_and_owf {t : ℕ → ℕ} (_ht : ∀ n, n ≤ t n)
    (hA : ∃ A : List Bool → List Bool,
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id A ∧
        ∀ n x, x ∈ Computability.stringsOfLength n →
          SpecKt (t n) x (Computability.ofBits (A x)))
    (hOwf : SpecOwfHard) : ¬ SpecLiuPassEquiv t := by
  intro h
  exact not_specKtHard_of_solver hA (h.mp hOwf)

/-! ### 4. THE TOY FACES (genuinely provable from the definitions) -/

/-- At zero steps nothing halts (`Nat.Partrec.Code.evaln 0 = none`), so no
program witnesses `x` within time 0. -/
theorem not_specKtLe_zero (l : ℕ) (x : List Bool) : ¬ SpecKtLe 0 l x := by
  rintro ⟨p, s, -, hs, hev⟩
  have h0 : s.unpair.1 = 0 := Nat.le_zero.mp hs
  rw [Computability.evalPrefixStage_eq_some_iff, h0] at hev
  obtain ⟨-, hev⟩ := hev
  have hnone : Computability.evalPlainStep Computability.univPrefixCode p [] 0 = none := by
    simp [Computability.evalPlainStep, Nat.Partrec.Code.evaln]
  rw [hnone] at hev
  cases hev

/-- At zero steps no algorithm is ever correct, so the success set is empty. -/
theorem successSet_zero (n : ℕ) (A : List Bool → List Bool) :
    successSet 0 n A = ∅ := by
  classical
  unfold successSet
  apply Finset.filter_false_of_mem
  intro x _ hx
  exact not_specKtLe_zero _ _ hx.1

/-- The zero-time advantage is zero. -/
theorem ktAdvantage_zero (n : ℕ) (A : List Bool → List Bool) :
    ktAdvantage 0 n A = 0 := by
  classical
  simp [ktAdvantage, successSet_zero]

/-- **THE TOY HARDNESS INSTANCE (PROVED):** at zero steps K^0 is empty, so it is
vacuously mildly hard - the hardness predicate is not vacuous. -/
theorem specKtHard_zero : SpecKtHard (fun _ => 0) := by
  refine ⟨1, ?_, ?_⟩
  · intro n
    simp
  · intro A _
    filter_upwards with n
    rw [ktAdvantage_zero]
    simp

/-! ### 5. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE LIU-PASS EQUIVALENCE: both directions are priced above and neither is
    proved. No theorem in this file computes K^t on a nontrivial set, and none
    claims K^t hardness at any positive time bound.
(b) THE K^t VOCABULARY: the upstream library has no time-bounded K; this file
    names it over the upstream stage evaluator's own step budget. The
    correspondence to the classical K^t (a universal machine with a step
    counter) is the relation `SpecKtLe` - the refinement to K is proved, the
    exact machine-model matching is not.
(c) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or that
    any one-way function exists. The formal grade stays open; the manufactured
    grade is the acceptance layer's object.
(d) THE UPSTREAM GRADE: every consumed upstream theorem carries exactly
    [propext, Classical.choice, Quot.sound], 0 sorryAx. Each theorem's grade is
    reported by the audit below, never merged. Circle.
-/

/-! ### THE AXIOM AUDIT (every new theorem) -/

#print axioms specK_eq
#print axioms specKtLe_iff
#print axioms prefixComplexity_le_of_specKtLe
#print axioms specOwfHard_iff
#print axioms specOwfHard_iff_upstream
#print axioms correspondenceFace
#print axioms specKt_le
#print axioms specKt_minimal
#print axioms specKt_unique
#print axioms specKtLe_mono
#print axioms specKtLe_exists
#print axioms specKtLe_eventually_K
#print axioms exists_specKt
#print axioms exists_specKt_some_time
#print axioms prefixComplexity_eq_zero_of_specKt_zero
#print axioms not_specKtHard_of_solver
#print axioms liuPassTheorem_of_directions
#print axioms liuPassEquiv_false_of_solver_and_owf
#print axioms not_specKtLe_zero
#print axioms successSet_zero
#print axioms ktAdvantage_zero
#print axioms specKtHard_zero

#check @CorrespondenceFace
#check @SpecK
#check @SpecKtLe
#check @SpecKt
#check @SpecKtHard
#check @SpecOwfHard
#check @SpecLiuPassEquiv
#check @SpecLiuPassTheorem
#check @SpecLiuPassRefuter

end MetaComplexity
