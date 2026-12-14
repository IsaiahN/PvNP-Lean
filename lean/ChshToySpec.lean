import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# ChshToySpec - THE CHSH INEQUALITY: A TOY PORT OF THE LOCAL-HIDDEN-VARIABLE BOUND
(the invariant PROVED over the LHV class, the bound ATTAINED, the violator
EXHIBITED and PROVED outside the class, Tsirelson's bound PRICED - never faked)

THE ONE QUESTION: CAN THE CHSH ARGUMENT'S CERTIFIABLE FACE BE PORTED AT THE
CORRIDOR'S STANDARD - the local hidden-variable class DEFINED as a finite
distribution over hidden states with two binary observables per party, the CHSH
expression DEFINED, the classical bound `|S| <= 2` PROVED by the elementary
four-value case analysis, the bound ATTAINED by a concrete finite strategy, a
toy violator EXHIBITED (the Popescu-Rohrlich correlations) and PROVED outside
the class, and the quantum face (Tsirelson's `2 sqrt 2`) NAMED AND PRICED?

THE TEMPLATE (the corridor's "invariant of a class + violator", the same shape
as the perpetual-motion and one-way-function arguments):
- THE CLASS: every LHV strategy - a finite hidden-state set `L`, a probability
  distribution `p` on it, and Alice's/Bob's binary observables
  `A x : L -> Bool`, `B y : L -> Bool` (`x y : Bool` the input bits).
- THE INVARIANT: `|S| <= 2` for every member of the class (`chsh_lhv_abs_le`).
- THE VIOLATOR: the PR correlations `prCorr` have `S = 4` and are PROVED not to
  be any LHV strategy's correlation (`prCorr_not_lhv`) - so the invariant is a
  real constraint on the class, not a tautology.
- THE HEAVY FACE: Tsirelson's bound, the quantum ceiling `2 sqrt 2`, PRICED as
  a hypothesis `tsirelson_bound`, never proved here.

CONVENTIONS: an output `true` is the value `+1`, `false` the value `-1`
(`sgn`). `x = false` is Alice's observable A0, `x = true` is A1; `y = false` is
B0, `y = true` is B1. The CHSH expression is
`S = E[A0 B0] + E[A0 B1] + E[A1 B0] - E[A1 B1]`.

WHAT IS PROVED HERE: the pointwise bound over the four `+-1` values; the CHSH
bound over every finite LHV strategy and every distribution; the bound is
ATTAINED (a two-state strategy with `S = 2`); the PR correlations have `S = 4`
and are realized by a deterministic toy box; the PR correlations are NOT any
LHV strategy's. WHAT IS NOT PROVED: Tsirelson's bound - stated as a hypothesis
over a quantum-correlation predicate and PRICED.

THE HONEST SCOPE: the PR correlations are a TOY - they are realized below by a
SIGNALLING box (Bob's output depends on Alice's input), so they are neither a
physical model nor a claim about quantum mechanics. The quantum face enters
only as the priced predicate of `tsirelson_bound`. No claim about the world,
about physics, or about P vs NP is made.

FALSIFIER DISCIPLINE: the invariant is falsified exactly by a box with
`|S| > 2`. `prCorr` is such a box (`S = 4`) and is proved outside the class: a
candidate LHV representation of it would have to break the bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace ChshToy

/-! ### 1. THE MODEL (values, boxes, the CHSH expression) -/

/-- The signed value of a binary output: `true` is `+1`, `false` is `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- A correlation box: the four CHSH correlations `E x y`, indexed by the
input bits `x` (Alice) and `y` (Bob). -/
abbrev Box := Bool → Bool → ℝ

/-- The CHSH expression `S = E00 + E01 + E10 - E11`. -/
def chsh (E : Box) : ℝ := E false false + E false true + E true false - E true true

/-! ### 2. THE POINTWISE BOUND (the elementary four-value case analysis)

For outputs `a0 a1 b0 b1` in `{+1, -1}`, the CHSH combination
`a0 b0 + a0 b1 + a1 b0 - a1 b1` lies in `[-2, 2]`. The proof is the case
analysis over the four Boolean outputs - finite and elementary. (The identity
`a0 (b0 + b1) + a1 (b0 - b1)` explains it: one of `b0 + b1`, `b0 - b1` is `0`
and the other is `±2`.) -/

theorem chsh_four_abs_le (a0 a1 b0 b1 : Bool) :
    |sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1| ≤ 2 := by
  rw [abs_le]
  constructor <;>
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> norm_num [sgn]

/-! ### 3. THE CLASS (local hidden-variable strategies)

An LHV strategy is a finite hidden-state set `L` with a probability
distribution `p`, and Alice's/Bob's observables depending only on the local
input and the hidden state. The correlation is the `p`-average of the products
of the local outputs. -/

variable {L : Type*}

/-- The correlation `E x y = ∑_l p l * sgn (A x l) * sgn (B y l)` of an LHV
strategy: the distribution averages the local output products over the hidden
state. -/
def lhvCorr [Fintype L] (p : L → ℝ) (A B : Bool → L → Bool) (x y : Bool) : ℝ :=
  ∑ l, p l * sgn (A x l) * sgn (B y l)

/-- The CHSH combination at ONE hidden state: `a0 b0 + a0 b1 + a1 b0 - a1 b1`. -/
def chshAt (A B : Bool → L → Bool) (l : L) : ℝ :=
  sgn (A false l) * sgn (B false l) + sgn (A false l) * sgn (B true l)
    + sgn (A true l) * sgn (B false l) - sgn (A true l) * sgn (B true l)

/-- **THE POINTWISE BOUND FOR A STRATEGY:** at every hidden state the CHSH
combination is at most `2` in absolute value. Immediate from the four-value
case analysis. -/
theorem chshAt_abs_le (A B : Bool → L → Bool) (l : L) : |chshAt A B l| ≤ 2 := by
  simpa only [chshAt] using
    chsh_four_abs_le (A false l) (A true l) (B false l) (B true l)

variable [Fintype L]

/-- The CHSH expression of a strategy is the distribution-weighted sum of the
per-state CHSH combinations - linearity of the finite average. -/
theorem chsh_lhvCorr_eq_sum (p : L → ℝ) (A B : Bool → L → Bool) :
    chsh (lhvCorr p A B) = ∑ l, p l * chshAt A B l := by
  simp only [chsh, lhvCorr, chshAt, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun l _ => by ring)

/-- **THE INVARIANT OF THE CLASS (PROVED):** for every probability distribution
and every pair of local observable families, `|S| <= 2`.

The proof: `|S| = |∑ p l * s_l| <= ∑ p l * |s_l| <= ∑ p l * 2 = 2`, using the
pointwise bound, `p >= 0`, and `∑ p = 1`. -/
theorem chsh_lhv_abs_le (p : L → ℝ) (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∑ l, p l = 1) (A B : Bool → L → Bool) :
    |chsh (lhvCorr p A B)| ≤ 2 := by
  rw [chsh_lhvCorr_eq_sum]
  calc
    |∑ l, p l * chshAt A B l| ≤ ∑ l, |p l * chshAt A B l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l, p l * |chshAt A B l| := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp0 l)]
    _ ≤ ∑ l, p l * 2 := by
      refine Finset.sum_le_sum (fun l _ => ?_)
      exact mul_le_mul_of_nonneg_left (chshAt_abs_le A B l) (hp0 l)
    _ = 2 := by
      rw [← Finset.sum_mul, hp1]
      norm_num

/-! ### 4. THE INVARIANT IS ATTAINED (a concrete finite strategy with S = 2)

The two-state strategy: uniform on `Bool`, both parties output the hidden state
itself for every input. Every correlation is `+1`, so `S = 2` - the bound is
tight, not slack. -/

/-- The sum over the two Boolean values, for real-valued terms. -/
theorem sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f false + f true := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
  exact add_comm _ _

/-- The uniform distribution on the two hidden states. -/
noncomputable def toyP : Bool → ℝ := fun _ => 1 / 2

/-- Both parties output the hidden state for every input. -/
def toyObs : Bool → Bool → Bool := fun _ l => l

theorem toyP_nonneg : ∀ l, 0 ≤ toyP l := by intro l; norm_num [toyP]

theorem toyP_sum : ∑ l, toyP l = 1 := by
  rw [sum_bool]
  norm_num [toyP]

/-- **THE BOUND IS ATTAINED:** the two-state strategy has `S = 2`. -/
theorem toy_chsh : chsh (lhvCorr toyP toyObs toyObs) = 2 := by
  rw [chsh_lhvCorr_eq_sum, sum_bool]
  norm_num [toyP, toyObs, chshAt, sgn]

/-- **THE BOUND IS TIGHT:** some LHV strategy (a distribution and observables)
achieves `|S| = 2`. -/
theorem toy_attains :
    ∃ (p : Bool → ℝ) (A B : Bool → Bool → Bool),
      (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧ |chsh (lhvCorr p A B)| = 2 :=
  ⟨toyP, toyObs, toyObs, toyP_nonneg, toyP_sum, by rw [toy_chsh]; norm_num⟩

/-! ### 5. THE VIOLATOR (the PR correlations: S = 4, outside the class)

The Popescu-Rohrlich correlations: `E x y = 1` unless `x = y = true`, where it
is `-1`. They are a TOY - realized below by a deterministic box whose Bob
output depends on Alice's input (a signalling box) - and their role is to show
the LHV invariant is a real constraint: no member of the class reproduces them. -/

/-- The PR correlations. -/
def prCorr : Box := fun x y => if x && y then -1 else 1

theorem pr_chsh : chsh prCorr = 4 := by
  norm_num [chsh, prCorr]

/-- A deterministic toy box realizing the PR correlations: both outputs are
`false` except that Bob flips when both inputs are `true`. (Bob's output
depends on Alice's input - the box is signalling - which is why it is a toy,
not a physical model.) -/
def prOut (x y : Bool) : Bool × Bool := (false, x && y)

/-- The toy box realizes the PR correlations. -/
theorem prOut_corr (x y : Bool) :
    sgn (prOut x y).1 * sgn (prOut x y).2 = prCorr x y := by
  cases x <;> cases y <;> norm_num [prOut, prCorr, sgn]

/-- **THE INVARIANT IS NOT A TAUTOLOGY:** the PR correlations are no LHV
strategy's correlation - over ANY finite hidden-state set, distribution and
observables. If they were, the CHSH bound would hold for them, but `S = 4`. -/
theorem prCorr_not_lhv (p : L → ℝ) (A B : Bool → L → Bool)
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) : prCorr ≠ lhvCorr p A B := by
  intro hEq
  have hb := chsh_lhv_abs_le p hp0 hp1 A B
  rw [← hEq, pr_chsh] at hb
  norm_num at hb

/-! ### 6. THE HEAVY FACE (PRICED): Tsirelson's bound

The quantum ceiling `2 sqrt 2` is NOT proved here. The operator model is the
heavy face; only the predicate slot is exposed, so the bound can be STATED
without faking it.
-/

/-- The quantum-correlation class, as a PREDICATE PARAMETER: the heavy face -
operator-valued observables on a Hilbert space, `E x y = ⟪ψ| A x B y |ψ⟫` with
self-adjoint contractions `A x`, `B y` on the two factors - is NOT built in
this file. Any instantiation is a priced hypothesis. -/
def QuantumClass := Box → Prop

/-- **THE QUANTUM CEILING (TSIRELSON'S BOUND) - PRICED, NEVER FAKED.** For every
quantum correlation, `|S| <= 2 * sqrt 2`.

THE PROOF SHAPE (not carried out here): with
`C = A0 B0 + A0 B1 + A1 B0 - A1 B1` (self-adjoint contractions on a Hilbert
space, `A x` commuting with `B y`), group `C = A0 (B0 + B1) + A1 (B0 - B1)` and
compute `C^2 = 4 - [A0, A1] [B0, B1]`; since `||[A0, A1]|| <= 2` and
`||[B0, B1]|| <= 2`, `||C^2|| <= 8`, hence `||C|| <= 2 sqrt 2` and
`|S| = |⟪ψ|C|ψ⟫| <= 2 sqrt 2`.

THE PRICE: the operator model (Hilbert spaces, self-adjoint observables with
spectrum in `{-1, 1}`, the commutator norm bound, the state). The LHV bound
PROVED above is the classical `2`; the gap `2 -> 2 sqrt 2` is this priced
statement; the PR correlations reach `4` and are beyond both (a toy). -/
def tsirelson_bound (IsQuantum : QuantumClass) : Prop :=
  ∀ E : Box, IsQuantum E → |chsh E| ≤ 2 * Real.sqrt 2

/-- The classical bound sits under the quantum ceiling: `2 <= 2 sqrt 2`. -/
theorem two_le_two_sqrt_two : 2 ≤ 2 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- The PR correlations exceed the quantum ceiling as well: they are not merely
non-classical, they are beyond the priced quantum face (as a toy). -/
theorem pr_exceeds_two_sqrt_two : 2 * Real.sqrt 2 < |chsh prCorr| := by
  rw [pr_chsh]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  norm_num
  nlinarith

/-! ### 7. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE QUANTUM FACE: Tsirelson's bound is `tsirelson_bound`, a hypothesis
    parametrized by a quantum-correlation predicate. The operator algebra (the
    commutator identity, the norm bounds, the spectrum) is the price.
(b) THE REAL PR BOX: the non-signalling distribution is not built here - the
    realization above is a signalling toy. The non-signalling PR box and its
    non-quantumness are the priced part of the quantum face.
(c) THE HIDDEN-STATE CLASS: the LHV class here is finite (`Fintype L`); the
    general measure-theoretic hidden-variable model is not built.
(d) THE TWO-GRADE DISCIPLINE: no theorem here claims anything about quantum
    mechanics or the world; the invariants are filters on the receipts.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE MEASURED PROFILES: every theorem below is
[propext, Classical.choice, Quot.sound] - the upstream allowlist - and
0 sorryAx. The `Classical.choice` is Mathlib's real/rational order API (the
`abs`/`Finset` inequality lemmas), not any classical case split of ours: the
same profile appears for the purely rational version of the pointwise bound.
The `sqrt` arithmetic shares it through the real-order facts. No grade
exceeds the upstream allowlist; the PRICED quantum face contributes no axiom
at all (it is a `def`, never a theorem). -/

#print axioms chsh_four_abs_le
#print axioms chshAt_abs_le
#print axioms chsh_lhvCorr_eq_sum
#print axioms chsh_lhv_abs_le
#print axioms sum_bool
#print axioms toyP_nonneg
#print axioms toyP_sum
#print axioms toy_chsh
#print axioms toy_attains
#print axioms pr_chsh
#print axioms prOut_corr
#print axioms prCorr_not_lhv
#print axioms two_le_two_sqrt_two
#print axioms pr_exceeds_two_sqrt_two

#check @sgn
#check @sum_bool
#check @Box
#check @chsh
#check @lhvCorr
#check @chshAt
#check @prCorr
#check @prOut
#check @QuantumClass
#check @tsirelson_bound

end ChshToy
