/-
WilliamsSourceNotes.lean

CONDITIONAL-EXTERNAL statement skeleton only. This file formalizes NO
external theorem and claims NO circuit lower bound. The complexity
classes named in comments (NTIME[2^n], E^NP, ACC, NQP, ACC THR) are
NOT defined here; the arithmetic Props below are placeholder shapes
for the quoted statements, so a bridge room can bind the hypothesis
form as an ordinary term and discharge or refuse it elsewhere.

Quoted sources (opened in papers/loop_williams_sources_01.md):
- Williams, Non-Uniform ACC Circuit Lower Bounds (CCC 2011; JACM
  2014), Theorem 1.3: "if satisfiability of C-circuits with n
  variables and n^c size can be solved in O(2^n/n^k) time for every
  c, then NTIME[2^n] doesn't have non-uniform polysize C-circuits."
- Same paper, Theorem 3.2: fast C-CIRCUIT SAT in O(2^n/n^c) time
  implies E^NP has no non-uniform C circuits of the stated depth
  and size.
- Murray and Williams, Circuit Lower Bounds for Nondeterministic
  Quasi-Polytime (STOC 2018), Theorem 1.2 shape: a nondeterministic
  O(2^(n - n^epsilon))-time GAP C UNSAT algorithm yields lower
  bounds for a quasi-polynomial nondeterministic class, stated
  there with the circuit class assumed typical.

The Big-O and time-hierarchy content of those statements is NOT
reproduced as proved mathematics here. `FastSATShape` captures only
the arithmetic shadow t n * n^k <= 2^n (a skeleton of O(2^n/n^k)
with the constant suppressed, on the stated side). Changing the
shadow is a modelling decision for the receiving room, recorded
there, not silently inherited.
-/

namespace WilliamsSourceNotes

/-- Skeleton shadow of "solvable in O(2^n / n^k) time": some positive
exponent k such that t n * n^k <= 2^n for all n. Placeholder shape;
the external O-statement is not proved or refuted here. -/
def FastSATShape (t : Nat → Nat) : Prop :=
  ∃ k, 0 < k ∧ ∀ n, t n * n ^ k ≤ 2 ^ n

/-- Skeleton shadow of "has circuits of polynomial size": some k
with s n <= n^k + k for all n. The +k is an invented convention of
this skeleton (compare the SIZE(n^k + k) convention quoted in the
survey), not part of any external theorem statement. -/
def PolySizeShape (s : Nat → Nat) : Prop :=
  ∃ k, ∀ n, s n ≤ n ^ k + k

/-- Negation of the polynomial-size shadow. This is a shape only:
it does not define ACC, ACC0, or any circuit class. -/
def NoPolySizeShape (s : Nat → Nat) : Prop :=
  ¬ PolySizeShape s

/-- CONDITIONAL-EXTERNAL hypothesis field: the Williams transfer
(Theorem 1.3 shape). Named, not inhabited, not proved here. -/
structure WilliamsTransferHyp (t s : Nat → Nat) where
  transfer : FastSATShape t → NoPolySizeShape s

/-- CONDITIONAL-EXTERNAL derivation: the conclusion follows from
the named hypothesis field only. Asserts no actual fast algorithm
and no actual lower bound. -/
theorem williams_conditional {t s : Nat → Nat}
    (H : WilliamsTransferHyp t s) (h : FastSATShape t) :
    NoPolySizeShape s :=
  H.transfer h

/-- CONDITIONAL-EXTERNAL hypothesis field for the Murray-Williams
quasi-polynomial scale (their Theorem 1.2 shape): the fast
algorithm is for the GAP form, and the conclusion class is a
nondeterministic quasi-polynomial class rather than NTIME[2^n].
The GAP promise and the typical-class closure properties of the
source are NOT modelled here; both must be supplied by the
receiving room before any use beyond naming the shape. -/
structure MurrayWilliamsTransferHyp (t s : Nat → Nat) where
  transferQuasi : FastSATShape t → NoPolySizeShape s

/-- CONDITIONAL-EXTERNAL derivation from the named field only. -/
theorem murray_williams_conditional {t s : Nat → Nat}
    (H : MurrayWilliamsTransferHyp t s) (h : FastSATShape t) :
    NoPolySizeShape s :=
  H.transferQuasi h

#print axioms williams_conditional
#print axioms murray_williams_conditional

end WilliamsSourceNotes
