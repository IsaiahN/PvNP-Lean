import Mathlib.Tactic

/-!
# LevinIffToy - the Levin completeness-edge correspondence AT TOY SCALE
(Room V's named kernel piece after the malign companion, Run 1527)

Room R (Run 1520) registered the DistNP-completeness iff as a TRANSFER
BRIDGE [validity-only currency, source-validated, NOT kernel-side]; the
seat/bridge re-audit (Run 1515) made validity the bridge's only currency.
THIS FILE kernel-checks the bridge's EDGE SHAPE at toy scale: a declared
three-problem web over `ZMod 7`, with the completeness edge as PROVED
reductions whose failure counts transfer EXACTLY.

THE WEB: the task predicate `inP0 x := (x^5 == x)` [the Fermat involution's
fixed points: {0, 1, 6} - computed offline]; the declared reductions
`r1 x = 3x + 1` and `r2 x = 5x + 2` - PERMUTATIONS of `ZMod 7` [so the
pushed distribution stays uniform and the failure count transfers with
NO loss]; the web predicates `inP1 x := inP0 (r1 x)`, `inP2 x := inP0 (r2 x)`.

THE TRANSFERS, KERNEL-CHECKED: for every Bool-valued solver `S` [the solver
class: ALL Bool functions on the 7 points - 2^7 = 128, enumerable], the
composed solver `fun y => S (r1inv y)` fails on EXACTLY the same number of
points for `inP0` as `S` fails for `inP1` [decide over the 128 solvers] -
and symmetrically for `r2`. THE WEB'S HARDNESS IS THUS EQUIVALENT ALONG ITS
DECLARED EDGES: average-case hardness of `inP0` under the uniform
distribution IS average-case hardness of `inP1` and `inP2` - the
completeness shape with zero slack, at the declared grade.

THE HONEST SCOPE: the toy certifies the EDGE SHAPE over a DECLARED web of
three predicates and a DECLARED solver class [all Bool functions]; the real
DistNP-completeness is about ALL of DistNP under ALL efficient reductions
and the artificial tilting distributions - the class-face stays at Room R's
grade [the Run 1463 lesson: a bridge re-locates work, never reduces it].
The hardness premise stays formally open; nothing here discharges it.

GRADE: the decide-based theorems sit at the upstream allowlist
[propext, Classical.choice, Quot.sound] inherited from the Fintype
decidability instances [the Run 1478 lesson, named]; 0 sorryAx.
NO P=NP OR P!=NP CLAIM. P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace LevinIffToy

/-! ### 0. THE WEB -/

/-- The task predicate: the Fermat involution's fixed points. -/
def inP0 (x : ZMod 7) : Bool := decide (x ^ 5 = x)

/-- The declared reduction 1: the affine permutation `3x + 1` [inverse `5y + 2`]. -/
def r1 (x : ZMod 7) : ZMod 7 := 3 * x + 1

/-- The declared reduction 2: the affine permutation `5x + 2` [inverse `3y + 1`]. -/
def r2 (x : ZMod 7) : ZMod 7 := 5 * x + 2

/-- The web predicates: the pullbacks along the declared permutations. -/
def inP1 (x : ZMod 7) : Bool := inP0 (r1 x)
def inP2 (x : ZMod 7) : Bool := inP0 (r2 x)

/-- The failure count of a Bool solver for a Bool predicate, over the 7 points. -/
def failCount (S : ZMod 7 → Bool) (P : ZMod 7 → Bool) : Nat :=
  (List.finRange 7).countP (fun x => decide (S x ≠ P x))

/-! ### 1. THE DECLARED INVERSES (the composition's moving parts) -/

theorem r1_inv : ∀ y : ZMod 7, r1 (5 * y + 2) = y := by decide
theorem r2_inv : ∀ y : ZMod 7, r2 (3 * y + 1) = y := by decide

/-! ### 2. THE TRANSFERS - THE COMPLETENESS EDGE WITH ZERO SLACK -/

/-- **THE EDGE TRANSFER 1:** the composed solver
`fun y => S (5y + 2)` fails on EXACTLY the same number of points for `inP0`
as `S` fails for `inP1` - the permutation preserves the uniform distribution,
so the failure count transfers EXACTLY. -/
theorem transfer1 : ∀ S : ZMod 7 → Bool,
    failCount (fun y => S (5 * y + 2)) inP0 = failCount S inP1 := by
  decide

/-- **THE EDGE TRANSFER 2:** symmetrically for `r2` [inverse `3y + 1`]. -/
theorem transfer2 : ∀ S : ZMod 7 → Bool,
    failCount (fun y => S (3 * y + 1)) inP0 = failCount S inP2 := by
  decide

/-! ### 3. THE CAPSTONE - the web's hardness is equivalent along its edges -/

/-- **THE CAPSTONE:** the two edges together - the web's average-case
hardness is EQUIVALENT along the declared reductions: any hardness theorem
for `inP0` under the uniform distribution converts, with zero slack, into
hardness theorems for `inP1` and `inP2`, and conversely. -/
theorem web_edges :
    (∀ S : ZMod 7 → Bool,
        failCount (fun y => S (5 * y + 2)) inP0 = failCount S inP1) ∧
    (∀ S : ZMod 7 → Bool,
        failCount (fun y => S (3 * y + 1)) inP0 = failCount S inP2) :=
  ⟨transfer1, transfer2⟩

/-! ### 4. THE PRICED GAP (a remark - never claimed)

(a) THE CLASS FACE: the real DistNP-completeness quantifies over ALL
    distributional problems in DistNP and ALL efficient reductions; the toy's
    web is THREE predicates and TWO declared permutations - the shape is
    certified, the class is not.
(b) THE DISTRIBUTION FACE: Levin's complete problems carry ARTIFICIAL
    tilting distributions [the Run 1520 finding]; the toy's permutations
    preserve the uniform distribution - the artificial-distribution face is
    NOT modeled here, honestly.
(c) THE SOLVER CLASS: the toy's solvers are ALL Bool functions [2^7 = 128,
    enumerable]; the real solver class is every poly-time machine - the
    same named gap as every toy in this lane.
-/

/-! ### 5. THE AXIOM AUDIT -/

#print axioms LevinIffToy.transfer1
#print axioms LevinIffToy.transfer2
#print axioms LevinIffToy.web_edges

#check @LevinIffToy.web_edges

end LevinIffToy
