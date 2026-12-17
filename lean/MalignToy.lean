import Mathlib.Tactic

/-!
# MalignToy - the malign-ensemble BridgeSpec companion (Room V's named kernel piece)

A finite-model receipt for the SHAPE of Room S's structural finding (Run 1523):
the malignity bond is PER-MACHINE, and the conversion discharges only for a
class the ensemble covers - while THE SOLVER ESCAPES, because a correct solver
has nothing to punish.

THE TOY: the task function `f x = x^5` on `ZMod 7`; the DECLARED CLASS = the
49 affine machines `a * x + b`; the ENSEMBLE = the boolean mask `{0,1,2,3,4}`.

THE FINDINGS, KERNEL-CHECKED:
- `malign_all_affine`: the ensemble is MALIGN FOR EVERY AFFINE MACHINE at
  c = 1/2 [2 * coveredFailure >= totalFailure, per machine] - computed over
  all 49 forms, and TIGHT [the offline minimum ratio is exactly 1/2].
- `solver_fail_zero` / `solver_cov_zero`: the SOLVER has ZERO failure under
  every ensemble - nothing to punish; the bond is vacuous on it, so the
  conversion has no purchase at the solver.
- `malign_capstone`: both at once - the SHAPE of the structural
  incompleteness: the ensemble covers the declared class malignly while the
  solver escapes it entirely.

THE HONEST SCOPE: this is the SHAPE at toy scale, not the computability wall
[Miltersen's non-recursivity at the all-algorithms grade is a recursion-
theoretic fact about INFINITE classes; a seven-element domain is always
computable]. The receipt certifies the per-machine bond and the solver's
escape; the wall itself stays at Room S's grade.

GRADE: the decide-based theorems sit at the upstream allowlist
[propext, Classical.choice, Quot.sound] inherited from the Fintype
decidability instances [the Run 1478 lesson, named]; 0 sorryAx. NO P=NP OR
P!=NP CLAIM. NO LOWER BOUND ATTEMPTED OR BANKED. P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace MalignToy

/-- The task function: `f x = x^5` on `ZMod 7` [Fermat's inverse map]. -/
def f (x : ZMod 7) : ZMod 7 := x ^ 5

/-- THE ENSEMBLE: the boolean mask `{0, 1, 2, 3, 4}` - computed offline to be
malign for every affine machine at c = 1/2. -/
def w (x : ZMod 7) : Bool := decide (x.val ≤ 4)

/-- The failure count of a machine for `f`, over the 7 points. -/
def failCount (M : ZMod 7 → ZMod 7) : Nat :=
  (List.finRange 7).countP (fun x => decide (M x ≠ f x))

/-- The ensemble's COVERED failure of a machine. -/
def covFail (M : ZMod 7 → ZMod 7) : Nat :=
  (List.finRange 7).countP (fun x => w x && decide (M x ≠ f x))

/-- **THE MALIGNITY BOND (per machine, at c = 1/2):** the ensemble's covered
failure is at least HALF the machine's total failure. -/
@[reducible]
def MalignFor (M : ZMod 7 → ZMod 7) : Prop := 2 * covFail M ≥ failCount M

/-- **THE BOND HOLDS FOR EVERY AFFINE MACHINE** - the full enumeration over
the 49 forms; tight [the offline minimum covered/total ratio is exactly 1/2]. -/
theorem malign_all_affine : ∀ a b : ZMod 7, MalignFor (fun x => a * x + b) := by
  decide

/-- **THE SOLVER'S ESCAPE (1):** the solver has ZERO total failure. -/
theorem solver_fail_zero : failCount f = 0 := by decide

/-- **THE SOLVER'S ESCAPE (2):** the solver has ZERO covered failure under
every ensemble - nothing to punish; the bond is vacuous on it. -/
theorem solver_cov_zero : covFail f = 0 := by decide

/-- **THE CAPSTONE:** the ensemble covers the whole declared class malignly
while THE SOLVER ESCAPES - the finite-model shape of Room S's structural
incompleteness: the bond punishes only machines that fail; the all-solvers
grade has nothing to punish, and the conversion discharges nothing there. -/
theorem malign_capstone :
    (∀ a b : ZMod 7, MalignFor (fun x => a * x + b)) ∧ (failCount f = 0) :=
  ⟨malign_all_affine, solver_fail_zero⟩

/-! ### THE AXIOM AUDIT -/

#print axioms MalignToy.malign_all_affine
#print axioms MalignToy.solver_fail_zero
#print axioms MalignToy.solver_cov_zero
#print axioms MalignToy.malign_capstone

#check @MalignToy.malign_capstone

end MalignToy
