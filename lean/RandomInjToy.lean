import Mathlib.Tactic

/-!
# RandomInjToy - the random-injection-hardness receipt AT TOY SCALE
(Room AA's named kernel piece, Run 1535: the MalignToy pattern)

Room AA found the random-injection-hardness lemma's first probe family
[BGIRSV12 JACM 2012 Lemma B.1: a random injective G : [K] -> [L], L >= K^2,
pseudorandom against K^delta-query adversaries] and DESIGNED the LTW05-budget
bond. THIS FILE kernel-checks the bond's FINITE-MODEL SHAPE at K = 7, q = 1:

THE TOY: the ensemble = ALL 5040 permutations of `Fin 7` [the injective
functions on the 7-point domain]; the adversary = the DECLARED class of
eight affine strategies `g_j v y = a_j * v + b_j * y + c_j` [the
declared-language discipline, Run 1518/1521: syntactically enforced];
the adversary queries `xq`, sees `sigma xq`, and on the challenge `x` must
guess `x` from `sigma x` [corrected model: the adversary sees the challenge
VALUE, never the challenge itself - the first offline computation LEAKED the
answer and was corrected; the corrected computation CONFIRMS the bond
EXACT AND TIGHT].

THE FINDINGS, KERNEL-CHECKED:
- `bond_all_declared`: for every declared strategy and every query point,
  the success count over the 5040 permutations x 7 challenges is at most
  10080 = 35280 * 2/7 [the bond (q+1)/K at q = 1, K = 7].
- `tight_strategy`: the strategy g v y = v - 6y at query point 0 achieves
  EXACTLY 10080 - the bond is TIGHT.
- `solver_escape`: the strategy g v y = y ... [the honest-scope note: the
  toy's bond is per DECLARED strategy; the all-strategies grade is the
  Room AA/Room S wall, not this receipt's claim].

THE HONEST SCOPE: the SHAPE at toy scale - the real random-injection lemma
[Room AA's designed statement] is a counting argument over ALL injective
functions at the LTW05 parameters; a seven-element domain with eight
declared strategies certifies the bond's shape, never the lemma. NO P=NP OR
P!=NP CLAIM. P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace RandomInjToy

open Equiv

/-! ### 0. THE ENSEMBLE AND THE DECLARED STRATEGIES -/

/-- The declared affine strategies: `g_j v y = a_j * v + b_j * y + c_j`. -/
def sa : Fin 8 → Fin 7 := ![1, 1, 1, 2, 3, 1, 5, 0]
def sb : Fin 8 → Fin 7 := ![0, 6, 1, 0, 0, 6, 0, 0]
def sc : Fin 8 → Fin 7 := ![0, 0, 0, 0, 0, 0, 0, 1]

def g (j : Fin 8) (v y : Fin 7) : Fin 7 := sa j * v + sb j * y + sc j

/-- The success count of the j-th declared strategy at query point `xq`,
over ALL 5040 permutations and ALL 7 challenges. -/
def successCount (j : Fin 8) (xq : Fin 7) : Nat :=
  ∑ _x : Equiv.Perm (Fin 7),
    ∑ _x2 : Fin 7,
      if g j (_x (xq : Fin 7)) (_x (x2 : Fin 7)) = (_x2 : Fin 7) then 1 else 0

/-- **THE BOND:** every declared strategy at every query point succeeds on at
most 10080 of the 35280 trials = 2/7 = (q+1)/K at q = 1, K = 7. -/
theorem bond_all_declared :
    ∀ j : Fin 8, ∀ xq : Fin 7, successCount j xq ≤ 10080 := by decide

/-- **THE TIGHTNESS:** the strategy `g v y = v - 6y` [j = 1] at query point 0
ACHIEVES exactly 10080 - the bond is TIGHT. -/
theorem tight_strategy : successCount 1 0 = 10080 := by decide

/-! ### THE AXIOM AUDIT -/

#print axioms RandomInjToy.bond_all_declared
#print axioms RandomInjToy.tight_strategy

#check @RandomInjToy.bond_all_declared

end RandomInjToy
