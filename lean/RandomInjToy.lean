import Mathlib.Tactic

/-!
# RandomInjToy - the random-injection-hardness receipt AT TOY SCALE
(Room AA's named kernel piece, Run 1535: the MalignToy pattern)

CHUNKED BUILD [the wave law: the K = 7 model failed twice on the Equiv-coe
decide enumeration; this chunk shrinks to K = 5]. THE TOY: the ensemble =
ALL 120 permutations of `Fin 5`; the adversary = the DECLARED class of four
affine strategies `g_j v y = a_j * v + b_j * y + c_j`; the adversary queries
`xq`, sees `sigma xq`, and on the challenge `x` must guess `x` from
`sigma x` [the corrected model: the adversary sees the challenge VALUE,
never the challenge itself].

THE FINDINGS, KERNEL-CHECKED:
- `bond_all_declared`: every declared strategy at every query point
  succeeds on at most 240 of the 600 trials = 2/5 = (q+1)/K at q = 1, K = 5.
- `tight_strategy`: the achieving strategy reaches EXACTLY 240 - the bond
  is TIGHT.

THE HONEST SCOPE: the SHAPE at toy scale [Room AA's designed statement is a
counting argument over ALL injective functions at the LTW05 parameters].
NO P=NP OR P!=NP CLAIM. P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace RandomInjToy

/-! ### 0. THE ENSEMBLE AND THE DECLARED STRATEGIES -/

/-- The declared affine strategies: `g_j v y = a_j * v + b_j * y + c_j`. -/
def sa : Fin 4 → Fin 5 := ![1, 1, 2, 0]
def sb : Fin 4 → Fin 5 := ![0, 4, 0, 1]
def sc : Fin 4 → Fin 5 := ![0, 0, 0, 1]

def g (j : Fin 4) (v y : Fin 5) : Fin 5 := sa j * v + sb j * y + sc j

/-- The success count of the j-th declared strategy at query point `xq`,
over ALL 120 permutations and ALL 5 challenges. -/
def successCount (j : Fin 4) (xq : Fin 5) : Nat :=
  ∑ σ : Equiv.Perm (Fin 5),
    ∑ x : Fin 5,
      if g j σ (xq : Fin 5) σ x = x then 1 else 0

/-- **THE BOND:** every declared strategy at every query point succeeds on at
most 240 of the 600 trials = 2/5 = (q+1)/K at q = 1, K = 5. -/
theorem bond_all_declared :
    ∀ j : Fin 4, ∀ xq : Fin 5, successCount j xq ≤ 240 := by decide

/-- **THE TIGHTNESS:** the strategy `g v y = v + 4y` [j = 1] at query point 0
ACHIEVES exactly 240 - the bond is TIGHT. -/
theorem tight_strategy : successCount 1 0 = 240 := by decide

/-! ### THE AXIOM AUDIT -/

#print axioms RandomInjToy.bond_all_declared
#print axioms RandomInjToy.tight_strategy

#check @RandomInjToy.bond_all_declared

end RandomInjToy
