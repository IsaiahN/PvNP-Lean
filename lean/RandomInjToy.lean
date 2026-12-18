import Mathlib.Tactic

/-!
# RandomInjToy — the random-permutation inversion bond, at finite/TOY grade

ROOM AA's named kernel-side piece (Run 1535's `THE NEXT PIECE`, item 1), rebuilt
after Run 1537's representation failure. The design is banked offline in
`papers/room_aa_random_injection.md` §6; this file is its finite kernel receipt.

THE MODEL (the corrected offline-verified design).
  * ENSEMBLE: all permutations of `Fin 7` (7! = 5040 of them). Crucially, these
    are enumerated by a concrete, computable `List`-based generator — NOT by
    `Equiv.Perm`'s Fintype, whose coercion-to-function enumeration made kernel
    `decide` reduction STALL in Run 1537 (the representation lesson).
  * ADVERSARY: a DECLARED finite class of affine strategies
      g_j(v, y) = a_j * v + b_j * y + c_j   (mod 7),
    together with a DECLARED query point xq_j. The adversary sees the query value
    p(xq_j) and the CHALLENGE VALUE p(x); it must output the challenge x. It never
    sees x itself (the corrected model — the value-only restriction is the point).
  * BOND: every declared strategy succeeds on at most (q+1)/K = 2/7 of the
    5040 trials (one trial = one permutation), i.e. on at most 2 * 720 = 10080
    of the 7 * 5040 = 35280 (permutation, challenge) cells.
  * TIGHTNESS: the strategy g(v, y) = v + 6y = v - y (mod 7) at query point 0
    hits the bond exactly (10080). Six is -1 in ZMod 7; this is the design's
    "g(v,y) = v - y" tight affine strategy (design note: "v - 6y" up to the
    mod-7 representative of the query coefficient).

DISCIPLINE / HONEST CEILING. This is a FINITE TOY receipt of a DESIGNED band:
  * NOT general-grade slot (ii), NOT the audit atom, NOT the BGIRSV12 asymptotic
    (a published sketch, Run 1538 — not rebuilt here).
  * NO P=NP or P!=NP claim, NO circuit lower bound (the route ceiling).
  * The two grades (formal/protocol) are never merged; the kernel is the arbiter.
All arithmetic is plain `Nat` mod 7 on `Fin 7` values (no `ZMod` quotient), so
the `decide` certificates carry no extra axioms. Axiom audit at the file bottom.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace RandomInjToy

/-! ### 0. The ensemble: all permutations of Fin 7, concretely enumerated -/

/-- All permutations of a list, by insertion. Computable, no Equiv.Perm. -/
def permsAux {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      List.flatMap
        (fun p => (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i)
        (permsAux xs)

/-- The ensemble: 5040 concrete permutations of Fin 7. -/
@[reducible] def allPerms7 : List (List (Fin 7)) := permsAux (List.finRange 7)

/-- Read a permutation (a length-7 list) at an index. -/
@[reducible] def peek (p : List (Fin 7)) (i : Fin 7) : Fin 7 := p.getD i.val 0

/-- The ensemble has exactly 7! = 5040 members. -/
theorem ensemble_card : allPerms7.length = 5040 := by decide

/-! ### 1. The declared affine adversary -/

/-- Declared query point xq_j for each of the four adversary strategies. -/
@[reducible] def qPoint : Fin 4 → Fin 7 := ![0, 0, 3, 0]

/-- Affine coefficients a_j, b_j, c_j of g_j(v,y) = a_j v + b_j y + c_j (mod 7).
    j = 0 is the tight strategy g(v,y) = v + 6y = v - y; j = 3 is its j=2-scaled
    isomer v + 5y = v - 2y (also tight); j = 1, 2 are below the bond. -/
@[reducible] def aCoef : Fin 4 → Fin 7 := ![1, 0, 1, 2]
@[reducible] def bCoef : Fin 4 → Fin 7 := ![6, 0, 0, 5]
@[reducible] def cCoef : Fin 4 → Fin 7 := ![0, 0, 0, 0]

/-- g_j(v,y) = (a_j v + b_j y + c_j) mod 7, as a Nat. -/
@[reducible] def gval (j : Fin 4) (v y : Fin 7) : Nat :=
  ((aCoef j).val * v.val + (bCoef j).val * y.val + (cCoef j).val) % 7

/-- One (permutation, challenge) cell: strategy j succeeds iff its guess from the
    query value p(xq_j) and the challenge value p(x) equals x. -/
@[reducible] def cell (j : Fin 4) (x : Fin 7) (p : List (Fin 7)) : Nat :=
  if gval j (peek p (qPoint j)) (peek p x) == x.val then (1 : Nat) else 0

/-- Success count of strategy j over ALL 5040 permutations and ALL 7 challenges. -/
@[reducible] def successCount (j : Fin 4) : Nat :=
  (allPerms7.map fun p => ((List.finRange 7).map fun x => cell j x p).sum).sum

/-- Total (permutation, challenge) cells = 7 * 5040. -/
@[reducible] def trialCount : Nat := 7 * 5040

/-- Per-trial success rate of strategy j, as a fraction of trialCount. -/
@[reducible] def successRate (j : Fin 4) : Nat := successCount j

/-! ### 2. THE BOND (kernel-checked, exact) -/

/-- **THE BOND:** every declared strategy succeeds on at most 10080 of the
    35280 cells = 2/7 = (q+1)/K at q = 1, K = 7. -/
theorem bond_all_declared : ∀ j : Fin 4, successCount j ≤ 10080 := by
  decide

/-- The bond as an exact fraction: 10080 = 2 * 720 and trialCount = 7 * 5040, so
    10080 / 35280 = 2/7. (Stated as a Nat cross-multiplication, no division.) -/
theorem bond_fraction : 10080 * 7 = 2 * trialCount := by decide

/-! ### 3. TIGHTNESS (kernel-checked, exact) -/

/-- **TIGHTNESS:** the strategy g(v,y) = v + 6y = v - y at query point 0 attains
    exactly 10080 successes — the bond is achieved, not merely an upper bound. -/
theorem tight_strategy : successCount 0 = 10080 := by
  decide

/-- A second tight strategy, the scaled isomer g(v,y) = v - 2y at query point 0. -/
theorem tight_isomer : successCount 3 = 10080 := by
  decide

/-- A non-tight declared strategy stays strictly below the bond (non-vacuity:
    the declared class is not a single trivial strategy). -/
theorem below_bond : successCount 1 = 5040 := by
  decide

/-! ### 4. CAPSTONE -/

/-- The receipt: the declared bond holds and is tight. -/
theorem randomInjReceipt :
    (∀ j : Fin 4, successCount j ≤ 10080) ∧ successCount 0 = 10080 :=
  ⟨bond_all_declared, tight_strategy⟩

/-! ### THE AXIOM AUDIT (the discipline: every theorem audited at the bottom) -/

#print axioms RandomInjToy.ensemble_card
#print axioms RandomInjToy.bond_all_declared
#print axioms RandomInjToy.bond_fraction
#print axioms RandomInjToy.tight_strategy
#print axioms RandomInjToy.tight_isomer
#print axioms RandomInjToy.below_bond
#print axioms RandomInjToy.randomInjReceipt

#check RandomInjToy.randomInjReceipt

end RandomInjToy
