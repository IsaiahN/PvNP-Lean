/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC10 — the joint
  (#P-hardness + class identification): an exhibited poly-time TM-class
  model whose membership is computable-by-construction, closed under
  TierC9 rounding+patch by construction, with the settled #P-hardness
  wired as the one named sub-field.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC10Joint G` (the class identification `G ↔ ProgClass` ∧
  `SharpPHardCircuitCountP ProgClass`). Everything else is discharged.

  WHY THIS SHAPE: TierC7 refuted the TierC6 joint because the exhibited
  `StepClassK` swallows every cube-count function — its membership is
  poly output bit-length, not poly-time computability, so ANY
  genuinely #P-complete family is a member and the hardness conjunct
  is model-false. The class in this file is instead a
  poly-time-program class: membership is `∃ program, eval p = est`,
  where the programs are combinators (konst / id / succ / add / mul /
  two finite branches) with step costs computed structurally. There
  is no generic membership proof for an arbitrary count function —
  writing a program for a genuinely #P-complete count family IS the
  open field, so the swallow does not carry over. This is the runtime
  half + procedural half of "genuine poly-time TM class" made
  constitutive: the step count is not a free witness (contrast
  TierC6/TierC7), it is the program's own cost.

  What is discharged here:

  1. THE CLASS MODEL: `PolyProg` (7 combinators), `PolyProg.eval`,
     `PolyProg.cost`, and `ProgClass est := ∃ p, ∀ n, est n = p.eval n`.
     Payment (`Nat.log 2 (p.eval n) ≤ p.cost n`, `PolyProg.eval_payment`)
     and poly-boundedness (`PolyProg.eval_cost_poly`) are proved for
     every program by induction — no hypothesis, no unary charge
     (contrast `toyCost`): `id` charges `n+1` where `toyCost` charges
     the output magnitude.
  2. THE HONESTY WIRING: every `ProgClass` estimator has poly
     bit-length (`progClass_bitLenPoly`), so `ProgClass` is
     binary-runtime adequate (`progClass_adequate`) and
     `runtimeOfClass ProgClass` is honest (TierC4, replayed as
     `progClass_honest`). The sanity members (`progClass_konst`,
     `progClass_id`, `progClass_square`) show the class contains real
     computed programs and is not the empty class.
  3. ROUNDING+PATCH CLOSURE BY CONSTRUCTION
     (`progClass_roundPatchClosure`): `ProgClass` estimators are
     integer-valued, so for `n ≥ 2` the TierC9 rounding is the
     identity (`⌊m + 1/2⌋₊ = m`), and at `n ≤ 1` the patch constants
     `⌊admCircuit 0⌋₊`, `⌊admCircuit 1⌋₊` are carried as `konst`
     programs. The patched estimator is therefore the eval of an
     explicit program (`jz`-`jo`-`konst` around `p`) — the closure is
     a construction, discharged, not hypothesized.
  4. THE SHARP INDEX AT THE EXHIBITED CLASS: for `1 ≤ K`,
     `DetAddTiedField K ProgClass ↔ SharpPHardCircuitCountP ProgClass`
     (`detAddTiedField_iff_sharpP_progClass`, via TierC9's iff at
     `P := ProgClass` with the discharged closure).
  5. THE #P-HARDNESS WIRING (discharged form): non-membership of any
     `adm` in `ProgClass` gives tied exact hardness at
     `runtimeOfClass ProgClass` (`not_progClass_imp_tiedHardness`,
     the `2^n`-defeat of TierC6's witness-free branch) and hence
     `CircuitCountTiedHardness` (`circuitCountTiedHardness_of_notProgClass`).
     Carried for the candidate genuinely #P-complete shape
     `TierC7.admSharp C` plus the cited Mint56 `CnfCountingReductionChain`
     (`admSharp_consumption`).
  6. THE JOINT (named sub-field, never inhabited here):
     `TierC10Joint G := (∀ est, G est ↔ ProgClass est) ∧
     SharpPHardCircuitCountP ProgClass` — the class identification of
     the external Turing-machine class `G` with the exhibited program
     class, and settled #P-hardness of circuit counting relative to
     it. Its consumption is discharged (`joint_consumption`): it gives
     `DetAddTiedField K ProgClass`, `CircuitCountTiedHardness
     admCircuit K`, and tied hardness at the exhibited runtime.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is
  edited. The Mint56 cited fields (`CnfCountingReductionChain`) and
  the external TM class `G` are named, never inhabited.
-/
import FrontierTierC9

namespace FrontierTierC

namespace TierC10

open FrontierTierC.TierC9
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC1
open FrontierTierC.TierC7
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Log

/-- Binary length of a sum: `log₂ (a+b) ≤ log₂ a + log₂ b + 1`. -/
theorem log_add_le (a b : Nat) :
    Nat.log 2 (a + b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have g1 : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have g2 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : a + b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a + b < 2 ^ (Nat.log 2 a + 1) + 2 ^ (Nat.log 2 b + 1) :=
          Nat.add_lt_add h1 h2
      _ ≤ 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) + 2 ^ (Nat.log 2 a + Nat.log 2 b + 1) :=
          Nat.add_le_add g1 g2
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
          rw [show Nat.log 2 a + Nat.log 2 b + 2
              = (Nat.log 2 a + Nat.log 2 b + 1) + 1 from rfl, pow_succ]
          ring
  by_contra hcon
  push_neg at hcon
  have hle : 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) ≤ a + b :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hcon)
      (Nat.pow_log_le_self 2 (by omega))
  omega

/-- Binary length of a product: `log₂ (a·b) ≤ log₂ a + log₂ b + 1`. -/
theorem log_mul_le (a b : Nat) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have h4 : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
          mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
          rw [← pow_add]; ring_nf
  by_contra hcon
  push_neg at hcon
  have hle : 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) ≤ a * b :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hcon)
      (Nat.pow_log_le_self 2 (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)))
  omega

end Log

/-! ## The poly-time program model -/

/-- The program language: constants, the input itself, successor,
    addition, multiplication, and the two finite patch branches. The
    eval of every program is a polynomial function of `n` — bounded
    output size is part of the class, not a free step witness. -/
inductive PolyProg : Type where
  | konst : Nat → PolyProg
  | id : PolyProg
  | succ : PolyProg → PolyProg
  | add : PolyProg → PolyProg → PolyProg
  | mul : PolyProg → PolyProg → PolyProg
  | jz : PolyProg → PolyProg → PolyProg
  | jo : PolyProg → PolyProg → PolyProg

/-- Evaluation: the integer output of the program on input `n`. -/
def PolyProg.eval : PolyProg → Nat → Nat
  | .konst k, _ => k
  | .id, n => n
  | .succ p, n => p.eval n + 1
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n
  | .jz p q, n => if n = 0 then p.eval n else q.eval n
  | .jo p q, n => if n = 1 then p.eval n else q.eval n

/-- Step cost: computed structurally from the combinators (never a
    free witness) — it always pays the binary output length
    (`PolyProg.eval_payment`). -/
def PolyProg.cost : PolyProg → Nat → Nat
  | .konst k, _ => k + 1
  | .id, n => n + 1
  | .succ p, n => p.cost n + 1
  | .add p q, n => p.cost n + q.cost n + 1
  | .mul p q, n => p.cost n + q.cost n + 1
  | .jz p q, n => p.cost n + q.cost n + 1
  | .jo p q, n => p.cost n + q.cost n + 1

/-- PAYMENT (discharged by induction): every program pays its binary
    output length in its own step cost. -/
theorem PolyProg.eval_payment : ∀ (p : PolyProg) (n : Nat),
    Nat.log 2 (p.eval n) ≤ p.cost n := by
  intro p
  induction p with
  | konst k =>
      intro n
      show Nat.log 2 k ≤ k + 1
      have h := Nat.log_le_self 2 k
      omega
  | id =>
      intro n
      show Nat.log 2 n ≤ n + 1
      have h := Nat.log_le_self 2 n
      omega
  | succ p ih =>
      intro n
      show Nat.log 2 (p.eval n + 1) ≤ p.cost n + 1
      have h1 := log_add_le (p.eval n) 1
      have h2 := ih n
      simp at h1
      omega
  | add p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n + q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := log_add_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | mul p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n * q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := log_mul_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | jz p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 0 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      by_cases hn : n = 0
      · rw [if_pos hn]; have := ihp n; omega
      · rw [if_neg hn]; have := ihq n; omega
  | jo p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 1 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      by_cases hn : n = 1
      · rw [if_pos hn]; have := ihp n; omega
      · rw [if_neg hn]; have := ihq n; omega

/-- POLY-BOUNDEDNESS (discharged by induction): every program's eval
    and cost are bounded by `c · (n+1)^K` — the class is poly-time
    by construction. -/
theorem PolyProg.eval_cost_poly : ∀ (p : PolyProg),
    ∃ K c, ∀ n, p.eval n ≤ c * (n + 1) ^ K ∧ p.cost n ≤ c * (n + 1) ^ K := by
  intro p
  induction p with
  | konst k =>
      refine ⟨0, k + 1, fun n => ⟨by simp only [PolyProg.eval, pow_zero, mul_one]; omega,
        by simp only [PolyProg.cost, pow_zero, mul_one]; omega⟩⟩
  | id =>
      refine ⟨1, 1, fun n => ⟨by simp only [PolyProg.eval, pow_one, one_mul]; omega,
        by simp only [PolyProg.cost, pow_one, one_mul]; omega⟩⟩
  | succ p ih =>
      obtain ⟨K, c, hc⟩ := ih
      have hone : ∀ n : Nat, 1 ≤ (n + 1) ^ K := fun n => Nat.one_le_pow K (n + 1) (by omega)
      refine ⟨K, c + 1, fun n => ?_⟩
      have h1 := hc n
      have h2 := hone n
      have heq : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
      refine ⟨?_, ?_⟩
      · show p.eval n + 1 ≤ (c + 1) * (n + 1) ^ K
        rw [heq]; omega
      · show p.cost n + 1 ≤ (c + 1) * (n + 1) ^ K
        rw [heq]; omega
  | add p q ihp ihq =>
      obtain ⟨K1, c1, h1⟩ := ihp
      obtain ⟨K2, c2, h2⟩ := ihq
      refine ⟨max K1 K2, c1 + c2 + 1, fun n => ?_⟩
      have hP1 : (n + 1) ^ K1 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left K1 K2)
      have hP2 : (n + 1) ^ K2 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right K1 K2)
      have hone : 1 ≤ (n + 1) ^ (max K1 K2) := Nat.one_le_pow _ _ (by omega)
      have hsum : c1 * (n + 1) ^ K1 + c2 * (n + 1) ^ K2 + 1
          ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
        have hA : c1 * (n + 1) ^ K1 ≤ c1 * (n + 1) ^ (max K1 K2) :=
          Nat.mul_le_mul (le_refl c1) hP1
        have hB : c2 * (n + 1) ^ K2 ≤ c2 * (n + 1) ^ (max K1 K2) :=
          Nat.mul_le_mul (le_refl c2) hP2
        have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
            = c1 * (n + 1) ^ (max K1 K2) + c2 * (n + 1) ^ (max K1 K2)
              + 1 * (n + 1) ^ (max K1 K2) := by ring
        rw [heq]
        omega
      refine ⟨?_, ?_⟩
      · show p.eval n + q.eval n ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        have := Nat.add_le_add (h1 n).1 (h2 n).1
        omega
      · show p.cost n + q.cost n + 1 ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        have := Nat.add_le_add (h1 n).2 (h2 n).2
        omega
  | mul p q ihp ihq =>
      obtain ⟨K1, c1, h1⟩ := ihp
      obtain ⟨K2, c2, h2⟩ := ihq
      refine ⟨K1 + K2, (c1 + 1) * (c2 + 1), fun n => ?_⟩
      have hP1 : (n + 1) ^ K1 ≤ (n + 1) ^ (K1 + K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right K1 K2)
      have hP2 : (n + 1) ^ K2 ≤ (n + 1) ^ (K1 + K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left K2 K1)
      have hone : 1 ≤ (n + 1) ^ (K1 + K2) := Nat.one_le_pow _ _ (by omega)
      have hcc : c1 * c2 ≤ (c1 + 1) * (c2 + 1) :=
        Nat.mul_le_mul (Nat.le_succ c1) (Nat.le_succ c2)
      have hcs : c1 + c2 + 1 ≤ (c1 + 1) * (c2 + 1) := by
        have heq : (c1 + 1) * (c2 + 1) = c1 * c2 + (c1 + c2 + 1) := by ring
        rw [heq]; omega
      refine ⟨?_, ?_⟩
      · show p.eval n * q.eval n ≤ (c1 + 1) * (c2 + 1) * (n + 1) ^ (K1 + K2)
        calc p.eval n * q.eval n
            ≤ (c1 * (n + 1) ^ K1) * (c2 * (n + 1) ^ K2) :=
              Nat.mul_le_mul (h1 n).1 (h2 n).1
          _ = (c1 * c2) * ((n + 1) ^ K1 * (n + 1) ^ K2) := by ring
          _ = (c1 * c2) * (n + 1) ^ (K1 + K2) := by rw [← pow_add]
          _ ≤ ((c1 + 1) * (c2 + 1)) * (n + 1) ^ (K1 + K2) :=
              Nat.mul_le_mul hcc (le_refl _)
      · show p.cost n + q.cost n + 1 ≤ (c1 + 1) * (c2 + 1) * (n + 1) ^ (K1 + K2)
        have hA : p.cost n ≤ c1 * (n + 1) ^ (K1 + K2) :=
          (h1 n).2.trans (Nat.mul_le_mul (le_refl c1) hP1)
        have hB : q.cost n ≤ c2 * (n + 1) ^ (K1 + K2) :=
          (h2 n).2.trans (Nat.mul_le_mul (le_refl c2) hP2)
        have hS : c1 * (n + 1) ^ (K1 + K2) + c2 * (n + 1) ^ (K1 + K2) + 1
            ≤ ((c1 + 1) * (c2 + 1)) * (n + 1) ^ (K1 + K2) := by
          have heq : (c1 * (n + 1) ^ (K1 + K2)) + (c2 * (n + 1) ^ (K1 + K2))
              = (c1 + c2) * (n + 1) ^ (K1 + K2) := by ring
          have heq2 : ((c1 + 1) * (c2 + 1)) * (n + 1) ^ (K1 + K2)
              = (c1 + c2) * (n + 1) ^ (K1 + K2) + 1 * (n + 1) ^ (K1 + K2)
                + c1 * c2 * (n + 1) ^ (K1 + K2) := by ring
          rw [heq2]
          omega
        omega
  | jz p q ihp ihq =>
      obtain ⟨K1, c1, h1⟩ := ihp
      obtain ⟨K2, c2, h2⟩ := ihq
      refine ⟨max K1 K2, c1 + c2 + 1, fun n => ?_⟩
      have hP1 : (n + 1) ^ K1 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left K1 K2)
      have hP2 : (n + 1) ^ K2 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right K1 K2)
      have hone : 1 ≤ (n + 1) ^ (max K1 K2) := Nat.one_le_pow _ _ (by omega)
      have hbound : c1 * (n + 1) ^ K1 + c2 * (n + 1) ^ K2
          ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
        have hA : c1 * (n + 1) ^ K1 ≤ c1 * (n + 1) ^ (max K1 K2) :=
          Nat.mul_le_mul (le_refl c1) hP1
        have hB : c2 * (n + 1) ^ K2 ≤ c2 * (n + 1) ^ (max K1 K2) :=
          Nat.mul_le_mul (le_refl c2) hP2
        have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
            = c1 * (n + 1) ^ (max K1 K2) + c2 * (n + 1) ^ (max K1 K2)
              + 1 * (n + 1) ^ (max K1 K2) := by ring
        rw [heq]
        omega
      refine ⟨?_, ?_⟩
      · show (if n = 0 then p.eval n else q.eval n)
            ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        by_cases hn : n = 0
        · rw [if_pos hn]
          have hA : p.eval n ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
            have hAe : p.eval n ≤ c1 * (n + 1) ^ (max K1 K2) :=
              (h1 n).1.trans (Nat.mul_le_mul (le_refl c1) hP1)
            have hAe2 : c1 * (n + 1) ^ (max K1 K2) + 0
                ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
              have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
                  = c1 * (n + 1) ^ (max K1 K2) + (c2 + 1) * (n + 1) ^ (max K1 K2) := by ring
              rw [heq]
              have hnn : 0 ≤ (c2 + 1) * (n + 1) ^ (max K1 K2) := Nat.zero_le _
              omega
            omega
          exact hA
        · rw [if_neg hn]
          have hB : q.eval n ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
            have hBe : q.eval n ≤ c2 * (n + 1) ^ (max K1 K2) :=
              (h2 n).1.trans (Nat.mul_le_mul (le_refl c2) hP2)
            have hBe2 : c2 * (n + 1) ^ (max K1 K2) + 0
                ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
              have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
                  = c2 * (n + 1) ^ (max K1 K2) + (c1 + 1) * (n + 1) ^ (max K1 K2) := by ring
              rw [heq]
              have hnn : 0 ≤ (c1 + 1) * (n + 1) ^ (max K1 K2) := Nat.zero_le _
              omega
            omega
          exact hB
      · show p.cost n + q.cost n + 1 ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        have h1' := (h1 n).2
        have h2' := (h2 n).2
        have hsum : c1 * (n + 1) ^ K1 + c2 * (n + 1) ^ K2 + 1
            ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
          have hA : c1 * (n + 1) ^ K1 ≤ c1 * (n + 1) ^ (max K1 K2) :=
            Nat.mul_le_mul (le_refl c1) hP1
          have hB : c2 * (n + 1) ^ K2 ≤ c2 * (n + 1) ^ (max K1 K2) :=
            Nat.mul_le_mul (le_refl c2) hP2
          have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
              = c1 * (n + 1) ^ (max K1 K2) + c2 * (n + 1) ^ (max K1 K2)
                + 1 * (n + 1) ^ (max K1 K2) := by ring
          rw [heq]
          omega
        omega
  | jo p q ihp ihq =>
      obtain ⟨K1, c1, h1⟩ := ihp
      obtain ⟨K2, c2, h2⟩ := ihq
      refine ⟨max K1 K2, c1 + c2 + 1, fun n => ?_⟩
      have hP1 : (n + 1) ^ K1 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left K1 K2)
      have hP2 : (n + 1) ^ K2 ≤ (n + 1) ^ (max K1 K2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right K1 K2)
      have hone : 1 ≤ (n + 1) ^ (max K1 K2) := Nat.one_le_pow _ _ (by omega)
      refine ⟨?_, ?_⟩
      · show (if n = 1 then p.eval n else q.eval n)
            ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        by_cases hn : n = 1
        · rw [if_pos hn]
          have hAe : p.eval n ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
            have hAe1 : p.eval n ≤ c1 * (n + 1) ^ (max K1 K2) :=
              (h1 n).1.trans (Nat.mul_le_mul (le_refl c1) hP1)
            have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
                = c1 * (n + 1) ^ (max K1 K2) + (c2 + 1) * (n + 1) ^ (max K1 K2) := by ring
            rw [heq]
            have hnn : 0 ≤ (c2 + 1) * (n + 1) ^ (max K1 K2) := Nat.zero_le _
            omega
          exact hAe
        · rw [if_neg hn]
          have hBe : q.eval n ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
            have hBe1 : q.eval n ≤ c2 * (n + 1) ^ (max K1 K2) :=
              (h2 n).1.trans (Nat.mul_le_mul (le_refl c2) hP2)
            have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
                = c2 * (n + 1) ^ (max K1 K2) + (c1 + 1) * (n + 1) ^ (max K1 K2) := by ring
            rw [heq]
            have hnn : 0 ≤ (c1 + 1) * (n + 1) ^ (max K1 K2) := Nat.zero_le _
            omega
          exact hBe
      · show p.cost n + q.cost n + 1 ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
        have h1' := (h1 n).2
        have h2' := (h2 n).2
        have hsum : c1 * (n + 1) ^ K1 + c2 * (n + 1) ^ K2 + 1
            ≤ (c1 + c2 + 1) * (n + 1) ^ (max K1 K2) := by
          have hA : c1 * (n + 1) ^ K1 ≤ c1 * (n + 1) ^ (max K1 K2) :=
            Nat.mul_le_mul (le_refl c1) hP1
          have hB : c2 * (n + 1) ^ K2 ≤ c2 * (n + 1) ^ (max K1 K2) :=
            Nat.mul_le_mul (le_refl c2) hP2
          have heq : (c1 + c2 + 1) * (n + 1) ^ (max K1 K2)
              = c1 * (n + 1) ^ (max K1 K2) + c2 * (n + 1) ^ (max K1 K2)
                + 1 * (n + 1) ^ (max K1 K2) := by ring
          rw [heq]
          omega
        omega

/-! ## The exhibited poly-time class -/

/-- The exhibited poly-time class: estimators computed by a poly-time
    program from the language above. The procedural half of "genuine
    poly-time TM class" — membership carries a computable program,
    not a free step witness. -/
def ProgClass (est : Nat → ℝ) : Prop :=
  ∃ p : PolyProg, ∀ n, est n = (p.eval n : ℝ)

/-- Every `ProgClass` estimator has poly bit-length, from the program's
    own payment + poly cost (discharged). -/
theorem progClass_bitLenPoly {est : Nat → ℝ} (h : ProgClass est) :
    TierC4.BitLenPoly est := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨K, c, hc⟩ := p.eval_cost_poly
  refine ⟨c + 1, K, fun n => ?_⟩
  have hfloor : ⌊est n⌋₊ = p.eval n := by
    rw [hp n]; exact Nat.floor_natCast _
  have hone : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
  have heq : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
  have hpay := p.eval_payment n
  have hcost := (hc n).2
  show TierC4.bitLenOf est n ≤ (c + 1) * (n + 1) ^ K
  rw [TierC4.bitLenOf, hfloor, heq]
  omega

/-- The honesty wiring: `ProgClass` is binary-runtime adequate
    (TierC4's assumed hypothesis, discharged for the exhibited
    class). -/
theorem progClass_adequate : TierC4.BinaryRuntimeAdequate ProgClass :=
  fun _ h => progClass_bitLenPoly h

/-- … and `runtimeOfClass ProgClass` is honest (TierC4 replayed). -/
theorem progClass_honest : TierC3.TiedCostHonest (TierC4.runtimeOfClass ProgClass) :=
  TierC4.runtimeOfClass_honest ProgClass

/-- SANITY: the constant-zero estimator is a member (program `konst 0`). -/
theorem progClass_zero : ProgClass (fun _ => (0 : ℝ)) :=
  ⟨PolyProg.konst 0, fun _ => by norm_num [PolyProg.eval]⟩

/-- SANITY: the identity estimator is a member (program `id`). -/
theorem progClass_id : ProgClass (fun n => (n : ℝ)) :=
  ⟨PolyProg.id, fun _ => rfl⟩

/-- SANITY: the square estimator is a member (program `mul id id`). -/
theorem progClass_square : ProgClass (fun n => ((n * n : Nat) : ℝ)) :=
  ⟨PolyProg.mul PolyProg.id PolyProg.id, fun _ => rfl⟩

/-! ## Rounding+patch closure by construction -/

/-- Rounding an integer is the identity: `⌊m + 1/2⌋₊ = m`
    (the TierC9 `n ≥ 2` branch for `ProgClass` estimators, whose
    models are naturals). -/
theorem floor_nat_add_half (m : Nat) :
    ⌊((m : ℝ) + 1 / 2)⌋₊ = m := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) + 1 / 2 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [Nat.floor_eq_iff h0]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨by linarith, by linarith⟩

/-- The TierC9 patch constants are the floors of the exhibit's small
    values (the `konst` programs carrying them). -/
noncomputable def patchProg (p : PolyProg) : PolyProg :=
  PolyProg.jz (PolyProg.konst ⌊TierC4.admCircuit 0⌋₊)
    (PolyProg.jo (PolyProg.konst ⌊TierC4.admCircuit 1⌋₊) p)

/-- The exhibit at the small points is the cast of its floor
    (`bruteAccept (majPred n)`, TierC4). -/
theorem admCircuit_cast_floor (n : Nat) :
    TierC4.admCircuit n = ((⌊TierC4.admCircuit n⌋₊ : Nat) : ℝ) := by
  show ((FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred n) : Nat) : ℝ) = _
  rw [TierC4.admCircuit_floor]

/-- CLOSURE BY CONSTRUCTION (discharged): `ProgClass` is closed under
    TierC9 rounding+patch — the rounded estimator of a program
    estimator is the eval of the explicit patched program. -/
theorem progClass_roundPatchClosure (K : Nat) :
    TierC9.RoundPatchClosure K ProgClass := by
  intro est hest _
  obtain ⟨p, hp⟩ := hest
  refine ⟨patchProg p, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hr : TierC9.roundEst est 0 = TierC4.admCircuit 0 :=
      TierC9.roundEst_small est (by omega)
    rw [hr, admCircuit_cast_floor]
    rfl
  · by_cases hn1 : n = 1
    · subst hn1
      have hr : TierC9.roundEst est 1 = TierC4.admCircuit 1 :=
        TierC9.roundEst_small est (by omega)
      rw [hr, admCircuit_cast_floor]
      rfl
    · have hn2 : 2 ≤ n := by omega
      have hr : TierC9.roundEst est n =
          ((⌊est n + 1 / 2⌋₊ : Nat) : ℝ) := by
        unfold TierC9.roundEst
        rw [if_neg (by omega : ¬ n ≤ 1)]
      rw [hr, hp n, floor_nat_add_half]
      show ((p.eval n : Nat) : ℝ) = ((patchProg p).eval n : ℝ)
      unfold patchProg
      show ((p.eval n : Nat) : ℝ) =
        ((if n = 0 then (PolyProg.konst ⌊TierC4.admCircuit 0⌋₊).eval n
          else (PolyProg.jo (PolyProg.konst ⌊TierC4.admCircuit 1⌋₊) p).eval n : Nat) : ℝ)
      rw [if_neg hn0]
      show ((p.eval n : Nat) : ℝ) =
        ((if n = 1 then (PolyProg.konst ⌊TierC4.admCircuit 1⌋₊).eval n
          else p.eval n : Nat) : ℝ)
      rw [if_neg hn1]

/-- THE SHARP INDEX AT THE EXHIBITED CLASS (discharged iff for
    `1 ≤ K`): TierC9's sharp index instantiated at `ProgClass` — the
    rounding-closure hypothesis is discharged above, so the iff
    holds outright. -/
theorem detAddTiedField_iff_sharpP_progClass (K : Nat) (hK : 1 ≤ K) :
    TierC8.DetAddTiedField K ProgClass ↔
      TierC5.SharpPHardCircuitCountP ProgClass :=
  TierC9.detAddTiedField_iff_sharpP_of_roundClosure K hK ProgClass
    (progClass_roundPatchClosure K)

/-! ## The #P-hardness wiring (discharged form) -/

/-- Non-membership gives tied exact hardness at the exhibited runtime
    (the `2^n`-defeat, as in TierC6 — discharged). -/
theorem not_progClass_imp_tiedHardness (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ ProgClass adm) :
    TierC3.TiedExactHardness adm K (TierC4.runtimeOfClass ProgClass) := by
  rintro ⟨est, c, hcost, hexact⟩
  have hest : est = adm := funext hexact
  rw [hest] at hcost
  obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
  exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
    (TierC4.runtimeOfClass_ge_two_pow_of_notP ProgClass adm hSharp n)))

/-- TierC3's minimal sub-field from non-membership (discharged). -/
theorem circuitCountTiedHardness_of_notProgClass (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ ProgClass adm) :
    TierC3.CircuitCountTiedHardness adm K :=
  ⟨TierC4.runtimeOfClass ProgClass, TierC4.runtimeOfClass_honest ProgClass,
   not_progClass_imp_tiedHardness K adm hSharp⟩

/-- Consumption for the candidate genuinely #P-complete shape
    (`TierC7.admSharp C`): non-membership in `ProgClass` wires tied
    hardness plus the cited Maj-padding reduction chain. The settled
    #P-hardness fact itself is the named conjunct below, never
    inhabited. -/
theorem admSharp_consumption (K : Nat) (C : ∀ n, Cube n → Bool)
    (hSharp : ¬ ProgClass (TierC7.admSharp C))
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness (TierC7.admSharp C) K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨circuitCountTiedHardness_of_notProgClass K (TierC7.admSharp C) hSharp, hChain⟩

/-! ## The joint: class identification ∧ settled #P-hardness -/

/-- THE ONE NAMED SUB-FIELD: the external Turing-machine class `G` is
    the exhibited poly-time program class (class identification), and
    circuit counting is #P-hard relative to it (settled #P-hardness of
    circuit counting — Valiant/#SAT, external mathematics). Never
    inhabited here. -/
def TierC10Joint (G : (Nat → ℝ) → Prop) : Prop :=
  (∀ est, G est ↔ ProgClass est) ∧ TierC5.SharpPHardCircuitCountP ProgClass

/-- CONSUMPTION (discharged): the joint yields the tied approximate
    field at the exhibited class (`DetAddTiedField K ProgClass`), via
    the sharp index and the hardness conjunct. -/
theorem joint_consumption_detAdd (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC10Joint G) :
    TierC8.DetAddTiedField K ProgClass :=
  (detAddTiedField_iff_sharpP_progClass K hK).mpr hJoint.2

/-- The joint yields `CircuitCountTiedHardness` of the exhibit (via
    the forward direction of the sharp index). -/
theorem joint_consumption_circuit (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC10Joint G) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  TierC8.detAddTiedField_imp_circuitCountTiedHardness K ProgClass
    (joint_consumption_detAdd K hK G hJoint)

/-- The joint yields tied hardness at the exhibited runtime. -/
theorem joint_consumption_tied (K : Nat) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC10Joint G) :
    TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass ProgClass) :=
  TierC5.sharpP_imp_tiedHardness K ProgClass hJoint.2

/-- Joint + candidate hardness + cited chain: the settled
    #P-hardness of the genuinely #P-complete family wired into
    TierC3's minimal sub-field (discharged consumption; the joint
    and chain inputs are named, never inhabited). -/
theorem joint_admSharp_consumption (K : Nat) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC10Joint G) (C : ∀ n, Cube n → Bool)
    (hSharp : ¬ ProgClass (TierC7.admSharp C))
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness (TierC7.admSharp C) K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  admSharp_consumption K C hSharp hChain

/-- Verdict record for TierC10: closure + sharp index + hardness
    wiring + joint consumption + sanity members. -/
theorem tierc10_verdict (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC10Joint G) :
    TierC9.RoundPatchClosure K ProgClass ∧
      (TierC8.DetAddTiedField K ProgClass ↔
        TierC5.SharpPHardCircuitCountP ProgClass) ∧
      TierC8.DetAddTiedField K ProgClass ∧
      TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  ⟨progClass_roundPatchClosure K,
   detAddTiedField_iff_sharpP_progClass K hK,
   joint_consumption_detAdd K hK G hJoint,
   joint_consumption_circuit K hK G hJoint⟩

#print axioms log_add_le
#print axioms log_mul_le
#print axioms PolyProg.eval_payment
#print axioms PolyProg.eval_cost_poly
#print axioms progClass_bitLenPoly
#print axioms progClass_adequate
#print axioms progClass_honest
#print axioms progClass_zero
#print axioms progClass_id
#print axioms progClass_square
#print axioms floor_nat_add_half
#print axioms admCircuit_cast_floor
#print axioms progClass_roundPatchClosure
#print axioms detAddTiedField_iff_sharpP_progClass
#print axioms not_progClass_imp_tiedHardness
#print axioms circuitCountTiedHardness_of_notProgClass
#print axioms admSharp_consumption
#print axioms joint_consumption_detAdd
#print axioms joint_consumption_circuit
#print axioms joint_consumption_tied
#print axioms joint_admSharp_consumption
#print axioms tierc10_verdict

end TierC10

end FrontierTierC
