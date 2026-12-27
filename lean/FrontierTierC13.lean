/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC13 — attempt `TierC12Exp G`:
  the value-faithful class identification (Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC13Sharp` (genuine #P-hardness relative to the new class).
  Everything else is discharged.

  WHAT TIERC12 LEFT: `TierC11ID G` (G ↔ ProgClass) is refuted modulo
  `TierC12Exp G := G (n ↦ 2^(n-1))`, because `ProgClass` is
  polynomial-*valued* (`PolyProg.eval_cost_poly`): its evals are
  poly-bounded, so it cannot even express exponential values, although
  `2^(n-1)` has polynomial output bit-length (TierC12
  `expEst_bitLenPoly`) and is in genuine FP. The faithful next step is
  therefore a class model that is faithful in *bit-length* rather than
  in *value*: poly output bit-length, exponential values allowed.

  THE MODEL (`BitProg` / `BitProgClass`, this file): `BitProg` extends
  TierC10's `PolyProg` with two combinators:
  * `pred p` — eval `p.eval n - 1`, cost `p.cost n + 1`;
  * `pow2 p` — eval `2 ^ p.eval n`, cost `p.cost n + p.eval n + 1`.
  The `pow2` cost charges the output bit-length (`2^k` needs `k+1`
  binary digits), so payment holds by induction
  (`BitProg.eval_payment`: `Nat.log 2 (p.eval n) ≤ p.cost n`). The class
  is then the *poly-cost* part of the language:
  `BitProgClass est := ∃ p, (∀ n, est n = (p.eval n : ℝ)) ∧
  ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K`.
  The poly-cost conjunct is load-bearing: `pow2 (pow2 id)` computes
  `2^(2^n)`, whose output bit-length `2^n` is exponential, so its cost
  is not poly-bounded and it is *not* a member — exactly as in genuine
  FP, where output bit-length must be polynomial. In contrast
  `pow2 (pred id)` computes `2^(n-1)` at cost `2n+2`, so `expEst` *is*
  a member (`bitProgClass_expEst`): the value-faithful class contains
  the witness that refuted `ProgClass`.

  WHAT IS DISCHARGED HERE:
  1. THE MODEL + PAYMENT + BIT-LENGTH (by induction, no hypothesis).
  2. VALUE-FAITHFULNESS: `expEst ∈ BitProgClass` (the TierC12Exp
     witness), the sanity members (`konst 0`, `id`, square), and the
     class is provably *not* poly-valued (`bitProgClass_exp_not_polyValued`):
     the TierC12 necessary condition `id_imp_polyValued` does not apply
     to this identification — it cannot be refuted by that growth argument.
  3. HONESTY WIRING: every `BitProgClass` estimator has poly bit-length
     (`bitProgClass_bitLenPoly`, from payment + poly cost), hence
     `BitProgClass` is binary-runtime adequate
     (`bitProgClass_adequate`) and `runtimeOfClass BitProgClass` is
     honest (`bitProgClass_honest`). The exhibit `admCircuit` also has
     poly bit-length (TierC4, replayed), so — as in TierC4 — hardness
     cannot come from output size, only from non-computability.
  4. ROUNDING+PATCH CLOSURE BY CONSTRUCTION
     (`bitProgClass_roundPatchClosure`): `BitProgClass` estimators are
     Nat-cast, so rounding is the identity for `n ≥ 2` and the patched
     estimator is the eval of the explicit `jz`-`jo`-`konst` program,
     whose cost is poly-bounded from the original program's bound.
  5. THE SHARP INDEX (discharged iff): for `1 ≤ K`,
     `DetAddTiedField K BitProgClass ↔ SharpP BitProgClass`
     (`detAddTiedField_iff_sharpP_bitProgClass`, via TierC9 with the
     discharged closure).
  6. THE IDENTIFICATION + JOINT: `TierC13ID G := ∀ est, G est ↔
     BitProgClass est` discharges the TierC12Exp compatibility: it
     *forces* `G expEst` (`id13_imp_exp`), the opposite of the TierC12
     forcing. The joint `TierC13Joint G := TierC13ID G ∧ TierC13Sharp`
     consumes to the tied field, `CircuitCountTiedHardness` and the
     restricted trichotomy (`trichotomy_of_joint`).

  THE ONE NAMED SUB-FIELD: `TierC13Sharp := SharpPHardCircuitCountP
  BitProgClass` — i.e. `¬ BitProgClass admCircuit`, settled #P-hardness
  of circuit counting relative to the value-faithful class. This is a
  genuine external fact (for `ProgClass` it was a growth triviality,
  TierC11; the growth proof is dead here by construction — the class
  permits exponential values), and it is named, never inhabited here.
  With it, the joint gives the full TierC chain; without it, nothing in
  this loop claims #P-hardness. The external TM class `G` and the Mint56
  cited fields are likewise named, never inhabited.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC12

namespace FrontierTierC

namespace TierC13

open FrontierTierC.TierC12
open FrontierTierC.TierC10
open FrontierTierC.TierC9
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierTierC.TierC8
open FrontierB3bMint.Mint56

/-! ## The bit-length-faithful program model -/

/-- The program language: TierC10's `PolyProg` combinators plus
    `pred` (predecessor) and `pow2` (exponentiation to base 2). The
    `pow2` combinator is what makes the class value-faithful: it
    produces exponential values at bit-length cost. -/
inductive BitProg : Type where
  | konst : Nat → BitProg
  | id : BitProg
  | succ : BitProg → BitProg
  | add : BitProg → BitProg → BitProg
  | mul : BitProg → BitProg → BitProg
  | jz : BitProg → BitProg → BitProg
  | jo : BitProg → BitProg → BitProg
  | pred : BitProg → BitProg
  | pow2 : BitProg → BitProg

/-- Evaluation: the integer output of the program on input `n`. -/
def BitProg.eval : BitProg → Nat → Nat
  | .konst k, _ => k
  | .id, n => n
  | .succ p, n => p.eval n + 1
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n
  | .jz p q, n => if n = 0 then p.eval n else q.eval n
  | .jo p q, n => if n = 1 then p.eval n else q.eval n
  | .pred p, n => p.eval n - 1
  | .pow2 p, n => 2 ^ p.eval n

/-- Step cost: computed structurally from the combinators (never a
    free witness). `pow2 p` charges `p.eval n` — the binary output
    length of `2 ^ p.eval n` — so the charge always pays the output
    bit-length (`BitProg.eval_payment`). -/
def BitProg.cost : BitProg → Nat → Nat
  | .konst k, _ => k + 1
  | .id, n => n + 1
  | .succ p, n => p.cost n + 1
  | .add p q, n => p.cost n + q.cost n + 1
  | .mul p q, n => p.cost n + q.cost n + 1
  | .jz p q, n => p.cost n + q.cost n + 1
  | .jo p q, n => p.cost n + q.cost n + 1
  | .pred p, n => p.cost n + 1
  | .pow2 p, n => p.cost n + p.eval n + 1

/-- PAYMENT (discharged by induction): every program pays its binary
    output length in its own step cost — including `pow2`, whose cost
    charges the exponent (the bit-length of its output). -/
theorem BitProg.eval_payment : ∀ (p : BitProg) (n : Nat),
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
      have h1 := TierC10.log_add_le (p.eval n) 1
      have h2 := ih n
      simp at h1
      omega
  | add p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n + q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := TierC10.log_add_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | mul p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n * q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := TierC10.log_mul_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | jz p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 0 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      split_ifs with hn
      · have := ihp n; omega
      · have := ihq n; omega
  | jo p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 1 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      split_ifs with hn
      · have := ihp n; omega
      · have := ihq n; omega
  | pred p ih =>
      intro n
      show Nat.log 2 (p.eval n - 1) ≤ p.cost n + 1
      have hmono : Nat.log 2 (p.eval n - 1) ≤ Nat.log 2 (p.eval n) :=
        Nat.log_mono_right (Nat.sub_le _ _)
      have h2 := ih n
      omega
  | pow2 p ih =>
      intro n
      show Nat.log 2 (2 ^ p.eval n) ≤ p.cost n + p.eval n + 1
      have hlog : Nat.log 2 (2 ^ p.eval n) = p.eval n :=
        Nat.log_pow (by norm_num) _
      omega

/-! ## The exhibited value-faithful class -/

/-- The exhibited bit-length-faithful poly-time class: estimators
    computed by a `BitProg` whose honest (bit-length) cost is
    poly-bounded. The poly-cost conjunct excludes `pow2 (pow2 id)`
    (exponential output bit-length), exactly as genuine FP does. -/
def BitProgClass (est : Nat → ℝ) : Prop :=
  ∃ p : BitProg, (∀ n, est n = (p.eval n : ℝ)) ∧
    ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K

/-- Every `BitProgClass` estimator has poly bit-length, from the
    program's own payment + poly cost (discharged). -/
theorem bitProgClass_bitLenPoly {est : Nat → ℝ} (h : BitProgClass est) :
    TierC4.BitLenPoly est := by
  obtain ⟨p, hp, K, c, hc⟩ := h
  refine ⟨c + 1, K, fun n => ?_⟩
  have hfloor : ⌊est n⌋₊ = p.eval n := by
    rw [hp n]; exact Nat.floor_natCast _
  have hone : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
  have heq : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
  have hpay := p.eval_payment n
  have hcost := hc n
  show TierC4.bitLenOf est n ≤ (c + 1) * (n + 1) ^ K
  rw [TierC4.bitLenOf, hfloor, heq]
  omega

/-- The honesty wiring: `BitProgClass` is binary-runtime adequate
    (TierC4's hypothesis, discharged for the exhibited class). -/
theorem bitProgClass_adequate : TierC4.BinaryRuntimeAdequate BitProgClass :=
  fun _ h => bitProgClass_bitLenPoly h

/-- … and `runtimeOfClass BitProgClass` is honest (TierC4 replayed). -/
theorem bitProgClass_honest : TierC3.TiedCostHonest (TierC4.runtimeOfClass BitProgClass) :=
  TierC4.runtimeOfClass_honest BitProgClass

/-! ## Value-faithfulness: the TierC12Exp witness is a member -/

/-- The program for the witness: `pow2 (pred id)` computes
    `n ↦ 2 ^ (n - 1)` — writing `1` followed by `n-1` zeros, `n`
    bit-writes. -/
def expProg : BitProg := BitProg.pow2 (BitProg.pred BitProg.id)

theorem expProg_eval (n : Nat) : expProg.eval n = 2 ^ (n - 1) := rfl

theorem expProg_cost_poly : ∃ K c, ∀ n, expProg.cost n ≤ c * (n + 1) ^ K := by
  refine ⟨1, 3, fun n => ?_⟩
  show expProg.cost n ≤ 3 * (n + 1) ^ 1
  have h : expProg.cost n = (n + 2) + (n - 1) + 1 := rfl
  rw [h, pow_one]
  omega

/-- THE WITNESS IS A MEMBER: `expEst = n ↦ 2^(n-1)` (TierC12's
    `expEst`) is in `BitProgClass` — the class is value-faithful where
    `ProgClass` was not. -/
theorem bitProgClass_expEst : BitProgClass TierC12.expEst := by
  refine ⟨expProg, fun n => ?_, expProg_cost_poly⟩
  show TierC12.expEst n = (expProg.eval n : ℝ)
  rw [TierC12.expEst, expProg_eval n]

/-- SANITY: the constant-zero estimator is a member (program `konst 0`). -/
theorem bitProgClass_zero : BitProgClass (fun _ => (0 : ℝ)) := by
  refine ⟨BitProg.konst 0, fun _ => by norm_num [BitProg.eval], 0, 1, fun n => ?_⟩
  show (BitProg.konst 0).cost n ≤ 1 * (n + 1) ^ 0
  simp [BitProg.cost]

/-- SANITY: the identity estimator is a member (program `id`). -/
theorem bitProgClass_id : BitProgClass (fun n => (n : ℝ)) := by
  refine ⟨BitProg.id, fun _ => rfl, 1, 1, fun n => ?_⟩
  show (BitProg.id).cost n ≤ 1 * (n + 1) ^ 1
  simp [BitProg.cost]

/-- SANITY: the square estimator is a member (program `mul id id`). -/
theorem bitProgClass_square : BitProgClass (fun n => ((n * n : Nat) : ℝ)) := by
  refine ⟨BitProg.mul BitProg.id BitProg.id, fun _ => rfl, 1, 3, fun n => ?_⟩
  show (BitProg.mul BitProg.id BitProg.id).cost n ≤ 3 * (n + 1) ^ 1
  simp [BitProg.cost]
  omega

/-- The class is provably NOT polynomial-valued: the member `expEst`
    has exponential values (floor `2^(n-1)`), so no poly bound holds
    for it. The TierC12 necessary condition is thereby escaped — the
    growth refutation cannot be replayed against this class. -/
theorem bitProgClass_exp_not_polyValued :
    ¬ ∃ K c, ∀ n, ⌊TierC12.expEst n⌋₊ ≤ c * (n + 1) ^ K := by
  rintro ⟨K, c, hc⟩
  obtain ⟨m, hm⟩ := TierC3.exists_pow_gt_mul K (c * 2 ^ K)
  have hbound := hc (m + 1)
  have hfloor : ⌊TierC12.expEst (m + 1)⌋₊ = 2 ^ m := by
    show ⌊((2 ^ (m + 1 - 1) : Nat) : ℝ)⌋₊ = 2 ^ m
    rw [Nat.add_sub_cancel]; exact Nat.floor_natCast _
  rw [hfloor] at hbound
  have hle : (m + 2) ^ K ≤ 2 ^ K * (m + 1) ^ K := by
    have h1 : m + 2 ≤ 2 * (m + 1) := by omega
    calc (m + 2) ^ K ≤ (2 * (m + 1)) ^ K := Nat.pow_le_pow_left h1 K
      _ = 2 ^ K * (m + 1) ^ K := by rw [mul_pow]
  have h2 : c * (m + 2) ^ K ≤ (c * 2 ^ K) * (m + 1) ^ K := by
    calc c * (m + 2) ^ K ≤ c * (2 ^ K * (m + 1) ^ K) :=
          Nat.mul_le_mul (le_refl c) hle
      _ = (c * 2 ^ K) * (m + 1) ^ K := by ring
  have h3 : (m + 1) + 1 = m + 2 := by ring
  rw [h3] at hbound
  omega

/-- No bit-length obstruction for the exhibit either (replayed from
    TierC4): `admCircuit` has poly bit-length, so (as in TierC4) any
    hardness of `admCircuit` relative to this class would have to come
    from non-computability, not from output size. -/
theorem admCircuit_bitLenPoly : TierC4.BitLenPoly TierC4.admCircuit :=
  TierC4.admCircuit_bitLenPoly

/-! ## Rounding+patch closure by construction -/

/-- The TierC9 patch constants are the floors of the exhibit's small
    values (the `konst` programs carrying them) — the `BitProg`
    analogue of TierC10's `patchProg`. -/
noncomputable def patchBitProg (p : BitProg) : BitProg :=
  BitProg.jz (BitProg.konst ⌊TierC4.admCircuit 0⌋₊)
    (BitProg.jo (BitProg.konst ⌊TierC4.admCircuit 1⌋₊) p)

theorem patchBitProg_cost_le (p : BitProg) (K c : Nat)
    (hc : ∀ n, p.cost n ≤ c * (n + 1) ^ K) (n : Nat) :
    (patchBitProg p).cost n ≤
      (c + ⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K := by
  have hcost := hc n
  have hone : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
  have heq : (patchBitProg p).cost n =
      p.cost n + (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) := by
    simp only [patchBitProg, BitProg.cost]; omega
  have hA : (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) ≤
      (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K := by
    calc (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4)
        = (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * 1 := by
          rw [mul_one]
      _ ≤ (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K :=
          Nat.mul_le_mul (le_refl _) hone
  rw [heq]
  have hsum : p.cost n +
      (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4)
      ≤ c * (n + 1) ^ K +
        (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K := by
    omega
  have hfin : c * (n + 1) ^ K +
        (⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K =
      (c + ⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4) * (n + 1) ^ K := by
    ring
  rw [hfin] at hsum
  exact hsum

/-- CLOSURE BY CONSTRUCTION (discharged): `BitProgClass` is closed
    under TierC9 rounding+patch — the rounded estimator of a program
    estimator is the eval of the explicit patched program, with
    poly-bounded cost. -/
theorem bitProgClass_roundPatchClosure (K : Nat) :
    TierC9.RoundPatchClosure K BitProgClass := by
  intro est hest _
  obtain ⟨p, hp, K', c, hc⟩ := hest
  refine ⟨patchBitProg p, fun n => ?_,
    K', c + ⌊TierC4.admCircuit 0⌋₊ + ⌊TierC4.admCircuit 1⌋₊ + 4,
    fun n => patchBitProg_cost_le p K' c hc n⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hr : TierC9.roundEst est 0 = TierC4.admCircuit 0 :=
      TierC9.roundEst_small est (by omega)
    rw [hr, TierC10.admCircuit_cast_floor]
    rfl
  · by_cases hn1 : n = 1
    · subst hn1
      have hr : TierC9.roundEst est 1 = TierC4.admCircuit 1 :=
        TierC9.roundEst_small est (by omega)
      rw [hr, TierC10.admCircuit_cast_floor]
      rfl
    · have hn2 : 2 ≤ n := by omega
      have hr : TierC9.roundEst est n =
          ((⌊est n + 1 / 2⌋₊ : Nat) : ℝ) := by
        unfold TierC9.roundEst
        rw [ite_eq_right (by omega : ¬ n ≤ 1)]
      rw [hr, hp n, TierC10.floor_nat_add_half]
      show ((p.eval n : Nat) : ℝ) = ((patchBitProg p).eval n : ℝ)
      unfold patchBitProg
      show ((p.eval n : Nat) : ℝ) =
        ((if n = 0 then (BitProg.konst ⌊TierC4.admCircuit 0⌋₊).eval n
          else (BitProg.jo (BitProg.konst ⌊TierC4.admCircuit 1⌋₊) p).eval n : Nat) : ℝ)
      rw [ite_eq_right hn0]
      show ((p.eval n : Nat) : ℝ) =
        ((if n = 1 then (BitProg.konst ⌊TierC4.admCircuit 1⌋₊).eval n
          else p.eval n : Nat) : ℝ)
      rw [ite_eq_right hn1]

/-- THE SHARP INDEX AT THE EXHIBITED CLASS (discharged iff for
    `1 ≤ K`): TierC9's sharp index instantiated at `BitProgClass` —
    the rounding-closure hypothesis is discharged above, so the iff
    holds outright. -/
theorem detAddTiedField_iff_sharpP_bitProgClass (K : Nat) (hK : 1 ≤ K) :
    TierC8.DetAddTiedField K BitProgClass ↔
      TierC5.SharpPHardCircuitCountP BitProgClass :=
  TierC9.detAddTiedField_iff_sharpP_of_roundClosure K hK BitProgClass
    (bitProgClass_roundPatchClosure K)

/-! ## The joint: identification with G ∧ genuine #P-hardness -/

/-- THE ONE NAMED SUB-FIELD: settled #P-hardness of circuit counting
    relative to the value-faithful class — `¬ BitProgClass admCircuit`.
    External mathematics (for `ProgClass` it was a growth triviality;
    here the growth argument is dead by construction). Never inhabited
    here. -/
def TierC13Sharp : Prop :=
  TierC5.SharpPHardCircuitCountP BitProgClass

/-- The class identification of the external Turing-machine class `G`
    with the value-faithful exhibited class. Never inhabited here. -/
def TierC13ID (G : (Nat → ℝ) → Prop) : Prop :=
  ∀ est, G est ↔ BitProgClass est

/-- The joint: the identification with `G` and genuine #P-hardness
    relative to the exhibited class. Never inhabited here. -/
def TierC13Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC13ID G ∧ TierC13Sharp

/-- CALIBRATION: the identification shape is inhabited at the exhibited
    class itself (the class is not self-refuting, unlike `ProgClass`
    under TierC12Exp). -/
theorem bitProgClass_id_self : TierC13ID BitProgClass :=
  fun _ => Iff.rfl

/-- The identification's necessary condition, discharged — and it is
    the *positive* `TierC12Exp` compatibility: the value-faithful
    identification forces `G` to contain the witness, it does not
    force its exclusion. -/
theorem id13_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC13ID G) :
    G TierC12.expEst :=
  (hID _).mpr bitProgClass_expEst

/-- … and `G` must contain the sanity members. -/
theorem id13_imp_zero (G : (Nat → ℝ) → Prop) (hID : TierC13ID G) :
    G (fun _ => (0 : ℝ)) := (hID _).mpr bitProgClass_zero

theorem id13_imp_id_prog (G : (Nat → ℝ) → Prop) (hID : TierC13ID G) :
    G (fun n => (n : ℝ)) := (hID _).mpr bitProgClass_id

theorem id13_imp_square (G : (Nat → ℝ) → Prop) (hID : TierC13ID G) :
    G (fun n => ((n * n : Nat) : ℝ)) := (hID _).mpr bitProgClass_square

/-- The joint residue, exactly: `TierC13Joint G ↔ TierC13ID G` modulo
    the named `TierC13Sharp` conjunct (TierC11's `joint_iff_id` shape,
    with the hardness conjunct now genuinely external). -/
theorem joint_iff_id_of_sharp (G : (Nat → ℝ) → Prop)
    (hSharp : TierC13Sharp) :
    TierC13Joint G ↔ TierC13ID G :=
  ⟨fun h => h.1, fun h => ⟨h, hSharp⟩⟩

/-- With the named `TierC13Sharp`, the identification gives the joint. -/
theorem id_sharp_imp_joint (G : (Nat → ℝ) → Prop)
    (hID : TierC13ID G) (hSharp : TierC13Sharp) :
    TierC13Joint G :=
  ⟨hID, hSharp⟩

/-- CONSUMPTION (discharged): the joint yields the tied approximate
    field at the exhibited class, via the sharp index and the named
    hardness conjunct. -/
theorem joint_consumption_detAdd (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC13Joint G) :
    TierC8.DetAddTiedField K BitProgClass :=
  (detAddTiedField_iff_sharpP_bitProgClass K hK).mpr hJoint.2

/-- The joint yields `CircuitCountTiedHardness` of the exhibit (via
    the forward direction of the sharp index). -/
theorem joint_consumption_circuit (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC13Joint G) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  TierC8.detAddTiedField_imp_circuitCountTiedHardness K BitProgClass
    (joint_consumption_detAdd K hK G hJoint)

/-- The joint yields tied hardness at the exhibited runtime. -/
theorem joint_consumption_tied (K : Nat) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC13Joint G) :
    TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass BitProgClass) :=
  TierC5.sharpP_imp_tiedHardness K BitProgClass hJoint.2

/-- The trichotomy composition at the exhibited class (the named
    `TierC13Sharp` discharged as a joint conjunct; the randomized and
    DET-ADD arms remain named hypotheses). -/
theorem trichotomy_of_joint (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC13Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass BitProgClass) K) :=
  TierC5.trichotomy_of_sharpP K ε BitProgClass hJoint.2 hRand hDet

/-- The cited Maj-padding reduction chain rides along with the joint
    (named chain, never inhabited). -/
theorem consume_chain_joint (K : Nat) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC13Joint G)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC5.consume_chain_of_sharpP K BitProgClass hJoint.2 hChain

/-- Verdict record for TierC13: value-faithfulness + honesty wiring +
    rounding closure + sharp index + identification compatibility +
    joint consumption. -/
theorem tierc13_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC13Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    BitProgClass TierC12.expEst ∧
      TierC4.BinaryRuntimeAdequate BitProgClass ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass BitProgClass) ∧
      TierC9.RoundPatchClosure K BitProgClass ∧
      (TierC8.DetAddTiedField K BitProgClass ↔
        TierC5.SharpPHardCircuitCountP BitProgClass) ∧
      TierC13ID G ∧
      G TierC12.expEst ∧
      TierC8.DetAddTiedField K BitProgClass ∧
      FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass BitProgClass) K) :=
  ⟨bitProgClass_expEst, bitProgClass_adequate, bitProgClass_honest,
   bitProgClass_roundPatchClosure K,
   detAddTiedField_iff_sharpP_bitProgClass K hK,
   hJoint.1, id13_imp_exp G hJoint.1,
   joint_consumption_detAdd K hK G hJoint,
   trichotomy_of_joint K ε G hJoint hRand hDet⟩

#print axioms BitProg.eval_payment
#print axioms bitProgClass_bitLenPoly
#print axioms bitProgClass_adequate
#print axioms bitProgClass_honest
#print axioms expProg_eval
#print axioms expProg_cost_poly
#print axioms bitProgClass_expEst
#print axioms bitProgClass_zero
#print axioms bitProgClass_id
#print axioms bitProgClass_square
#print axioms bitProgClass_exp_not_polyValued
#print axioms admCircuit_bitLenPoly
#print axioms patchBitProg_cost_le
#print axioms bitProgClass_roundPatchClosure
#print axioms detAddTiedField_iff_sharpP_bitProgClass
#print axioms bitProgClass_id_self
#print axioms id13_imp_exp
#print axioms id13_imp_zero
#print axioms id13_imp_id_prog
#print axioms id13_imp_square
#print axioms joint_iff_id_of_sharp
#print axioms id_sharp_imp_joint
#print axioms joint_consumption_detAdd
#print axioms joint_consumption_circuit
#print axioms joint_consumption_tied
#print axioms trichotomy_of_joint
#print axioms consume_chain_joint
#print axioms tierc13_verdict

end TierC13

end FrontierTierC
