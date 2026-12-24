/-
  Tier B (THR-THR) settlement mint, room frontierb3b_mint_31 (Stage 71).

  VERDICT: REFUTED + CORRECTED (root cause verified in the kernel).

  Root cause (VERIFIED, kernel-checked): `sizeOf C := 2*h+2` does NOT charge
  for the bit-length (or even the value) of arbitrary `Int` weights in
  `ThrThr2.outW` / `ThrThr2.outT` / `ThrGate.w`. The adversary family below
  has `sizeOf = 4` for every `k` while its output-weight magnitude is `2^k`,
  at fixed `n = 16` (hence also `sizeOf ≤ sizeBoundSeq ε 16` for `0<ε<1`).
  Therefore:

  * There is NO universal `W0` with `∀ C, sizeOf C ≤ 4 → BoundedOutWeightCircuit C W0`,
    and NO universal `W0` with `∀ C : XorThrThr2 16 h, sizeOf C ≤ sizeBoundSeq ε 16 → …`.
    The claim `W0(C) ≤ sizeOf C` is FALSE.
  * The 1hotSUM slot count `m = B·W0(C)` is unbounded at FIXED `n` (not merely
    super-polynomial in `n`), so no degree budget depending only on `n`
    (Mint27's `2·L·D0 ≤ n^{1-ε/6}` with `m = B·W0`, `W0` universal) can be run
    uniformly over size-gated circuits. The unbounded-weight engine's uniform
    slot reduction is refuted under the current size definition; we do NOT claim
    `¬ MissingLemma_AlmanWilliamsPointwise ε` (that statement quantifies `P`
    after `C` and is not refuted here).
  * Minimal corrected hypothesis (Mint26 pattern): universal `W0 : Nat` as an
    INPUT parameter (`CorrectedPointwise ε W0`), equivalently the
    weight-charged size `chargedSize C = sizeOf C + W0of C` with a universal
    cap `K` (`ChargedPointwise ε K`). The reduction from the corrected
    hypothesis to the bounded case is DISCHARGED from `h1hot`.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint30

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint31

/-- Maximum absolute output weight of one `ThrThr2` side (0 if `h = 0`). -/
def outAbsMax {n h : Nat} (C : ThrThr2 n h) : Nat :=
  Finset.univ.sup (fun j => Int.natAbs (C.outW j))

/-- The per-circuit output-weight bound `W0(C)`: maximum `|outW|` over both
    XOR sides. This is the `W0(C)` of mint_30's remaining-field discussion. -/
def W0of {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  max (outAbsMax C.left) (outAbsMax C.right)

/-- Weight-charged size: gate count plus the output-weight magnitude. Unlike
    `sizeOf`, this DOES charge for weights (at least their value). -/
def chargedSize {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  sizeOf C + W0of C

theorem sizeOf_le_chargedSize {n h : Nat} (C : XorThrThr2 n h) :
    sizeOf C ≤ chargedSize C :=
  Nat.le_add_right _ _

theorem W0of_le_chargedSize {n h : Nat} (C : XorThrThr2 n h) :
    W0of C ≤ chargedSize C :=
  Nat.le_add_left _ _

theorem left_outW_le {n h : Nat} (C : XorThrThr2 n h) (j : Fin h) :
    Int.natAbs (C.left.outW j) ≤ W0of C := by
  have h1 : Int.natAbs (C.left.outW j) ≤ outAbsMax C.left :=
    Finset.le_sup (s := Finset.univ) (f := fun j => Int.natAbs (C.left.outW j))
      (Finset.mem_univ j)
  unfold W0of
  exact le_trans h1 (le_max_left _ _)

theorem right_outW_le {n h : Nat} (C : XorThrThr2 n h) (j : Fin h) :
    Int.natAbs (C.right.outW j) ≤ W0of C := by
  have h1 : Int.natAbs (C.right.outW j) ≤ outAbsMax C.right :=
    Finset.le_sup (s := Finset.univ) (f := fun j => Int.natAbs (C.right.outW j))
      (Finset.mem_univ j)
  unfold W0of
  exact le_trans h1 (le_max_right _ _)

/-- A charged-size cap gives a `BoundedOutWeightCircuit` bound with the same cap. -/
theorem boundedOutWeight_of_chargedSize_le {n h : Nat} (C : XorThrThr2 n h)
    {K : Nat} (hK : chargedSize C ≤ K) :
    Mint27.BoundedOutWeightCircuit C K := by
  have hW : W0of C ≤ K := le_trans (W0of_le_chargedSize C) hK
  exact ⟨fun j => le_trans (left_outW_le C j) hW,
         fun j => le_trans (right_outW_le C j) hW⟩

/-- Conversely, a universal output-weight bound bounds the charged size:
    `chargedSize C ≤ sizeOf C + W0`. -/
theorem chargedSize_le_of_boundedOutWeight {n h : Nat} (C : XorThrThr2 n h)
    {W0 : Nat} (hW : Mint27.BoundedOutWeightCircuit C W0) :
    chargedSize C ≤ sizeOf C + W0 := by
  unfold chargedSize
  have hL : outAbsMax C.left ≤ W0 := Finset.sup_le (fun j _ => hW.1 j)
  have hR : outAbsMax C.right ≤ W0 := Finset.sup_le (fun j _ => hW.2 j)
  unfold W0of
  have : max (outAbsMax C.left) (outAbsMax C.right) ≤ W0 := max_le hL hR
  omega

/-! ## Adversary family: fixed gate count, unbounded `Int` output weights -/

/-- One `ThrThr2` side with a single hidden gate and output weight `2^k`. -/
def advGate (n k : Nat) : ThrThr2 n 1 where
  hidden := fun _ => ⟨fun _ => 0, 0⟩
  outW := fun _ => ((2 ^ k : Nat) : Int)
  outT := 0

/-- The XOR2 adversary: both sides have output weight `2^k`, at `h = 1`. -/
def advCircuit (n k : Nat) : XorThrThr2 n 1 where
  left := advGate n k
  right := advGate n k

theorem outAbsMax_advGate (n k : Nat) :
    outAbsMax (advGate n k) = 2 ^ k := by
  unfold outAbsMax advGate
  simp only [Finset.univ_unique, Finset.sup_singleton, Int.natAbs_natCast]

theorem W0of_advCircuit (n k : Nat) :
    W0of (advCircuit n k) = 2 ^ k := by
  unfold W0of advCircuit
  simp only [outAbsMax_advGate, max_self]

theorem sizeOf_advCircuit (n k : Nat) :
    sizeOf (advCircuit n k) = 4 := rfl

/-- Every `W0` is exceeded by some adversary of size 4. -/
theorem lt_two_pow_succ (W0 : Nat) : W0 < 2 ^ (W0 + 1) := by
  have h : W0 + 1 < 2 ^ (W0 + 1) := Nat.lt_two_pow_self
  omega

theorem exists_advCircuit_gt (n W0 : Nat) :
    ∃ k, W0 < W0of (advCircuit n k) ∧ sizeOf (advCircuit n k) = 4 := by
  refine ⟨W0 + 1, ?_, sizeOf_advCircuit n (W0 + 1)⟩
  rw [W0of_advCircuit]
  exact lt_two_pow_succ W0

/-- The output weight of `advCircuit n k` is NOT bounded by `2^k - 1`. -/
theorem not_bounded_advCircuit (n k : Nat) :
    ¬ Mint27.BoundedOutWeightCircuit (advCircuit n k) (2 ^ k - 1) := by
  intro h
  have h0 : Int.natAbs ((advCircuit n k).left.outW 0) ≤ 2 ^ k - 1 := h.1 0
  have e : Int.natAbs ((advCircuit n k).left.outW 0) = 2 ^ k := by
    simp [advCircuit, advGate]
  rw [e] at h0
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  omega

/-! ## Precise false instances (refutations under the current size definition) -/

/-- FALSE INSTANCE 1: no universal `W0` is implied by `sizeOf C ≤ 4`. -/
theorem not_exists_universal_W0_size4 :
    ¬ ∃ W0 : Nat, ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ 4 → Mint27.BoundedOutWeightCircuit C W0 := by
  rintro ⟨W0, hW⟩
  obtain ⟨k, hk, _⟩ := exists_advCircuit_gt 1 W0
  have hb := hW (advCircuit 1 k) (by rw [sizeOf_advCircuit])
  have h0 : Int.natAbs ((advCircuit 1 k).left.outW 0) ≤ W0 := hb.1 0
  have e : Int.natAbs ((advCircuit 1 k).left.outW 0) = 2 ^ k := by
    simp [advCircuit, advGate]
  have ew : W0of (advCircuit 1 k) = 2 ^ k := W0of_advCircuit 1 k
  rw [e] at h0
  omega

/-- The paper size gate is satisfied at `n = 16`: `4 ≤ sizeBoundSeq ε 16`. -/
theorem sizeBoundSeq_16_ge_4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    4 ≤ sizeBoundSeq ε 16 := by
  have hexp : (3 : ℝ) / 2 ≤ 5 / 2 - ε := by linarith
  have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h32 : (16 : ℝ) ^ ((3 : ℝ) / 2) = 64 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow, hsqrt]
    norm_num
  have hmono : (16 : ℝ) ^ ((3 : ℝ) / 2) ≤ (16 : ℝ) ^ (5 / 2 - ε) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hr : (4 : ℝ) ≤ (16 : ℝ) ^ (5 / 2 - ε) := by
    rw [h32] at hmono; linarith
  unfold sizeBoundSeq
  calc (4 : Nat) = ⌈(4 : ℝ)⌉₊ := by simp
    _ ≤ ⌈(16 : ℝ) ^ (5 / 2 - ε)⌉₊ := Nat.ceil_mono hr

/-- FALSE INSTANCE 2: no universal `W0` is implied by the paper size gate at
    `n = 16` (`sizeOf C ≤ sizeBoundSeq ε 16`). -/
theorem not_exists_universal_W0_paperGate16 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ W0 : Nat, ∀ {h : Nat} (C : XorThrThr2 16 h),
      sizeOf C ≤ sizeBoundSeq ε 16 → Mint27.BoundedOutWeightCircuit C W0 := by
  rintro ⟨W0, hW⟩
  obtain ⟨k, hk, _⟩ := exists_advCircuit_gt 16 W0
  have hsize : sizeOf (advCircuit 16 k) ≤ sizeBoundSeq ε 16 := by
    rw [sizeOf_advCircuit]; exact sizeBoundSeq_16_ge_4 hε0 hε1
  have hb := hW (advCircuit 16 k) hsize
  have h0 : Int.natAbs ((advCircuit 16 k).left.outW 0) ≤ W0 := hb.1 0
  have e : Int.natAbs ((advCircuit 16 k).left.outW 0) = 2 ^ k := by
    simp [advCircuit, advGate]
  have ew : W0of (advCircuit 16 k) = 2 ^ k := W0of_advCircuit 16 k
  rw [e] at h0
  omega

/-- The 1hotSUM slot count `m = B·W0(C)` is unbounded at FIXED `n = 16`, among
    circuits satisfying the paper size gate. Hence no function of `n` alone
    bounds `m`, and Mint27's slot/degree arithmetic cannot be applied uniformly. -/
def slotOf (B : Nat) {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  B * W0of C

theorem slotOf_unbounded_at_fixed_n {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {B : Nat} (hB : 0 < B) (M : Nat) :
    ∃ C : XorThrThr2 16 1, sizeOf C ≤ sizeBoundSeq ε 16 ∧ M < slotOf B C := by
  refine ⟨advCircuit 16 (M + 1), ?_, ?_⟩
  · rw [sizeOf_advCircuit]; exact sizeBoundSeq_16_ge_4 hε0 hε1
  · unfold slotOf
    rw [W0of_advCircuit]
    have h1 : M < 2 ^ (M + 1) := lt_two_pow_succ M
    have h2 : 2 ^ (M + 1) ≤ B * 2 ^ (M + 1) := Nat.le_mul_of_pos_left _ hB
    omega

/-- Tower family: bit-length of the output weight is `2^n` (weights `2^{2^n}`),
    at gate count `4` for every `n`. -/
def advSuper (n : Nat) : XorThrThr2 n 1 := advCircuit n (2 ^ n)

theorem W0of_advSuper (n : Nat) :
    W0of (advSuper n) = 2 ^ (2 ^ n) := by
  unfold advSuper; rw [W0of_advCircuit]

theorem sizeOf_advSuper (n : Nat) :
    sizeOf (advSuper n) = 4 := sizeOf_advCircuit n (2 ^ n)

/-! ## Minimal corrected hypothesis (Mint26 pattern: universal `W0` input) -/

/-- CORRECTED HYPOTHESIS: the pointwise engine with a UNIVERSAL output-weight
    bound `W0 : Nat` as input (exactly Mint27's out-bounded engine). Under the
    current `sizeOf`, this — not the `W0(C)`-dependent form — is the strongest
    statement the 1hotSUM reduction can feed. -/
def CorrectedPointwise (ε : ℝ) (W0 : Nat) : Prop :=
  Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0

/-- DISCHARGED REDUCTION: the corrected hypothesis follows from `h1hot`. -/
theorem corrected_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    CorrectedPointwise ε W0 :=
  Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde hε0 hε1 hγ0 hγ W0 h1hot

/-- DISCHARGED REDUCTION (CAPP level): the corrected hypothesis yields the
    bounded-output-weight CAPP body, via Mint30. -/
theorem corrected_capp_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    Mint30.CAPP_ThrThr_depth2_boundedOut ε W0 :=
  Mint30.capp_boundedOutWeight_of_1hot hε0 hε1 hγ0 hγ W0 h1hot

/-- The corrected hypothesis, restricted to size-gated circuits, is exactly the
    unbounded pointwise engine restricted to `W0`-bounded circuits. -/
theorem corrected_eq_pointwiseOutBounded (ε : ℝ) (W0 : Nat) :
    CorrectedPointwise ε W0 ↔
      Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0 :=
  Iff.rfl

/-! ## Weight-charged-size formulation of the corrected hypothesis -/

/-- CORRECTED (CHARGED-SIZE FORM): the pointwise engine under
    `chargedSize C ≤ K` for a UNIVERSAL cap `K`, in addition to the paper size
    gate. A universal cap is essential: `chargedSize C ≤ sizeBoundSeq ε n`
    alone gives an `n`-dependent bound, which Mint27 cannot consume. -/
def ChargedPointwise (ε : ℝ) (K : Nat) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n → chargedSize C ≤ K →
      ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (w : Spec I),
          GoodColumn C I (extendSpec w) (boundBSeq ε n) →
          ∀ x ∈ Column n I (extendSpec w),
            (1 : ℝ) - errProb n ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => ∀ i : Fin 3,
                  (P r (achoice I w r) i).eval
                      (oneHotVec ((transform C).hiddenBits x)) =
                    ((transform C).poly i).eval
                      (oneHotVec ((transform C).hiddenBits x)))).card : ℝ) /
                (Rr : ℝ)

/-- DISCHARGED REDUCTION: the bounded engine with `W0 = K` implies the
    charged-size engine with cap `K` (charged cap ⇒ `BoundedOutWeightCircuit C K`). -/
theorem charged_of_bounded (ε : ℝ) (K : Nat)
    (h : Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε K) :
    ChargedPointwise ε K := by
  obtain ⟨errProb, herr, hev⟩ := h
  refine ⟨errProb, herr, ?_⟩
  filter_upwards [hev] with n hn
  intro h C hsize hcharged
  exact hn C hsize (boundedOutWeight_of_chargedSize_le C hcharged)

/-- DISCHARGED REDUCTION: `h1hot` implies the charged-size engine with any
    universal cap `K`. -/
theorem charged_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (K : Nat)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    ChargedPointwise ε K :=
  charged_of_bounded ε K
    (Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde hε0 hε1 hγ0 hγ K h1hot)

/-- SPECIFICATION of what is NOT claimed: the `W0(C)`-dependent form
    `Mint25.MissingLemma_AlmanWilliamsPointwise ε` is not refuted here; it is
    the named remaining field of mint_30, now known to require the corrected
    (universal-`W0` / charged) hypothesis for any 1hotSUM-based discharge. -/
def RemainingField_unboundedOut (ε : ℝ) : Prop :=
  Mint25.MissingLemma_AlmanWilliamsPointwise ε

theorem remainingField_eq_mint30 (ε : ℝ) :
    RemainingField_unboundedOut ε ↔
      Mint30.RemainingField_AlmanWilliamsPointwise_unboundedOut ε :=
  Iff.rfl

#print axioms W0of_advCircuit
#print axioms sizeOf_advCircuit
#print axioms not_exists_universal_W0_size4
#print axioms not_exists_universal_W0_paperGate16
#print axioms slotOf_unbounded_at_fixed_n
#print axioms W0of_advSuper
#print axioms corrected_of_1hot
#print axioms corrected_capp_of_1hot
#print axioms charged_of_bounded
#print axioms charged_of_1hot
#print axioms boundedOutWeight_of_chargedSize_le
#print axioms chargedSize_le_of_boundedOutWeight

end Mint31

end FrontierB3bMint
