import FrontierB3bMintA
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Combinatorics.SetFamily.LYM

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

/-! ## Stage 16 (mint_07): EO bound discharge on bounded weights

`heo_of_boundedWeight` DISCHARGES the EO fiber hypothesis
of mint_06 (`exists_good_partition_eo`) on the
`BoundedWeight W0` subclass, in gate-dependent form:
`absWeightIn g I · FmaxSpec g I ≤
(|I|·W0) · (2^{n-|I|} · C(n-|I|, ⌊(n-|I|)/2⌋))`
(from `absWeightIn_mul_FmaxSpec_le` (mint_07 Stage 15:
`W_I ≤ |I|·W0`, `FmaxSpec ≤ 2^{zeros}·C(m',⌊m'/2⌋)`), then
`zeros ≤ n-|I|`, `m' ≤ n-|I|`, central-binomial monotonicity
`C(m',⌊m'/2⌋) ≤ C(n-|I|,⌊(n-|I|)/2⌋)` via
`Nat.choose_le_choose` + `Nat.choose_le_middle`).
Uniform-in-`m'` form is vacuous at paper parameters
(fraction `~ 2h·k·W0·C(n-k,⌊⌋)/(B+1)` with the extra
`2^{n-k}` from `2^{zeros}`); the gate-dependent summand in
`exists_good_partition_eoOf_of_gates` keeps the
`2^{zeros}·C(m',⌊m'/2⌋)` form whose paper-parameter
fraction is `~ 2h·k·W0/((B+1)·√m')` (non-vacuous for
`m' ~ n`, `W0 = O(1)`: `~ n^{-2ε/5}`; record computation).
Weight-independent uniform `heo` is FALSE (scaling inside
weights scales `W_I` with fibers fixed when outside support
is fixed unit weights — see Stage 17 weighted-size
counterexample family). -/

/-- DISCHARGED (EO bound on bounded-weight gates, uniform
form): `W_I(g)·FmaxSpec g I ≤ (|I|·W0)·2^{n-|I|}·C(n-|I|,
⌊(n-|I|)/2⌋)` given `BoundedWeight W0 g`. -/
theorem heo_of_boundedWeight {n : Nat} (W0 : Nat) (g : ThrGate n)
    (hW : BoundedWeight W0 g) (I : Finset (Fin n)) :
    absWeightIn g I * FmaxSpec g I ≤
      (I.card * W0) * (2 ^ (n - I.card) *
        ((n - I.card).choose ((n - I.card) / 2))) := by
  refine (absWeightIn_mul_FmaxSpec_le g hW I).trans ?_
  apply Nat.mul_le_mul_left
  have hzeros : (zerosOutside g I).card ≤ n - I.card := by
    calc (zerosOutside g I).card ≤ (Finset.univ \ I).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - I.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, Fintype.card_fin]
  have hsupp : (suppOutside g I).card ≤ n - I.card := by
    calc (suppOutside g I).card ≤ (Finset.univ \ I).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - I.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by norm_num) hzeros
  · exact (Nat.choose_le_choose _ hsupp).trans
      (Nat.choose_le_middle _ _)

/-- DISCHARGED (EO instantiation, gate-restricted form):
with bounded weights on the hidden gates of `C`, some
partition `I` of size `k` has bad-spec count
`≤ (∑_{I'}∑_g (|I'|·W0)·2^{zeros}·C(m',⌊m'/2⌋)) /
((B+1)·C(n,k))` in Nat form (from
`exists_good_partition_fiber` + EO per gate). -/
theorem exists_good_partition_eoOf_of_gates {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat} (hk0 : 0 < k)
    (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (badSpecs C I B).card * (B + 1) * (n.choose k) ≤
        ∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2)))) +
          (∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2))))) := by
  obtain ⟨I, hkI, hineq⟩ := exists_good_partition_fiber C hk0 hkn
  refine ⟨I, hkI, hineq.trans ?_⟩
  apply Finset.sum_le_sum
  intro I' _
  apply Nat.add_le_add
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.left (Or.inl rfl) j) I')
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.right (Or.inr rfl) j) I')

/-! ## Stage 17 (mint_07): weighted size gate

Minimal weighted size (UNGROUNDED-MINTING-TARGET beyond gate
count; Cor 6.2 quote says "gates", weight bit-length not in
the fragment): `wsizeOf1 g = 1 + ∑_j (log2|w_j| + 1)`,
`wsizeOf C` = sum over all gates' weighted sizes + output
weights + 2. DISCHARGED verdicts:
- `natAbs_lt_two_pow_wsizeOf1`: every weight `< 2^{wsizeOf1}`.
- `exists_large_weight_wsizeOf1`: for every `S ≥ 2` a gate of
  weighted size `≤ S` with weight `2^{S-2}` — so a weighted
  size gate `S` does NOT force `Wmax = O(1)` (one gate can
  carry exponential weight within budget). Consequently any
  uniform `eoBound` depending on `Wmax` exponentially (or on
  `W_I` without a `BoundedWeight` predicate) is vacuous at
  paper parameters `S ~ n^{2.5-ε}`: the EO discharge of
  Stage 16 is exactly on the `BoundedWeight W0` subclass,
  parallel to `BoundedWidth`. -/

/-- Weighted size of one threshold gate (minimal measure). -/
def wsizeOf1 {n : Nat} (g : ThrGate n) : Nat :=
  1 + ∑ j, (Nat.log 2 (g.w j).natAbs + 1)

/-- Weighted size of an `XorThrThr2` circuit. -/
def wsizeOf {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  (∑ j, wsizeOf1 (C.left.hidden j)) +
    (∑ j, wsizeOf1 (C.right.hidden j)) +
    (∑ j, (Nat.log 2 (C.left.outW j).natAbs + 1)) +
    (∑ j, (Nat.log 2 (C.right.outW j).natAbs + 1)) + 2

/-- DISCHARGED: every weight is `< 2^{wsizeOf1 g}`. -/
theorem natAbs_lt_two_pow_wsizeOf1 {n : Nat} (g : ThrGate n)
    (j : Fin n) :
    (g.w j).natAbs < 2 ^ (wsizeOf1 g) := by
  have hterm : Nat.log 2 (g.w j).natAbs + 1 ≤ wsizeOf1 g := by
    have hle := Finset.single_le_sum
      (f := fun j => Nat.log 2 (g.w j).natAbs + 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold wsizeOf1
    omega
  rcases Nat.eq_zero_or_pos (g.w j).natAbs with hz | hz
  · rw [hz]
    exact Nat.pow_pos (by norm_num)
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
      (Nat.pow_le_pow_right (by norm_num) hterm)

/-- DISCHARGED (weighted gate does not force `Wmax = O(1)`):
for every `S ≥ 2` there is a gate of weighted size `≤ S`
with weight `2^{S-2}`. -/
theorem exists_large_weight_wsizeOf1 {S : Nat} (hS : 2 ≤ S) :
    ∃ g : ThrGate 1, wsizeOf1 g ≤ S ∧
      (g.w 0).natAbs = 2 ^ (S - 2) := by
  refine ⟨⟨fun _ => ((2 ^ (S - 2) : ℕ) : ℤ), 0⟩, ?_, ?_⟩
  · unfold wsizeOf1
    have hlog : Nat.log 2 (2 ^ (S - 2)) = S - 2 :=
      Nat.log_pow (by norm_num) (S - 2)
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Int.natAbs_natCast, hlog]
    omega
  · simp

/-- DISCHARGED: under weighted size `≤ S`, left hidden
weights are `< 2^S` (exponential in the gate budget — the
weighted gate alone gives no polynomial `Wmax` control). -/
theorem natAbs_lt_two_pow_wsizeOf_left {n h : Nat}
    (C : XorThrThr2 n h) (j : Fin h) (i : Fin n) :
    ((C.left.hidden j).w i).natAbs < 2 ^ (wsizeOf C) := by
  refine (natAbs_lt_two_pow_wsizeOf1 _ i).trans_le
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have hle := Finset.single_le_sum
    (f := fun j => wsizeOf1 (C.left.hidden j))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold wsizeOf
  omega

/-! ## Stage 18 (mint_07): composition on bounded-weight subclass

`capp12_gated_of_eoOf`: gated accuracy (banked
`gated_accuracy_of_fastD`) + EO-form bad bound existence
(`exists_good_partition_eoOf_of_gates`, Stage 16, on the
`BoundedWeight` subclass) + subclass op-count
(`transformOpCount_of_boundedWidth`, mint_06) + saving shape
(`exponent_saving_of_fast`, mint_03). Remaining named fields
verbatim: `MintHypD.sens_bound` (trivial exponent only),
`MintHypD.errBad_tendsto` (refuted at trivial sensitivity;
fiber-route fraction is DISCHARGED in Nat form above, its
`o(1)` decay at paper parameters is the named residue),
`FastEstimateHyp.lemma53_saving`, monomial-count family
bound `hmons`, EO fiber bound in gate-dependent form
DISCHARGED in Stage 16 (uniform `heo` only on
`BoundedWeight`). -/

theorem capp12_gated_of_eoOf (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b M W0 : Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hmons : ∀ {n h : Nat} (C : XorThrThr2 n h),
      BoundedWidth b C →
      ∀ i, ((transform C).poly i).mons.card ≤ M) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        (badSpecs C I (Hd.boundB n)).card *
            (Hd.boundB n + 1) * (n.choose (Hd.partK n)) ≤
          ∑ I' ∈ Finset.powersetCard (Hd.partK n) Finset.univ,
            ((∑ j, (I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2)))) +
            (∑ j, (I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2)))))) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      transformOpCount C ≤ 3 * (M * (2 * b + 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb => transformOpCount_of_boundedWidth C hb
      (hmons C hb),
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · exact exists_good_partition_eoOf_of_gates C hk0
      (Hd.partK_le n) (fun D hD j => hW C hgate D hD j)
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · simp [badSpecs_empty_card]

/-! ## Stage 19 (mint_08): central binomial squared bound + fiber squares

`choose_sq_mul_succ_le`: `(C(m', ⌊m'/2⌋))² · (m'+1) ≤ 4^{m'}`
(even case by induction via
`Nat.succ_mul_centralBinom_succ`, odd case via
`choose_odd_le_two_mul_central`). This is the polynomial
saving that the fiber route needs: `C(m',⌊m'/2⌋) ≤
2^{m'}/√(m'+1)` in squared form, avoiding real square roots
in the counting lemmas. -/

/-- DISCHARGED: `(centralBinom r)² · (3r+1) ≤ 4^{2r}`. -/
theorem centralBinom_sq_mul_le (r : Nat) :
    (Nat.centralBinom r) ^ 2 * (3 * r + 1) ≤ 4 ^ (2 * r) := by
  induction r with
  | zero => simp [Nat.centralBinom_zero]
  | succ r ih =>
    have hrec := Nat.succ_mul_centralBinom_succ r
    have hstep : ((r + 1) * Nat.centralBinom (r + 1)) ^ 2 *
        (3 * r + 4) ≤ (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
      rw [hrec]
      calc (2 * (2 * r + 1) * Nat.centralBinom r) ^ 2 * (3 * r + 4)
          = (4 * (2 * r + 1) ^ 2 * (3 * r + 4)) *
              (Nat.centralBinom r) ^ 2 := by ring
        _ ≤ (16 * (r + 1) ^ 2 * (3 * r + 1)) *
              (Nat.centralBinom r) ^ 2 := by
            apply Nat.mul_le_mul_right
            have h1 : (2 * r + 1) ^ 2 * (3 * r + 4) ≤
                4 * (r + 1) ^ 2 * (3 * r + 1) := by
              ring_nf
              omega
            calc 4 * (2 * r + 1) ^ 2 * (3 * r + 4)
                = 4 * ((2 * r + 1) ^ 2 * (3 * r + 4)) := by ring
              _ ≤ 4 * (4 * (r + 1) ^ 2 * (3 * r + 1)) :=
                  Nat.mul_le_mul_left _ h1
              _ = 16 * (r + 1) ^ 2 * (3 * r + 1) := by ring
        _ = (16 * (r + 1) ^ 2) *
              ((Nat.centralBinom r) ^ 2 * (3 * r + 1)) := by ring
        _ ≤ (16 * (r + 1) ^ 2) * 4 ^ (2 * r) :=
            Nat.mul_le_mul_left _ ih
        _ = (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
            rw [show 2 * (r + 1) = 2 * r + 2 from by ring, pow_add]
            ring
    apply Nat.le_of_mul_le_mul_left ?_
      (show (0 : ℕ) < (r + 1) ^ 2 by positivity)
    calc (r + 1) ^ 2 *
          ((Nat.centralBinom (r + 1)) ^ 2 * (3 * (r + 1) + 1))
        = ((r + 1) * Nat.centralBinom (r + 1)) ^ 2 * (3 * r + 4) := by
          ring
      _ ≤ (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := hstep

/-- DISCHARGED: odd central choice `C(2r+1, r) ≤ 2·C(2r, r)`. -/
theorem choose_odd_le_two_mul_central (r : Nat) :
    (2 * r + 1).choose r ≤ 2 * Nat.centralBinom r := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h1 := Nat.add_one_mul_choose_eq (2 * r) r
  have hsymm : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) := by
    have h := Nat.choose_symm (n := 2 * r + 1) (k := r) (by omega)
    rw [show (2 * r + 1) - r = r + 1 from by omega] at h
    exact h.symm
  apply Nat.le_of_mul_le_mul_left ?_ (show (0 : ℕ) < r + 1 by omega)
  calc (r + 1) * (2 * r + 1).choose r
      = (2 * r + 1) * (2 * r).choose r := by
        rw [hsymm, mul_comm (r + 1), ← h1]
    _ ≤ (r + 1) * (2 * (2 * r).choose r) := by
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        omega

/-- DISCHARGED: `(C(m', ⌊m'/2⌋))² · (m'+1) ≤ 4^{m'}` for
all `m'` (central binomial with polynomial saving). -/
theorem choose_sq_mul_succ_le (m' : Nat) :
    ((m'.choose (m' / 2)) ^ 2) * (m' + 1) ≤ 4 ^ m' := by
  rcases Nat.even_or_odd m' with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have e1 : (r + r) / 2 = r := by omega
    rw [e1, show r + r = 2 * r from by ring,
      ← Nat.centralBinom_eq_two_mul_choose]
    calc (Nat.centralBinom r) ^ 2 * (2 * r + 1)
        ≤ (Nat.centralBinom r) ^ 2 * (3 * r + 1) := by
          apply Nat.mul_le_mul_left
          omega
      _ ≤ 4 ^ (2 * r) := centralBinom_sq_mul_le r
  · subst hr
    have e1 : (2 * r + 1) / 2 = r := by omega
    rw [e1]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · calc ((2 * r + 1).choose r) ^ 2 * ((2 * r + 1) + 1)
          ≤ (2 * Nat.centralBinom r) ^ 2 * (2 * r + 2) := by
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left
              (choose_odd_le_two_mul_central r) 2
        _ = 4 * ((Nat.centralBinom r) ^ 2 * (2 * r + 2)) := by ring
        _ ≤ 4 * (4 ^ (2 * r)) := by
            apply Nat.mul_le_mul_left
            exact (Nat.mul_le_mul_left _
              (show 2 * r + 2 ≤ 3 * r + 1 by omega)).trans
              (centralBinom_sq_mul_le r)
        _ = 4 ^ (2 * r + 1) := by rw [pow_succ]; ring

/-- DISCHARGED: support + zero coordinates partition the
outside set. -/
theorem supp_add_zeros_card {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    (suppOutside g I).card + (zerosOutside g I).card =
      n - I.card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ \ I) (p := fun j => g.w j ≠ 0)
  simp only [ne_eq, not_not] at h
  unfold suppOutside zerosOutside
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED (squared fiber bound): a fiber of the
absolute outside weight has `(fiber)² · (m'+1) ≤ 4^{n-|I|}`
where `m' = |suppOutside|`. -/
theorem fiberAbs_sq_mul_le {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (s : ℤ) :
    ((Finset.univ.filter (fun w : Spec I =>
      weightAbsOutside g I (extendSpec w) = s)).card) ^ 2 *
        ((suppOutside g I).card + 1) ≤
      4 ^ (n - I.card) := by
  have hfib := fiberAbs_card_le g I s
  have hsq := choose_sq_mul_succ_le (suppOutside g I).card
  have hcard := supp_add_zeros_card g I
  calc ((Finset.univ.filter (fun w : Spec I =>
          weightAbsOutside g I (extendSpec w) = s)).card) ^ 2 *
        ((suppOutside g I).card + 1)
      ≤ (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) ^ 2 *
          ((suppOutside g I).card + 1) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_left hfib 2
    _ = (2 ^ (zerosOutside g I).card) ^ 2 *
          (((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) ^ 2 *
            ((suppOutside g I).card + 1)) := by ring
    _ ≤ (2 ^ (zerosOutside g I).card) ^ 2 *
          4 ^ ((suppOutside g I).card) :=
        Nat.mul_le_mul_left _ hsq
    _ = 4 ^ (n - I.card) := by
        have h1 : (2 ^ (zerosOutside g I).card) ^ 2 *
            4 ^ ((suppOutside g I).card) =
            4 ^ ((zerosOutside g I).card +
              (suppOutside g I).card) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by norm_num,
            ← pow_mul, ← pow_add, ← pow_mul]
          congr 1
          ring
        rw [h1]
        congr 1
        omega

/-! ## Stage 20 (mint_08): fiber error bound and its limit

`errBadFiber` is the fiber-route error function
`(S·k·W0)/((B+1)·√(m0+1))` (squared form
`(S·k·W0)²/((B+1)²·(m0+1))` tends to `0` at paper
parameters: exponent `(2·(2.5-ε) + 2·(ε/10)) - (2·(2-ε/2) + 1)
= -2ε/5 < 0` counting `S~n^{2.5-ε}`, `k~n^{ε/10}`,
`B~n^{2-ε/2}`, `m0~n`). DISCHARGED:
`badSpecs_fraction_le_errBadFiber` (bad-spec fraction at the
chosen partition `≤ errBadFiber`, given bounded weights and
the support lower bound `m0` on every averaged partition),
and `tendsto_errBadFiber_of_sq` (tendsto of `errBadFiber`
from tendsto of its square — the named growth hypothesis).
`MintHypD.errBad_tendsto` (mint_04 averaging form) remains
refuted at trivial sensitivity (mint_05); the fiber form is
the replacement statement. -/

/-- Fiber-route error function. -/
noncomputable def errBadFiber (sizeBound partK boundB suppMin :
    Nat → Nat) (W0 : Nat) (n : Nat) : ℝ :=
  ((sizeBound n * partK n * W0 : ℕ) : ℝ) /
    (((boundB n : ℝ) + 1) * Real.sqrt ((suppMin n : ℝ) + 1))

theorem errBadFiber_nonneg (sizeBound partK boundB suppMin :
    Nat → Nat) (W0 n : Nat) :
    0 ≤ errBadFiber sizeBound partK boundB suppMin W0 n := by
  unfold errBadFiber
  positivity

/-- DISCHARGED conditional (growth hypothesis named):
`errBadFiber → 0` along any parameter regime whose squared
form tends to `0`. At paper parameters the squared sequence
is `~ n^{-2ε/5}` (record computation in section doc). -/
theorem tendsto_errBadFiber_of_sq {sizeBound partK boundB suppMin :
      Nat → Nat} {W0 : Nat}
    (hsq : Tendsto (fun n : Nat =>
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1)))
      atTop (nhds 0)) :
    Tendsto (errBadFiber sizeBound partK boundB suppMin W0)
      atTop (nhds 0) := by
  have h2 : Tendsto (fun n : Nat =>
      (errBadFiber sizeBound partK boundB suppMin W0 n) ^ 2)
      atTop (nhds 0) := by
    apply Tendsto.congr _ hsq
    intro n
    unfold errBadFiber
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs,
    Real.sqrt_zero] at h3
  have habs : (fun n : Nat =>
      |errBadFiber sizeBound partK boundB suppMin W0 n|) =
      errBadFiber sizeBound partK boundB suppMin W0 :=
    funext fun n => abs_of_nonneg
      (errBadFiber_nonneg sizeBound partK boundB suppMin W0 n)
  rwa [habs] at h3

/-- DISCHARGED conditional (`hsupp` support lower bound
named): the fiber-chosen partition has bad-spec fraction
at most `errBadFiber`. -/
theorem badSpecs_fraction_le_errBadFiber {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n) (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' : Finset (Fin n), I'.card = k →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hkI, hineq⟩ :=
    exists_good_partition_eoOf_of_gates C hk0 hkn hW
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      m0 ≤ (suppOutside g I').card →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
    intro I' g hkI' hgW hm'
    have hsqNat : (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
        ((k * W0) * (2 ^ (n - k))) ^ 2 := by
      have hfibsq : ((2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
          (2 ^ (n - k)) ^ 2 := by
        refine (Nat.mul_le_mul_left _
          (Nat.add_le_add_right hm' 1)).trans ?_
        calc ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) *
              ((suppOutside g I').card + 1)
            = (2 ^ (zerosOutside g I').card) ^ 2 *
                (((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)) ^ 2 *
                  ((suppOutside g I').card + 1)) := by ring
          _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                4 ^ ((suppOutside g I').card) :=
              Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
          _ = (2 ^ (n - k)) ^ 2 := by
              have hcard := supp_add_zeros_card g I'
              rw [hkI'] at hcard
              have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) =
                  4 ^ ((zerosOutside g I').card +
                    (suppOutside g I').card) := by
                rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                  norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                congr 1
                ring
              rw [h1, show (zerosOutside g I').card +
                (suppOutside g I').card = n - k by omega,
                show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                ← pow_mul]
              congr 1
              ring
      calc (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
          = ((I'.card * W0) ^ 2) *
              (((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                (m0 + 1)) := by ring
        _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
            Nat.mul_le_mul_left _ hfibsq
        _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
            rw [hkI']; ring
    have hcast : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
        ((m0 : ℝ) + 1) ≤
        (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsqNat
    have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
      positivity
    have hsq2 : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
        Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
        (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
      calc ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
            Real.sqrt ((m0 : ℝ) + 1)) ^ 2
          = ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
              ((m0 : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
        _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
            push_cast; ring
    have habs := abs_le_of_sq_le_sq hsq2
      (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
        positivity)
    rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
  have htermSum : ∀ I' ∈ Finset.powersetCard k Finset.univ,
      (((∑ j, (I'.card * W0) *
          (2 ^ (zerosOutside (C.left.hidden j) I').card *
            ((suppOutside (C.left.hidden j) I').card.choose
              ((suppOutside (C.left.hidden j) I').card / 2)))) +
        (∑ j, (I'.card * W0) *
          (2 ^ (zerosOutside (C.right.hidden j) I').card *
            ((suppOutside (C.right.hidden j) I').card.choose
              ((suppOutside (C.right.hidden j) I').card / 2)))) : ℕ) : ℝ) ≤
        (2 * h) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) := by
    intro I' hI'
    have hkI' : I'.card = k := (Finset.mem_powersetCard.mp hI').2
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have hLbound : (∑ j, (((I'.card * W0) *
          (2 ^ (zerosOutside (C.left.hidden j) I').card *
            ((suppOutside (C.left.hidden j) I').card.choose
              ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
        (hsupp I' hkI' C.left (Or.inl rfl) j)
      push_cast at hh ⊢
      exact hh
    have hRbound : (∑ j, (((I'.card * W0) *
          (2 ^ (zerosOutside (C.right.hidden j) I').card *
            ((suppOutside (C.right.hidden j) I').card.choose
              ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
        (hsupp I' hkI' C.right (Or.inr rfl) j)
      push_cast at hh ⊢
      exact hh
    have hsum2 : (∑ j, (((I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ)) +
          (∑ j, (((I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) +
        (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) :=
      add_le_add hLbound hRbound
    refine hsum2.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ring
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        (n.choose k) : ℕ) : ℝ) ≤
      (n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          (n.choose k) : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2)))) +
          (∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2)))))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum htermSum).trans_eq ?_
    have hcard : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      simp [Finset.card_powersetCard]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_id]
    ring
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = ((2 * h * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp
        push_cast
        ring
    _ ≤ ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h2 : (2 * h * k * W0 : ℕ) ≤ (S * k * W0 : ℕ) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact hsize
        exact_mod_cast h2

/-! ## Stage 21 (mint_08): monomial count on BoundedWidth + composition

`mons_card_le_of_boundedWidth` DISCHARGED: on
`BoundedWidth b`, each transform poly gate has at most
`(2b+1)·2^{4b}` monomials (constant in `n` for fixed `b`):
monomials are subsets of the `4h ≤ 4b` one-hot variables of
size `≤ 2b`, counted by `∑_{d≤2b} C(4b,d) ≤ (2b+1)·2^{4b}`.
Hence `log2 M = O(b) ≪ k = n^{ε/10}` at paper parameters for
fixed `b`. `symbolicOpCount_sub_le_of_boundedWidth`
DISCHARGED: symbolic cost minus the `2^n` full pass is
`≤ 2^{n-|I|} · 3(2b+1)2^{4b}`; the exact failing term for a
pure `2^{n-n^{ε/100}}` saving is the `+2^n` full-assignment
pass in `symbolicOpCount` (mint_05), so `lemma53_saving`
remains named for the collective mechanism. -/

/-- DISCHARGED (monomial count on BoundedWidth): at most
`(2b+1)·2^{4b}` monomials per transform gate. -/
theorem mons_card_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (i : Fin 3) :
    ((transform C).poly i).mons.card ≤ (2 * b + 1) * 2 ^ (4 * b) := by
  have hb' : h ≤ b := hb
  have hN : Fintype.card ((Fin h ⊕ Fin h) × Fin 2) ≤ 4 * b := by
    have heq : Fintype.card ((Fin h ⊕ Fin h) × Fin 2) = 4 * h := by
      rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      ring
    omega
  have hsub : ((transform C).poly i).mons ⊆
      Finset.univ.powerset.filter (fun s => s.card ≤ 2 * b) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _,
      (transform_degreeBound_of_width C hb i).1 s hs⟩
  refine (Finset.card_le_card hsub).trans ?_
  calc (Finset.univ.powerset.filter
        (fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) =>
          s.card ≤ 2 * b)).card
      = ∑ d ∈ Finset.range (2 * b + 1),
          ((Finset.univ.powerset.filter
            (fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) =>
              s.card ≤ 2 * b)).filter
            (fun s => s.card = d)).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) => s.card)]
        · intro s hs
          have hs2 : s.card ≤ 2 * b := (Finset.mem_filter.mp hs).2
          exact Finset.mem_range.mpr
            (show s.card < 2 * b + 1 by omega)
    _ = ∑ d ∈ Finset.range (2 * b + 1),
          (((Finset.univ : Finset ((Fin h ⊕ Fin h) × Fin 2)).powersetCard
            d).card) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd2 : d ≤ 2 * b := by
          have := Finset.mem_range.mp hd
          omega
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and, Finset.mem_powersetCard]
        constructor
        · rintro ⟨-, h2⟩
          exact h2
        · intro h2
          exact ⟨by omega, h2⟩
    _ ≤ ∑ _d ∈ Finset.range (2 * b + 1), 2 ^ (4 * b) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.card_powersetCard, Finset.card_univ]
        by_cases hdN : d ≤ Fintype.card ((Fin h ⊕ Fin h) × Fin 2)
        · calc (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)).choose d
              ≤ ∑ j ∈ Finset.range
                  (Fintype.card ((Fin h ⊕ Fin h) × Fin 2) + 1),
                (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)).choose j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (by omega))
            _ = 2 ^ (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)) :=
                Nat.sum_range_choose _
            _ ≤ 2 ^ (4 * b) :=
                Nat.pow_le_pow_right (by norm_num) hN
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
    _ = (2 * b + 1) * 2 ^ (4 * b) := by
        simp only [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_id]

/-- DISCHARGED: symbolic cost minus the full `2^n` pass is
`≤ 2^{n-|I|} · 3(2b+1)2^{4b}` on `BoundedWidth b`. The
`+2^n` term is the exact obstruction to a pure
`2^{n-n^{ε/100}}` saving for this procedure shape. -/
theorem symbolicOpCount_sub_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) :
    symbolicOpCount C I - 2 ^ n ≤
      (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b))) := by
  have hM : (∑ i, ((transform C).poly i).mons.card) ≤
      3 * ((2 * b + 1) * 2 ^ (4 * b)) := by
    refine (Finset.sum_le_card_nsmul _ _
      ((2 * b + 1) * 2 ^ (4 * b))
      (fun i _ => mons_card_le_of_boundedWidth C hb i)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id]
  have hle := symbolicOpCount_le_of_mons C I hM
  omega

/-- CONDITIONAL composition (mint_08): gated accuracy
(banked) + fiber bad fraction (`errBadFiber`, Stage 20) +
subclass op-count (monomial bound discharged above) +
saving shape (banked). Remaining named fields verbatim:
`MintHypD.sens_bound`, `MintHypD.errBad_tendsto` (averaging
form; fiber form is `tendsto_errBadFiber_of_sq` conditional
on the named squared-growth hypothesis), `suppMin` support
lower bound, `FastEstimateHyp.lemma53_saving`. -/
theorem capp12_gated_of_eoOf_mint08 (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b W0 : Nat} {suppMin : Nat → Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ I' : Finset (Fin n), I'.card = Hd.partK n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppOutside (D.hidden j) I').card) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        ((badSpecs C I (Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - Hd.partK n) ≤
          errBadFiber Hd.sizeBound Hd.partK Hd.boundB suppMin
            W0 n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      transformOpCount C ≤
        3 * (((2 * b + 1) * 2 ^ (4 * b)) * (2 * b + 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb => transformOpCount_of_boundedWidth C hb
      (fun i => mons_card_le_of_boundedWidth C hb i),
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · have hsize : 2 * h ≤ Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ Hd.sizeBound n := hgate
      omega
    obtain ⟨I, hkI, hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber C hk0 (Hd.partK_le n)
        hsize (fun D hD j => hW C hgate D hD j)
        (fun I' hkI' D hD j => hsupp C hgate I' hkI' D hD j)
    exact ⟨I, hkI, hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_mul, zero_div]
      exact errBadFiber_nonneg _ _ _ _ W0 n

/-! ## Stage 22 (mint_09): hsupp refutation + joint existence over support-restricted partitions

`hsupp` as stated in mint_08 (every averaged partition `I'`
has outside support `≥ m0` for every gate) is FALSE:
DISCHARGED counterexample `suppOutsideCount_eq_zero_of_mem`:
for a coordinate gate at `a` and any `I' ∋ a`, outside
support is `0`. The weakest sufficient form is joint
existence over a support-restricted subfamily `𝒥` of
partitions: `exists_good_partition_fiber_supp` DISCHARGED
(averaging restricted to `𝒥`, any nonempty subfamily of
`powersetCard k`), and `badSpecs_fraction_le_errBadFiber_supp`
DISCHARGED conditional on `hsupp` restricted to `𝒥`
(`∀I' ∈ 𝒥`, support `≥ m0`) — the `|𝒥|` factors cancel, so
no density hypothesis is needed for the fraction bound;
density of `𝒥` matters only for `errBad_tendsto` growth
rates (Stage 23). -/

/-- DISCHARGED (refutation of `hsupp` as universally stated):
a coordinate gate whose coordinate lies in `I` has outside
support `0`. -/
theorem suppOutsideCount_eq_zero_of_mem {n : Nat} (a : Fin n)
    {I : Finset (Fin n)} (ha : a ∈ I) :
    (suppOutside (coordGate a) I).card = 0 := by
  unfold suppOutside coordGate
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro j hj
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
  have hja : j ≠ a := fun h => hj (h ▸ ha)
  simp [hja]

/-- DISCHARGED (joint existence over support-restricted
partitions): some `I ∈ 𝒥` has bad-spec count bounded by
the fiber quantity averaged over `𝒥`. -/
theorem exists_good_partition_fiber_supp {n h : Nat}
    (C : XorThrThr2 n h) {k B : Nat}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) :
    ∃ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card ≤
      ∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I')) := by
  have hmarkov : ∀ I : Finset (Fin n),
      (badSpecs C I B).card * (B + 1) ≤
        ∑ w : Spec I, nonConstCount C I (extendSpec w) := by
    intro I
    have h1 : (badSpecs C I B).card * (B + 1) =
        ∑ w ∈ Finset.univ.filter
          (fun w : Spec I => ¬ GoodSpec C I B w), (B + 1) := by
      unfold badSpecs
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [h1]
    refine (Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun w _ _ => Nat.zero_le _))
    intro w hw
    rw [Finset.mem_filter] at hw
    have h2 : ¬ nonConstCount C I (extendSpec w) ≤ B := hw.2
    omega
  have hgate : ∀ (D : ThrThr2 n h) (I : Finset (Fin n)),
      (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) ≤
        ∑ j, absWeightIn (D.hidden j) I *
          FmaxSpec (D.hidden j) I := by
    intro D I
    have h1 : ∀ w : Spec I, nonConstHiddenCount D I (extendSpec w) =
        ∑ j, (if GateNonConstOnColumn (D.hidden j)
          (Column n I (extendSpec w)) then (1 : Nat) else 0) := by
      intro w
      unfold nonConstHiddenCount
      rw [Finset.card_filter]
    have h2 : (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) =
        ∑ j, gateBadSpecs (D.hidden j) I := by
      rw [Finset.sum_congr rfl (fun w _ => h1 w),
        Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold gateBadSpecs
      rw [Finset.card_filter]
    rw [h2]
    exact Finset.sum_le_sum (fun j _ =>
      gateBadSpecs_le (D.hidden j) I)
  have hsum : (∑ I ∈ 𝒥, (badSpecs C I B).card) * (B + 1) ≤
      ∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I')) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun I _ => ?_)
    refine (hmarkov I).trans ?_
    have hsplit : (∑ w : Spec I,
          nonConstCount C I (extendSpec w)) =
        (∑ w : Spec I,
          nonConstHiddenCount C.left I (extendSpec w)) +
        (∑ w : Spec I,
          nonConstHiddenCount C.right I (extendSpec w)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rfl
    rw [hsplit]
    exact Nat.add_le_add (hgate C.left I) (hgate C.right I)
  by_contra hcon
  push_neg at hcon
  obtain ⟨I0, hI0⟩ := h𝒥ne
  have hlt : (∑ _I ∈ 𝒥,
        ((∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) <
      ∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card :=
    Finset.sum_lt_sum_of_nonempty ⟨I0, hI0⟩
      (fun I hI => hcon I hI)
  have hL : (∑ _I ∈ 𝒥,
        ((∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) =
      𝒥.card * (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hR : (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card) =
      (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1)) * 𝒥.card := by
    rw [← Finset.sum_mul]
  rw [hL, hR] at hlt
  have hle : (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1)) *
        𝒥.card ≤
      𝒥.card * (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [mul_comm 𝒥.card _]
    apply Nat.mul_le_mul_right
    rw [← Finset.sum_mul]
    exact hsum
  exact lt_irrefl _ (hlt.trans_le hle)

/-- DISCHARGED conditional DISCHARGE (`hsupp` restricted to
`𝒥` named): the joint partition from
`exists_good_partition_fiber_supp` has bad-spec fraction
`≤ errBadFiber` (family-restricted form of mint_08
`badSpecs_fraction_le_errBadFiber`). -/
theorem badSpecs_fraction_le_errBadFiber_supp {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) (hk0 : 0 < k) (hkn : k ≤ n)
    (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' ∈ 𝒥, ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C (B := B) 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp (h𝒥sub hI𝒥)).2
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      m0 ≤ (suppOutside g I').card →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
    intro I' g hkI' hgW hm'
    have hsqNat : (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
        ((k * W0) * (2 ^ (n - k))) ^ 2 := by
      have hfibsq : ((2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
          (2 ^ (n - k)) ^ 2 := by
        refine (Nat.mul_le_mul_left _
          (Nat.add_le_add_right hm' 1)).trans ?_
        calc ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) *
              ((suppOutside g I').card + 1)
            = (2 ^ (zerosOutside g I').card) ^ 2 *
                (((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)) ^ 2 *
                  ((suppOutside g I').card + 1)) := by ring
          _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                4 ^ ((suppOutside g I').card) :=
              Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
          _ = (2 ^ (n - k)) ^ 2 := by
              have hcard := supp_add_zeros_card g I'
              rw [hkI'] at hcard
              have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) =
                  4 ^ ((zerosOutside g I').card +
                    (suppOutside g I').card) := by
                rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                  norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                congr 1
                ring
              rw [h1, show (zerosOutside g I').card +
                (suppOutside g I').card = n - k by omega,
                show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                ← pow_mul]
              congr 1
              ring
      calc (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
          = ((I'.card * W0) ^ 2) *
              (((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                (m0 + 1)) := by ring
        _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
            Nat.mul_le_mul_left _ hfibsq
        _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
            rw [hkI']; ring
    have hcast : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
        ((m0 : ℝ) + 1) ≤
        (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsqNat
    have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
      positivity
    have hsq2 : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
        Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
        (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
      calc ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
            Real.sqrt ((m0 : ℝ) + 1)) ^ 2
          = ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
              ((m0 : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
        _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
            push_cast; ring
    have habs := abs_le_of_sq_le_sq hsq2
      (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
        positivity)
    rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        𝒥.card : ℕ) : ℝ) ≤
      (𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          𝒥.card : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _I' : Finset (Fin n) =>
      (2 * h) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
        Real.sqrt ((m0 : ℝ) + 1))) (fun I' hI' => ?_)).trans_eq ?_
    · have hkI' : I'.card = k :=
        (Finset.mem_powersetCard.mp (h𝒥sub hI')).2
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have hLbound : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.left (Or.inl rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
          (hsupp I' hI' C.left (Or.inl rfl) j)
        push_cast at hh ⊢
        exact hh
      have hRbound : (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.right (Or.inr rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
          (hsupp I' hI' C.right (Or.inr rfl) j)
        push_cast at hh ⊢
        exact hh
      have hsum2 : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
            (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1)) +
          (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1)) :=
        add_le_add hLbound hRbound
      refine hsum2.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring
    · simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
  have hJpos : (0 : ℝ) < (𝒥.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr h𝒥ne
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hJne : (𝒥.card : ℝ) ≠ 0 := ne_of_gt hJpos
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (𝒥.card : ℝ) ≤
      (𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (𝒥.card : ℝ)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = ((2 * h * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp
        push_cast
        ring
    _ ≤ ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h2 : (2 * h * k * W0 : ℕ) ≤ (S * k * W0 : ℕ) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact hsize
        exact_mod_cast h2

/-! ## Stage 23 (mint_09): squared-growth at paper sequences

Explicit paper-parameter sequences (fragments: partition
size `n^{ε/10}`, size `n^{2.5-ε}`, good bound `n^{2-ε/2}`):
`partKSeq ε n = ⌊n^{ε/10}⌋₊`, `sizeBoundSeq ε n =
⌈n^{5/2-ε}⌉₊`, `boundBSeq ε n = ⌊n^{2-ε/2}⌋₊`,
`suppMinSeq n = ⌊n/2⌋₊`. DISCHARGED
(`sq_seq_tendsto_zero_paper`): the squared sequence in
`tendsto_errBadFiber_of_sq` (mint_08) at these sequences is
`≤ 8·W0²·n^{-4ε/5}` eventually, hence tends to `0` for
`0 < ε < 1`. The MintHypD parameter relations needed are
exactly these sequence definitions (size `2h+2 ≤ S` gives
`2h ≤ S`; `partK ≤ n` from `n^{ε/10} ≤ n` for `n ≥ 1`,
`ε < 1`); no further relations among abstract MintHypD
fields are asserted. -/

/-- Paper partition size sequence `⌊n^{ε/10}⌋₊`. -/
noncomputable def partKSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (ε / 10)⌋₊

/-- Paper size sequence `⌈n^{5/2-ε}⌉₊`. -/
noncomputable def sizeBoundSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌈(n : ℝ) ^ (5 / 2 - ε)⌉₊

/-- Paper good-bound sequence `⌊n^{2-ε/2}⌋₊`. -/
noncomputable def boundBSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (2 - ε / 2)⌋₊

/-- Support lower-bound sequence `⌊n/2⌋₊`. -/
noncomputable def suppMinSeq (n : Nat) : Nat :=
  ⌊(n : ℝ) / 2⌋₊

/-- DISCHARGED: the squared errBadFiber sequence at paper
parameters is `≤ 8·W0²·n^{-4ε/5}` eventually, hence tends
to `0` — discharging the squared-growth hypothesis of
`tendsto_errBadFiber_of_sq` at these sequences. -/
theorem sq_seq_tendsto_zero_paper {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundBSeq ε n : ℝ) + 1) ^ 2 *
          ((suppMinSeq n : ℝ) + 1))) atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)))
      atTop (nhds 0) := by
    have h1 : (0 : ℝ) < 4 * ε / 5 := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (4 * ε / 5))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop h1).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat =>
        8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5))) =
        fun n : Nat => (8 * (W0 : ℝ) ^ 2) *
          (((n : ℝ) ^ (4 * ε / 5))⁻¹) := by
      funext n
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (8 * (W0 : ℝ) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hS1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
      Real.one_le_rpow hnR (by linarith)
    have hceil : ((sizeBoundSeq ε n : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (5 / 2 - ε) := by
      unfold sizeBoundSeq
      have h1 := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) by positivity)
      linarith [h1, hS1]
    have hfloor : ((partKSeq ε n : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (by positivity)
    have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
        ((boundBSeq ε n : ℕ) : ℝ) + 1 := by
      unfold boundBSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hSuppge : (n : ℝ) / 2 ≤ ((suppMinSeq n : ℕ) : ℝ) + 1 := by
      unfold suppMinSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
          (W0 : ℝ)) ^ 2 := by
      push_cast [sizeBoundSeq, partKSeq]
      apply pow_le_pow_left₀
      · positivity
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul hceil hfloor (by positivity) (by positivity))
          (by positivity)
    have hden : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) ≤
        (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
          (((suppMinSeq n : ℕ) : ℝ) + 1) := by
      refine mul_le_mul ?_ hSuppge (by positivity) (sq_nonneg _)
      apply pow_le_pow_left₀
      · exact Real.rpow_nonneg hn0.le _
      · exact hBge
    have hnum_eq : (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
          (W0 : ℝ)) ^ 2 =
        4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
      have hadd : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) =
          (n : ℝ) ^ (5 / 2 - ε + ε / 10) :=
        (Real.rpow_add hn0 _ _).symm
      calc (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
            (W0 : ℝ)) ^ 2
          = 4 * (W0 : ℝ) ^ 2 *
              ((n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10)) ^ 2 := by
            ring
        _ = 4 * (W0 : ℝ) ^ 2 * ((n : ℝ) ^ (5 / 2 - ε + ε / 10)) ^ 2 := by
            rw [hadd]
        _ = 4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
            have hrw : ((n : ℝ) ^ (5 / 2 - ε + ε / 10)) ^ 2 =
                (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
              congr 1
              ring
            rw [hrw]
    have hden_eq : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) =
        (1 / 2) * (n : ℝ) ^ (5 - ε) := by
      calc ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)
          = ((n : ℝ) ^ (4 - ε)) * ((n : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            congr 2
            ring
        _ = (1 / 2) * ((n : ℝ) ^ (4 - ε) * (n : ℝ)) := by ring
        _ = (1 / 2) * (n : ℝ) ^ (5 - ε) := by
            rw [← Real.rpow_add_one hn0.ne']
            congr 2
            ring
    calc (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
          (((boundBSeq ε n : ℝ) + 1) ^ 2 *
            ((suppMinSeq n : ℝ) + 1))
        ≤ (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
            (W0 : ℝ)) ^ 2 /
            (((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)) := by
          gcongr
      _ = 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)) := by
          rw [hnum_eq, hden_eq]
          have hne : ((1 : ℝ) / 2) * (n : ℝ) ^ (5 - ε) ≠ 0 :=
            mul_ne_zero (by norm_num)
              (Real.rpow_pos_of_pos hn0 _).ne'
          calc (4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5)) /
                ((1 / 2) * (n : ℝ) ^ (5 - ε))
              = 8 * (W0 : ℝ) ^ 2 *
                  ((n : ℝ) ^ (5 - 2 * ε + ε / 5) /
                    (n : ℝ) ^ (5 - ε)) := by
                field_simp
                ring
            _ = 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)) := by
                rw [← Real.rpow_sub hn0]
                congr 2
                ring

/-- DISCHARGED (conditional on the named squared-growth
hypothesis for the abstract MintHypD sequences, which the
paper-parameter computation above verifies at the explicit
sequences): `errBadFiber → 0`. -/
theorem tendsto_errBadFiber_paper {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (errBadFiber (sizeBoundSeq ε) (partKSeq ε)
      (boundBSeq ε) suppMinSeq W0) atTop (nhds 0) :=
  tendsto_errBadFiber_of_sq (sq_seq_tendsto_zero_paper hε0 hε1 W0)

/-! ## Stage 24 (mint_09): collective op-count + final composition

Collective summation cost model: aggregate over specs via
fiber counts (mint_06 machinery) instead of per-assignment
pass. `collectiveOpCount C I := 2^{n-|I|} · (total
monomials)`: DISCHARGED bound on `BoundedWidth b`
(`collectiveOpCount_le_of_boundedWidth`, monomial count
banked mint_08) and saving shape
(`collectiveOpCount_saving_shape`: if the monomial-count
bound fits `≤ 2^s` with `s ≤ |I| - t`, total
`≤ 2^{n-t}`). The `+2^n` full pass of `symbolicOpCount`
(mint_05) is absent from this cost model by construction —
its justification (fiber counts computed during spec
enumeration at the stated cost) is the remaining named
analytic content of `lemma53_saving`, stated verbatim in
`capp12_gated_of_eoOf_mint09`'s doc. -/

/-- Collective-summation cost model: per-spec monomial
restriction work, no full-assignment pass. -/
def collectiveOpCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) : Nat :=
  (2 : ℕ) ^ (n - I.card) *
    (∑ i, ((transform C).poly i).mons.card)

/-- DISCHARGED: collective cost on `BoundedWidth b` is
`≤ 2^{n-|I|} · 3(2b+1)·2^{4b}`. -/
theorem collectiveOpCount_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) :
    collectiveOpCount C I ≤
      (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b))) := by
  unfold collectiveOpCount
  apply Nat.mul_le_mul_left
  refine (Finset.sum_le_card_nsmul _ _
    ((2 * b + 1) * 2 ^ (4 * b))
    (fun i _ => mons_card_le_of_boundedWidth C hb i)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]

/-- DISCHARGED (saving shape): if the monomial-count bound
fits `≤ 2^s` with `s ≤ |I| - t`, collective cost
`≤ 2^{n-t}`. At paper parameters on `BoundedWidth b`:
`s = O(b)` (from `(2b+1)·2^{4b} ≤ 2^{s}` for fixed `b`
large `n` — the hypothesis `hs` below), `|I| = k ~ n^{ε/10}`,
`t = k - s ~ n^{ε/100}`-scale eventually. -/
theorem collectiveOpCount_saving_shape {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n) :
    collectiveOpCount C I ≤ 2 ^ (n - t) := by
  refine (collectiveOpCount_le_of_boundedWidth C hb I).trans ?_
  calc (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b)))
      ≤ (2 : ℕ) ^ (n - I.card) * 2 ^ s :=
        Nat.mul_le_mul_left _ hs
    _ = 2 ^ (n - I.card + s) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (n - t) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- CONDITIONAL composition (mint_09): gated accuracy
(banked) + fiber fraction (`errBadFiber`, tendsto discharged
at paper sequences in Stage 23) + collective saving shape +
saving shape (banked). Remaining named fields verbatim:
`hsupp` restricted to `𝒥` (support lower bound on averaged
partitions), squared-growth at the abstract MintHypD
sequences (discharged at paper sequences Stage 23),
`MintHypD.sens_bound`, `FastEstimateHyp.lemma53_saving`
(collective mechanism justification: fiber counts during
spec enumeration at the stated cost). -/
theorem capp12_gated_of_eoOf_mint09 (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b W0 : Nat} {suppMin : Nat → Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ I' : Finset (Fin n), I'.card = Hd.partK n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppOutside (D.hidden j) I').card)
    (𝒥 : ∀ n : Nat, Finset (Finset (Fin n)))
    (h𝒥sub : ∀ n, 𝒥 n ⊆ Finset.powersetCard (Hd.partK n)
      Finset.univ)
    (h𝒥ne : ∀ n, (𝒥 n).Nonempty) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        ((badSpecs C I (Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - Hd.partK n) ≤
          errBadFiber Hd.sizeBound Hd.partK Hd.boundB suppMin
            W0 n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      collectiveOpCount C I ≤ 2 ^ (n - t)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb I s t hs hst htI hIn =>
      collectiveOpCount_saving_shape C hb I hs hst htI hIn,
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · have hsize : 2 * h ≤ Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ Hd.sizeBound n := hgate
      omega
    obtain ⟨I, hkI, hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C (𝒥 n) (h𝒥sub n)
        (h𝒥ne n) hk0 (Hd.partK_le n) hsize
        (fun D hD j => hW C hgate D hD j)
        (fun I' hI' D hD j => hsupp C hgate I'
          (Finset.mem_powersetCard.mp (h𝒥sub n hI')).2 D hD j)
    exact ⟨I, hkI, hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ W0 n

/-! ## Stage 25 (mint_10): hsupp discharge routes + union bound

`hsupp|𝒥` discharge routes DISCHARGED here:
- Support-size route: if every hidden gate has support
  `|suppAll g| ≥ m0 + k`, then EVERY `k`-partition has
  outside support `≥ m0` (`suppOutsideCount_ge_of_support_ge`),
  so `𝒥 = powersetCard k univ` works with no restriction.
- Union/Markov route: per gate,
  `(s_g - m0 + 1) · #{I : suppOutsideCount < m0} ≤
  s_g · C(n-1,k-1)` (`card_bad_support_le`, double-counting
  `∑_I |supp∩I| = s_g·C(n-1,k-1)` + Markov), and the union
  bound over `2h` gates (`exists_partition_support_ge` under
  the packaged hypothesis `2h·n·C(n-1,k-1) < C(n,k)`).
  At paper parameters the packaged condition is
  `2h·k < n`-equivalent (via `k·C(n,k) = n·C(n-1,k-1)`),
  FALSE for `h ~ n^{2.5}`: Markov/union is insufficient
  there — exact gap recorded (needs hypergeometric tail /
  Thm 4.5 search, named). -/

/-- Full support of a gate. -/
def suppAll {n : Nat} (g : ThrGate n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => g.w j ≠ 0)

/-- DISCHARGED: outside support is support minus inside. -/
theorem suppOutsideCount_eq {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    (suppOutside g I).card =
      (suppAll g).card - ((suppAll g) ∩ I).card := by
  have hset : suppOutside g I = suppAll g \ I := by
    ext j
    simp only [suppOutside, suppAll, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hset]
  have h := Finset.card_sdiff_add_card_inter (suppAll g) I
  omega

/-- DISCHARGED (support-size route): if `|suppAll g| ≥ m0 + k`
then every `k`-partition has outside support `≥ m0`. -/
theorem suppOutsideCount_ge_of_support_ge {n : Nat}
    (g : ThrGate n) {I : Finset (Fin n)} {k m0 : Nat}
    (hk : I.card = k) (hsupp : m0 + k ≤ (suppAll g).card) :
    m0 ≤ (suppOutside g I).card := by
  have hle : ((suppAll g) ∩ I).card ≤ k := by
    rw [← hk]
    exact Finset.card_le_card Finset.inter_subset_right
  rw [suppOutsideCount_eq]
  omega

/-- DISCHARGED (double count): `∑_{I:|I|=k} |supp∩I| =
|s|·C(n-1,k-1)`. -/
theorem sum_card_inter_powersetCard {n : Nat}
    (T : Finset (Fin n)) {k : Nat} (hk : 0 < k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ, (T ∩ I).card) =
      T.card * ((n - 1).choose (k - 1)) := by
  have h1 : ∀ I : Finset (Fin n), (T ∩ I).card =
      ∑ j ∈ T, (if j ∈ I then (1 : Nat) else 0) := by
    intro I
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun I _ => h1 I), Finset.sum_comm]
  calc (∑ j ∈ T, ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if j ∈ I then (1 : Nat) else 0))
      = ∑ _j ∈ T, ((n - 1).choose (k - 1)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.card_filter, card_powersetCard_mem j hk]
    _ = T.card * ((n - 1).choose (k - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- DISCHARGED (per-gate Markov bound): partitions with
outside support `< m0` number at most
`s_g·C(n-1,k-1)/(s_g-m0+1)` in product form. -/
theorem card_bad_support_le {n : Nat} (g : ThrGate n)
    {k m0 : Nat} (hk : 0 < k) (hm : m0 ≤ (suppAll g).card) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside g I).card < m0)).card *
      ((suppAll g).card - m0 + 1) ≤
      (suppAll g).card * ((n - 1).choose (k - 1)) := by
  have hmarkov : ∀ I ∈ Finset.powersetCard k Finset.univ,
      (if (suppOutside g I).card < m0
        then (suppAll g).card - m0 + 1 else 0) ≤
        ((suppAll g) ∩ I).card := by
    intro I _
    by_cases hbad : (suppOutside g I).card < m0
    · rw [if_pos hbad]
      have heq := suppOutsideCount_eq g I
      have hle : ((suppAll g) ∩ I).card ≤ (suppAll g).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h2 : (suppAll g).card - ((suppAll g) ∩ I).card < m0 := by
        rw [← heq]; exact hbad
      omega
    · rw [if_neg hbad]
      exact Nat.zero_le _
  calc ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside g I).card < m0)).card *
        ((suppAll g).card - m0 + 1)
      = ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if (suppOutside g I).card < m0
            then (suppAll g).card - m0 + 1 else 0) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I ∈ Finset.powersetCard k Finset.univ,
          ((suppAll g) ∩ I).card :=
        Finset.sum_le_sum hmarkov
    _ = (suppAll g).card * ((n - 1).choose (k - 1)) :=
        sum_card_inter_powersetCard (suppAll g) hk

/-- DISCHARGED (union bound, packaged hypothesis form):
under `(2h)·n·C(n-1,k-1) < C(n,k)` and per-gate support
`≥ m0`, some `k`-partition has outside support `≥ m0` for
every hidden gate. At paper parameters the packaged
hypothesis is equivalent to `2h·k < n` (via
`k·C(n,k) = n·C(n-1,k-1)`), which fails — Markov/union is
insufficient there; exact gap recorded in loop file. -/
theorem exists_partition_support_ge {n h : Nat}
    (C : XorThrThr2 n h) {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card)
    (hpack : (2 * h) * n * ((n - 1).choose (k - 1)) <
      n.choose k) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  have hgatebound : ∀ g : ThrGate n, m0 ≤ (suppAll g).card →
      ((Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside g I).card < m0)).card ≤
        n * ((n - 1).choose (k - 1)) := by
    intro g hg
    have h1 := card_bad_support_le g hk hg (m0 := m0)
    have hsg : (suppAll g).card ≤ n := by
      calc (suppAll g).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    have hpos : 0 < (suppAll g).card - m0 + 1 := by omega
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card
        ≤ ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card *
          ((suppAll g).card - m0 + 1) :=
          Nat.le_mul_of_pos_right _ hpos
      _ ≤ (suppAll g).card * ((n - 1).choose (k - 1)) := h1
      _ ≤ n * ((n - 1).choose (k - 1)) :=
          Nat.mul_le_mul hsg (Nat.le_refl _)
  set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
    (Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside (C.left.hidden j) I).card < m0) with hBadLdef
  set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
    (Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside (C.right.hidden j) I).card < m0) with hBadRdef
  set U : Finset (Finset (Fin n)) :=
    (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR) with hUdef
  have hboundL : (Finset.univ.biUnion BadL).card ≤
      h * (n * ((n - 1).choose (k - 1))) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (n * ((n - 1).choose (k - 1))) (fun j _ => ?_)).trans_eq ?_
    · exact hgatebound _ (hsuppAll C.left (Or.inl rfl) j)
    · simp
  have hboundR : (Finset.univ.biUnion BadR).card ≤
      h * (n * ((n - 1).choose (k - 1))) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (n * ((n - 1).choose (k - 1))) (fun j _ => ?_)).trans_eq ?_
    · exact hgatebound _ (hsuppAll C.right (Or.inr rfl) j)
    · simp
  have hUbound : U.card ≤ (2 * h) * n * ((n - 1).choose (k - 1)) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h := Nat.add_le_add hboundL hboundR
    refine h.trans_eq ?_
    ring
  have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
    rw [Finset.card_powersetCard]
    simp
  have hex : ∃ I ∈ Finset.powersetCard k Finset.univ, I ∉ U := by
    by_contra hnone
    push_neg at hnone
    have hsub : Finset.powersetCard k Finset.univ ⊆ U := hnone
    have hle := Finset.card_le_card hsub
    rw [hcardpow] at hle
    omega
  obtain ⟨I, hImem, hInot⟩ := hex
  have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
  refine ⟨I, hkI, ?_⟩
  intro D hD j
  by_contra hbad
  push_neg at hbad
  apply hInot
  rw [hUdef, Finset.mem_union]
  rcases hD with rfl | rfl
  · left
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, by
      rw [hBadLdef]
      exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩
  · right
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, by
      rw [hBadRdef]
      exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩

/-- DISCHARGED (support-size route, `𝒥` form): if every hidden
gate has `|suppAll g| ≥ m0 + k`, then `𝒥 = powersetCard k univ`
is nonempty (given `0<k≤n`) and `hsupp|𝒥` holds for every
`I ∈ 𝒥` — no restriction or density hypothesis needed. -/
theorem hsupp_of_support_ge {n h : Nat} (C : XorThrThr2 n h)
    {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 + k ≤ (suppAll (D.hidden j)).card) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  refine ⟨Finset.powersetCard k Finset.univ, Finset.Subset.refl _,
    ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  · intro I hI D hD j
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    exact suppOutsideCount_ge_of_support_ge _ hkI
      (hsuppAll D hD j)

/-- DISCHARGED (union-route `𝒥` form): under the packaged
hypothesis, the good-support family `𝒥` (partitions with
outside support `≥ m0` at every hidden gate) is nonempty and
`hsupp|𝒥` holds by construction. At paper parameters the
packaged hypothesis is `2h·k < n`-shaped and fails (see loop
record): this route is sufficient but not paper-feasible via
Markov alone. -/
theorem exists_J_hsupp_of_packaged {n h : Nat}
    (C : XorThrThr2 n h) {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card)
    (hpack : (2 * h) * n * ((n - 1).choose (k - 1)) <
      n.choose k) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  obtain ⟨I, hkI, hgood⟩ :=
    exists_partition_support_ge C hk hkn hsuppAll hpack
  refine ⟨{I}, ?_, Finset.singleton_nonempty I, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hkI⟩
  · intro x hx D hD j
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact hgood D hD j


/-! ## Stage 26 (mint_10): squared-growth abstract relations

`MintHypD` alone does NOT entail squared-growth: its only
sequence relation is `partK_le` (see
`not_tendsto_sq_partK_le_sample`: `partK n = n`, constant
other sequences give squared seq `n²`). The missing
relations, exactly, are eventual numerator/denominator
growth bounds (`sq_tendsto_zero_of_relations`): numerator
`≤ C1·n^a`, denominator `≥ c·n^b`, `a < b`. The paper
sequences satisfy them with `a = 5-2ε+ε/5`,
`b = 5-ε`, `C1 = 4W0²`, `c = 1/2`
(`paper_num_bound`, `paper_den_bound` DISCHARGED from the
sequence definitions). Hence for a `MintHypD` whose
sequences are identified with the paper sequences,
`errBadFiber → 0` (`tendsto_errBadFiber_of_mintHypD_paper`). -/

/-- DISCHARGED (relations form): eventual numerator /
denominator growth bounds with `a < b` give squared-seq
tendsto `0`. -/
theorem sq_tendsto_zero_of_relations
    {sizeBound partK boundB suppMin : Nat → Nat} {W0 : Nat}
    {C1 c a b : ℝ} (hC1 : 0 ≤ C1) (hc : 0 < c) (hab : a < b)
    (hnum : ∀ᶠ (n : Nat) in atTop,
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 ≤
        C1 * (n : ℝ) ^ a)
    (hden : ∀ᶠ (n : Nat) in atTop,
      c * (n : ℝ) ^ b ≤
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1))) :
    Tendsto (fun n : Nat =>
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1)))
      atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => (C1 / c) * (n : ℝ) ^ (a - b))
      atTop (nhds 0) := by
    have hba : (0 : ℝ) < b - a := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (b - a))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop hba).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat => (C1 / c) * (n : ℝ) ^ (a - b)) =
        fun n : Nat => (C1 / c) * (((n : ℝ) ^ (b - a))⁻¹) := by
      funext n
      rw [show a - b = -(b - a) by ring,
        Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (C1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [hnum, hden, eventually_ge_atTop 1]
      with n hn1 hn2 hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    calc (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
          (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1))
        ≤ (C1 * (n : ℝ) ^ a) / (c * (n : ℝ) ^ b) := by
          gcongr
      _ = (C1 / c) * ((n : ℝ) ^ a / (n : ℝ) ^ b) := by
          have hnb : (n : ℝ) ^ b ≠ 0 :=
            (Real.rpow_pos_of_pos hn0 _).ne'
          field_simp
      _ = (C1 / c) * (n : ℝ) ^ (a - b) := by
          rw [← Real.rpow_sub hn0]

/-- DISCHARGED: paper-sequence numerator growth bound. -/
theorem paper_num_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (W0 : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
        (4 * (W0 : ℝ) ^ 2) * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hS1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
    Real.one_le_rpow hnR (by linarith)
  have hceil : ((sizeBoundSeq ε n : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 - ε) := by
    unfold sizeBoundSeq
    have h1 := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) by positivity)
    linarith
  have hfloor : ((partKSeq ε n : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
    unfold partKSeq
    exact Nat.floor_le (by positivity)
  have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
      (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) * (W0 : ℝ)) ^ 2 := by
    push_cast [sizeBoundSeq, partKSeq]
    apply pow_le_pow_left₀
    · positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul hceil hfloor (by positivity) (by positivity))
        (by positivity)
  refine hnum.trans_eq ?_
  have hadd : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) =
      (n : ℝ) ^ (5 / 2 - ε + ε / 10) := (Real.rpow_add hn0 _ _).symm
  calc (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) * (W0 : ℝ)) ^ 2
      = 4 * (W0 : ℝ) ^ 2 *
          ((n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10)) ^ 2 := by ring
    _ = 4 * (W0 : ℝ) ^ 2 * ((n : ℝ) ^ (5 - 2 * ε + ε / 5)) := by
        rw [hadd]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 1
        ring
    _ = (4 * (W0 : ℝ) ^ 2) * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by ring

/-- DISCHARGED: paper-sequence denominator growth bound. -/
theorem paper_den_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      (1 / 2) * (n : ℝ) ^ (5 - ε) ≤
        (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
          (((suppMinSeq n : ℕ) : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
      ((boundBSeq ε n : ℕ) : ℝ) + 1 := by
    unfold boundBSeq
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hSuppge : (n : ℝ) / 2 ≤ ((suppMinSeq n : ℕ) : ℝ) + 1 := by
    unfold suppMinSeq
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hden : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) ≤
      (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
        (((suppMinSeq n : ℕ) : ℝ) + 1) := by
    refine mul_le_mul ?_ hSuppge (by positivity) (sq_nonneg _)
    apply pow_le_pow_left₀
    · exact Real.rpow_nonneg hn0.le _
    · exact hBge
  have heq : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) =
      (1 / 2) * (n : ℝ) ^ (5 - ε) := by
    calc ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)
        = ((n : ℝ) ^ (4 - ε)) * ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          congr 2
          ring
      _ = (1 / 2) * ((n : ℝ) ^ (4 - ε) * (n : ℝ)) := by ring
      _ = (1 / 2) * (n : ℝ) ^ (5 - ε) := by
          rw [← Real.rpow_add_one hn0.ne']
          congr 2
          ring
  rw [heq] at hden
  exact hden

/-- DISCHARGED (via relations): squared growth at paper
sequences, from the two relation bounds above. -/
theorem sq_tendsto_zero_paper_via_relations {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundBSeq ε n : ℝ) + 1) ^ 2 *
          ((suppMinSeq n : ℝ) + 1))) atTop (nhds 0) :=
  sq_tendsto_zero_of_relations (by positivity) (by norm_num)
    (show 5 - 2 * ε + ε / 5 < 5 - ε by linarith)
    (paper_num_bound hε0 hε1 W0) (paper_den_bound hε0 hε1)

/-- DISCHARGED: for a `MintHypD` identified with the paper
sequences, `errBadFiber → 0`. The identification
hypotheses are exactly the relations `MintHypD` omits. -/
theorem tendsto_errBadFiber_of_mintHypD_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) (Hd : MintHypD)
    (hS : Hd.sizeBound = sizeBoundSeq ε)
    (hk : Hd.partK = partKSeq ε) (hB : Hd.boundB = boundBSeq ε)
    {suppMin : Nat → Nat} (hm : suppMin = suppMinSeq) :
    Tendsto (errBadFiber Hd.sizeBound Hd.partK Hd.boundB
      suppMin W0) atTop (nhds 0) := by
  rw [hS, hk, hB, hm]
  exact tendsto_errBadFiber_paper hε0 hε1 W0

/-- DISCHARGED (non-entailment): `partK_le` alone (sample:
`partK n = n ≤ n`, other sequences constant) does not give
squared-growth — the squared seq is `n²`. -/
theorem not_tendsto_sq_partK_le_sample :
    ¬ Tendsto (fun n : Nat =>
      (((1 * n * 1 : ℕ) : ℝ)) ^ 2 /
        (((0 : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1))) atTop (nhds 0) := by
  have heq : (fun n : Nat =>
        (((1 * n * 1 : ℕ) : ℝ)) ^ 2 /
          (((0 : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1))) =
      fun n : Nat => (n : ℝ) ^ 2 := by
    funext n
    norm_num
  rw [heq]
  intro h
  have hlt : ∀ᶠ (n : Nat) in atTop, (n : ℝ) ^ 2 < 1 :=
    h.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hn1, hn2⟩ := (hlt.and (eventually_ge_atTop 2)).exists
  have hge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  linarith

/-! ## Stage 27 (mint_10): collective procedure + lemma53 saving shape

Procedure formalized: `collectiveEstimate` enumerates specs
`w : Spec I`, evaluates the exact per-column estimate on the
good specs, and averages with denominator `2^{n-|I|}`
(`avgEstimate` shape). Correctness DISCHARGED:
`collectiveEstimate_eq` — it equals the average of
`columnAcceptProb` over good specs (per-column exactness is
banked `estimateColumn_exact`; accuracy against
`acceptProb` then follows from banked `avgEstimate_accurate`
under its named hypotheses).

Cost model: `collectiveTotalCost R C I = R · collectiveOpCount C I`
where `R` counts Thm 5.2 choices `a(z,r)` enumerated
(fragment, loop_research_tcb_01: `r ~ [2^{n^{ε/100}}]`, polys
`Pr,a` of degree `n^{1-ε/6}`). DISCHARGED saving shape
(`collectiveTotalCost_le`): if `R ≤ 2^u`, the BoundedWidth
monomial bound fits `≤ 2^s` with `s ≤ |I|-t`, and
`u + t' ≤ t`, total `≤ 2^{n-t'}`. Paper fit: `u ~ n^{ε/100}`,
`t ~ |I| ~ n^{ε/10} ≫ u`, `t' = n^{ε/100}` satisfies
`u + t' ≤ t` eventually — no exponent collision at paper
parameters (exact criterion: collision iff `u ≥ t`,
`no_saving_of_choice_exponent_ge`). Remaining named residue
inside `lemma53_saving`: (i) our exact indicator polys are
NOT Thm 5.2's degree-`n^{1-ε/6}` polys — the choice count
`R ≤ 2^{n^{ε/100}}` for a Thm 5.2-style family realizing
`1hotSUM` on good columns is the unproved analytic input;
(ii) fiber counts computed during spec enumeration at
`collectiveOpCount` cost (the `+2^n` pass avoidance from
mint_09) is a cost-model definition here, not a procedural
theorem. -/

/-- Collective procedure: spec enumeration + per-column
exact estimates averaged over good specs. -/
noncomputable def collectiveEstimate {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat) : ℝ :=
  avgEstimate C I B (fun w => estimateColumn C I (extendSpec w))

/-- DISCHARGED correctness: the collective estimate is the
average of `columnAcceptProb` over good specs. -/
theorem collectiveEstimate_eq {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) :
    collectiveEstimate C I B =
      (∑ w ∈ Finset.univ.filter (fun w => GoodSpec C I B w),
        columnAcceptProb C I (extendSpec w)) /
        (2 : ℝ) ^ (n - I.card) := by
  simp [collectiveEstimate, avgEstimate, estimateColumn]

/-- DISCHARGED accuracy (conditional on the banked
`avgEstimate_accurate` hypotheses, with per-column error
`0`): the collective estimate approximates `acceptProb`
with error `≤ errBadVal` under the bad-spec fraction
hypothesis `hbad`. -/
theorem collectiveEstimate_accurate {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat)
    (errBadVal : ℝ) (hIcard : I.card ≤ n)
    (hident : ∑ w : Spec I,
        columnAcceptProb C I (extendSpec w) =
      (2 : ℝ) ^ (n - I.card) * C.acceptProb)
    (hcard : (Fintype.card (Spec I) : ℝ) =
      (2 : ℝ) ^ (n - I.card))
    (hbad : ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card /
      (2 : ℝ) ^ n ≤ errBadVal) :
    |collectiveEstimate C I B - C.acceptProb| ≤ errBadVal := by
  have h := avgEstimate_accurate C I B
    (fun w => estimateColumn C I (extendSpec w)) 0 errBadVal
    le_rfl hIcard (fun w _ => by simp [estimateColumn])
    hident hcard hbad
  simpa [collectiveEstimate] using h

/-- Total collective cost over `R` enumerated choices. -/
def collectiveTotalCost {n h : Nat} (R : Nat)
    (C : XorThrThr2 n h) (I : Finset (Fin n)) : Nat :=
  R * collectiveOpCount C I

/-- DISCHARGED (saving shape with choice enumeration):
`R ≤ 2^u`, BoundedWidth monomial bound `≤ 2^s`,
`s ≤ |I|-t`, `u + t' ≤ t` give total `≤ 2^{n-t'}`. -/
theorem collectiveTotalCost_le {n h : Nat} (R : Nat)
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t u t' : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n) (hR : R ≤ 2 ^ u) (hut : u + t' ≤ t) :
    collectiveTotalCost R C I ≤ 2 ^ (n - t') := by
  unfold collectiveTotalCost
  calc R * collectiveOpCount C I
      ≤ 2 ^ u * 2 ^ (n - t) :=
        Nat.mul_le_mul hR
          (collectiveOpCount_saving_shape C hb I hs hst htI hIn)
    _ = 2 ^ (u + (n - t)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (n - t') :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- DISCHARGED (exact collision criterion): if the choice
exponent `u` is at least the saving exponent `t`, the
bound `2^{n-t+u}` is `≥ 2^n` — no saving is concluded.
At paper parameters `u ~ n^{ε/100} ≪ t ~ n^{ε/10}`. -/
theorem no_saving_of_choice_exponent_ge {n t u : Nat}
    (h : t ≤ u) (ht : t ≤ n) :
    (2 : ℕ) ^ n ≤ 2 ^ (n - t + u) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Stage 28 (mint_11): hypergeometric moment tail

Exact hypergeometric counting replaces mint_10's Markov
packaged condition. For `T = suppAll g`, `s = |T|`:
`∑_{|I|=k} C(|T∩I|, t) = C(s,t)·C(n-t, k-t)` (double count
over `t`-subsets `U ⊆ T`, `U ⊆ I`), and Markov on the
`t`-th binomial moment gives, for `j0 ≤ s`, `t ≤ j0`:

`#{I : |T∩I| ≥ j0} · ((n-t+1)(j0-t+1))^t ≤ C(n,k)·(s·k)^t`

(cross-multiplied Nat form via `Nat.choose_mul` and
descFactorial bounds — no division). Union over `2h`
gates (`exists_partition_support_ge_hyper`) under the
packaged moment condition
`(2h)·(s_g·k)^t < ((n-t+1)(j0_g-t+1))^t`, `j0_g = s_g-m0+1`.
Paper-parameter reading (loop record): the condition is
a margin condition `s_g - m0 ≳ s_g·k/n + t`; with
`s_g ~ n/2`, `t ~ k/8` it holds with ratio `~4/5` and
`(5/4)^t` eventually beats `2h ~ n^{2.5}` — but gates
with `s_g ≤ m0` (e.g. coordinate gates) have tail `= 1`:
exact obstruction, unchanged. This is Thm 4.5's
selection content (existence by counting); searching
for `I` at Thm 4.5 runtime is not modelled (see
MintHypF doc). -/

/-- DISCHARGED (counting): `k`-sets containing a fixed
`t`-set `U` number `C(n-t, k-t)`. -/
theorem card_powersetCard_filter_subset {n : Nat}
    (U : Finset (Fin n)) {k t : Nat} (hU : U.card = t)
    (htk : t ≤ k) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => U ⊆ I)).card = (n - t).choose (k - t) := by
  have hbij : ((Finset.powersetCard k Finset.univ).filter
        (fun I => U ⊆ I)).card =
      (Finset.powersetCard (k - t) (Finset.univ \ U)).card := by
    apply Finset.card_bij (fun I _ => I \ U)
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI.2, hI.1.2, hU]
    · intro I hI J hJ hEq
      rw [Finset.mem_filter] at hI hJ
      have eI : I \ U ∪ U = I := Finset.sdiff_union_of_subset hI.2
      have eJ : J \ U ∪ U = J := Finset.sdiff_union_of_subset hJ.2
      rw [← eI, ← eJ, hEq]
    · intro V hV
      rw [Finset.mem_powersetCard] at hV
      have hdisj : Disjoint V U := by
        rw [Finset.disjoint_left]
        intro x hxV hxU
        have hx := hV.1 hxV
        rw [Finset.mem_sdiff] at hx
        exact hx.2 hxU
      refine ⟨V ∪ U, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hV.2, hU,
          Nat.sub_add_cancel htk]
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxU⟩
          · exact hx
          · exact (hxU hx).elim
        · intro hx
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩
  rw [hbij, Finset.card_powersetCard]
  have hc : (Finset.univ \ U).card = n - t := by
    rw [Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ U), hU]
    simp
  rw [hc]

/-- DISCHARGED (hypergeometric moment identity):
`∑_{|I|=k} C(|T∩I|, t) = C(|T|,t)·C(n-t, k-t)`. -/
theorem sum_choose_card_inter_powersetCard {n : Nat}
    (T : Finset (Fin n)) {k t : Nat} (htk : t ≤ k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      (T ∩ I).card.choose t) =
      T.card.choose t * (n - t).choose (k - t) := by
  have h1 : ∀ I : Finset (Fin n), (T ∩ I).card.choose t =
      ∑ U ∈ Finset.powersetCard t T,
        (if U ⊆ I then (1 : Nat) else 0) := by
    intro I
    have hset : Finset.powersetCard t (T ∩ I) =
        (Finset.powersetCard t T).filter (fun U => U ⊆ I) := by
      ext U
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨Finset.Subset.trans hsub
          Finset.inter_subset_left, hcard⟩,
          Finset.Subset.trans hsub Finset.inter_subset_right⟩
      · rintro ⟨⟨hsubT, hcard⟩, hsubI⟩
        exact ⟨Finset.subset_inter hsubT hsubI, hcard⟩
    calc (T ∩ I).card.choose t
        = (Finset.powersetCard t (T ∩ I)).card := by
          rw [Finset.card_powersetCard]
      _ = ∑ U ∈ Finset.powersetCard t T,
            (if U ⊆ I then (1 : Nat) else 0) := by
          rw [hset, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun I _ => h1 I), Finset.sum_comm]
  calc (∑ U ∈ Finset.powersetCard t T,
        ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if U ⊆ I then (1 : Nat) else 0))
      = ∑ _U ∈ Finset.powersetCard t T,
          (n - t).choose (k - t) := by
        apply Finset.sum_congr rfl
        intro U hU
        rw [Finset.mem_powersetCard] at hU
        rw [← Finset.card_filter]
        exact card_powersetCard_filter_subset U hU.2 htk
    _ = T.card.choose t * (n - t).choose (k - t) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
          Finset.card_powersetCard]

/-- DISCHARGED: `(m-t+1)^t ≤ m.descFactorial t` for
`t ≤ m`. -/
theorem pow_le_descFactorial_self : ∀ {m t : Nat}, t ≤ m →
    (m - t + 1) ^ t ≤ m.descFactorial t := by
  intro m t
  induction t with
  | zero => intro; simp
  | succ t ih =>
    intro ht
    have ht' : t ≤ m := le_trans (Nat.le_succ t) ht
    have e1 : m - (t + 1) + 1 = m - t := by omega
    rw [e1, Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) t).trans (ih ht'))

/-- DISCHARGED: `m.descFactorial t ≤ m^t`. -/
theorem descFactorial_le_pow_self : ∀ {m t : Nat},
    m.descFactorial t ≤ m ^ t := by
  intro m t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m t) ih

/-- DISCHARGED (hypergeometric moment tail, product
form): `#{I : |T∩I| ≥ j0} · ((n-t+1)(j0-t+1))^t ≤
C(n,k)·(|T|·k)^t`. -/
theorem card_bad_support_le_moment {n : Nat}
    (T : Finset (Fin n)) {k t j0 : Nat}
    (htk : t ≤ k) (htj : t ≤ j0) (hj0 : j0 ≤ T.card)
    (hkn : k ≤ n) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => j0 ≤ (T ∩ I).card)).card *
        (((n - t + 1) * (j0 - t + 1)) ^ t) ≤
      n.choose k * ((T.card * k) ^ t) := by
  have hmarkov : ((Finset.powersetCard k Finset.univ).filter
        (fun I => j0 ≤ (T ∩ I).card)).card * j0.choose t ≤
      T.card.choose t * (n - t).choose (k - t) := by
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card * j0.choose t
        = ∑ _I ∈ (Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card), j0.choose t := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ (Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card), (T ∩ I).card.choose t :=
          Finset.sum_le_sum (fun I hI =>
            Nat.choose_le_choose t
              (Finset.mem_filter.mp hI).2)
      _ ≤ ∑ I ∈ Finset.powersetCard k Finset.univ,
            (T ∩ I).card.choose t :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun I _ _ => Nat.zero_le _)
      _ = T.card.choose t * (n - t).choose (k - t) :=
          sum_choose_card_inter_powersetCard T htk
  have hfact : ∀ m : Nat, Nat.factorial t * m.choose t ≤ m ^ t := by
    intro m
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact descFactorial_le_pow_self
  have hnk : t ≤ n := le_trans htk hkn
  have hid : n.choose t * (n - t).choose (k - t) =
      n.choose k * k.choose t := (Nat.choose_mul htk).symm
  have hkey : ((Finset.powersetCard k Finset.univ).filter
        (fun I => j0 ≤ (T ∩ I).card)).card *
        (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t) ≤
      n.choose k * ((T.card * k) ^ t) := by
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card *
          (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t)
        = (Nat.factorial t * (((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card *
            j0.choose t)) * (Nat.factorial t * n.choose t) := by ring
      _ ≤ (Nat.factorial t * (T.card.choose t * (n - t).choose (k - t))) *
            (Nat.factorial t * n.choose t) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hmarkov)
      _ = (Nat.factorial t * T.card.choose t) *
            (Nat.factorial t * (n.choose t * (n - t).choose (k - t))) := by
          ring
      _ = (Nat.factorial t * T.card.choose t) *
            (Nat.factorial t * (n.choose k * k.choose t)) := by rw [hid]
      _ = ((Nat.factorial t * T.card.choose t) * (Nat.factorial t * k.choose t)) *
            n.choose k := by ring
      _ ≤ (T.card ^ t * k ^ t) * n.choose k :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (hfact T.card) (hfact k))
      _ = n.choose k * ((T.card * k) ^ t) := by
          rw [mul_pow]; ring
  have hn1 : (n - t + 1) ^ t ≤ Nat.factorial t * n.choose t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_self hnk
  have hj1 : (j0 - t + 1) ^ t ≤ Nat.factorial t * j0.choose t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_self htj
  calc ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
        (((n - t + 1) * (j0 - t + 1)) ^ t)
      = ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          ((n - t + 1) ^ t * (j0 - t + 1) ^ t) := by rw [mul_pow]
    _ ≤ ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          ((Nat.factorial t * n.choose t) * (Nat.factorial t * j0.choose t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hn1 hj1)
    _ = ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t) := by ring
    _ ≤ n.choose k * ((T.card * k) ^ t) := hkey

/-- DISCHARGED (hypergeometric union, packaged
condition): under the per-gate moment packaged
condition, some `k`-partition has outside support
`≥ m0` at every hidden gate. At paper parameters the
packaged condition is the margin condition discussed
in the section doc; gates with `s_g ≤ m0` violate it
(tail `= 1`, exact obstruction). -/
theorem exists_partition_support_ge_hyper {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  by_cases hh : h = 0
  · subst hh
    have hne : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨I, hI⟩ := hne
    exact ⟨I, (Finset.mem_powersetCard.mp hI).2,
      fun D _ j => Fin.elim0 j⟩
  · have hh0 : 0 < h := Nat.pos_of_ne_zero hh
    have hgatebound : ∀ (D : ThrThr2 n h),
        D = C.left ∨ D = C.right → ∀ j,
        (((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card < m0)).card *
          (2 * h) < n.choose k) := by
      intro D hD j
      by_cases hbad0 : ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card <
            m0)).card = 0
      · rw [hbad0]
        simpa using Nat.choose_pos hkn
      have hbadpos : 0 < ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card <
            m0)).card := Nat.pos_of_ne_zero hbad0
      obtain ⟨hm0s, htj, hlt⟩ := hpack D hD j
      set g := D.hidden j with hgdef
      set s := (suppAll g).card with hsdef
      set j0 := s - m0 + 1 with hj0def
      have hbadEq : ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)) =
          ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ ((suppAll g) ∩ I).card)) := by
        apply Finset.filter_congr
        intro I _
        have heq := suppOutsideCount_eq g I
        have hle : ((suppAll g) ∩ I).card ≤ s :=
          Finset.card_le_card Finset.inter_subset_left
        constructor <;> intro hbad <;> omega
      have hmoment := card_bad_support_le_moment (suppAll g)
        htk htj (show j0 ≤ (suppAll g).card by omega) hkn
      rw [← hbadEq] at hmoment
      have hpos : 0 < (s * k) ^ t := by
        apply Nat.pow_pos
        have hs1 : 0 < s := by omega
        exact Nat.mul_pos hs1 hk
      have hmul : (((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card *
            (2 * h)) * ((s * k) ^ t) <
          (n.choose k) * ((s * k) ^ t) := by
        calc (((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              (2 * h)) * ((s * k) ^ t)
            = ((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              ((2 * h) * ((s * k) ^ t)) := by ring
          _ < ((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              (((n - t + 1) * (j0 - t + 1)) ^ t) :=
              mul_lt_mul_of_pos_left hlt hbadpos
          _ ≤ n.choose k * ((s * k) ^ t) := hmoment
      exact Nat.lt_of_mul_lt_mul_right hmul
    set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside (C.left.hidden j) I).card < m0)
      with hBadLdef
    set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside (C.right.hidden j) I).card < m0)
      with hBadRdef
    set U : Finset (Finset (Fin n)) :=
      (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR)
      with hUdef
    have hsumL : (∑ j, (BadL j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadL j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.left (Or.inl rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsumR : (∑ j, (BadR j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadR j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.right (Or.inr rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hUbound : U.card < n.choose k := by
      have hUle : U.card ≤ (∑ j, (BadL j).card) +
          (∑ j, (BadR j).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_biUnion_le
            Finset.card_biUnion_le)
      have hmul : ((∑ j, (BadL j).card) +
            (∑ j, (BadR j).card)) * (2 * h) <
          n.choose k * (2 * h) := by
        rw [Nat.add_mul]
        have h := Nat.add_lt_add hsumL hsumR
        refine h.trans_eq ?_
        ring
      have hlt : (∑ j, (BadL j).card) +
            (∑ j, (BadR j).card) < n.choose k :=
        Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      rw [Finset.card_powersetCard]
      simp
    have hex : ∃ I ∈ Finset.powersetCard k Finset.univ,
        I ∉ U := by
      by_contra hnone
      push_neg at hnone
      have hle := Finset.card_le_card hnone
      rw [hcardpow] at hle
      omega
    obtain ⟨I, hImem, hInot⟩ := hex
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
    refine ⟨I, hkI, ?_⟩
    intro D hD j
    by_contra hbad
    push_neg at hbad
    apply hInot
    rw [hUdef, Finset.mem_union]
    rcases hD with rfl | rfl
    · left
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadLdef]
        exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩
    · right
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadRdef]
        exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩

/-- DISCHARGED (hypergeometric `𝒥` form): under the
packaged moment condition, the good-support family is
nonempty (singleton form) and `hsupp|𝒥` holds. -/
theorem exists_J_hsupp_of_hyperpack {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  obtain ⟨I, hkI, hgood⟩ :=
    exists_partition_support_ge_hyper C hk hkn hm0 htk hpack
  refine ⟨{I}, ?_, Finset.singleton_nonempty I, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hkI⟩
  · intro x hx D hD j
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact hgood D hD j

/-! ## Stage 29 (mint_11): Thm 5.2 choice family

Fragment (loop_research_tcb_01, Thm 5.2): outputs
`{P_{r,a} ∈ (F₂[x₁,…,x_m])^{m+1}}` of degree
`n^{1-ε/6}`, a choice `a(z,r)` per pair `(z,r)`,
`r ~ [2^{n^{ε/100}}]`, correctness on good columns
with probability `≥ 1 - 2^{-n^{ε/500}}` over `r`.
(In-continuation fragment shape also gives
`a ∈ [n^{10 log n}]`; that exponent is not in the
local records and is labelled as task-supplied.)

In-file family: `P_{r,a} :=` the transform polys
(constant in `r, a`) — exact realization on every
assignment (hence every good column, every `r`:
probability-1 form). Indices parameterized by
counts `Rr Aa : Nat`. Degree: general `≤ 2h`;
on `BoundedWidth b`, `≤ 2b`, and `2b ≤ ⌊n^{1-ε/6}⌋₊`
eventually (DISCHARGED). Cost with choice
enumeration DISCHARGED via mint_10 shape
(`u = q + v`).

Honest label: this is the exact-transform family,
NOT the paper's randomized low-degree family.
Thm 5.2 existence at degree `n^{1-ε/6}` for
general gated circuits remains the named residue
in MintHypF; on the BoundedWidth subclass the
degree clause is discharged (eventually). -/

/-- Choice-family polys `P_{r,a}` (exact transform
family, constant in `r, a`). -/
def choiceFamilyPoly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  (transform C).poly

/-- The choice-family circuit at `(r, a)`. -/
def choiceFamilyCircuit {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    TransformedCircuit n (Fin h ⊕ Fin h) :=
  ⟨(transform C).thr, choiceFamilyPoly C r a,
    (transform C).sumW, (transform C).sumT⟩

/-- DISCHARGED: every choice-family circuit evaluates
exactly as `C`, for all `r, a` (hence on every good
column, with probability 1 over `r`). -/
theorem choiceFamily_eval {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa)
    (x : Fin n → Bool) :
    (choiceFamilyCircuit C r a).eval x = C.eval x :=
  eval_transform C x

/-- DISCHARGED: general degree bound `≤ 2h` for the
choice family. -/
theorem choiceFamily_degree {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamilyPoly C r a i).DegreeBound
      (Fintype.card (Fin h ⊕ Fin h)) :=
  transform_degreeBound C i

/-- DISCHARGED: degree bound `≤ 2b` on
`BoundedWidth b`. -/
theorem choiceFamily_degree_of_width {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamilyPoly C r a i).DegreeBound (2 * b) :=
  (transform_degreeBound_of_width C hb i).1

/-- DISCHARGED: the paper degree form
`2b ≤ ⌊n^{1-ε/6}⌋₊` holds eventually (fixed `b`,
`0 < ε < 1`). -/
theorem eventually_two_mul_le_floor_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (b : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      2 * b ≤ ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  have hexp : (0 : ℝ) < 1 - ε / 6 := by linarith
  have ht : Tendsto (fun n : Nat => (n : ℝ) ^ (1 - ε / 6))
      atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hge := ht.eventually_ge_atTop ((2 * b : Nat) : ℝ)
  filter_upwards [hge] with n hn
  exact Nat.le_floor hn

/-- DISCHARGED (existence form): the choice family
exists in-file with exact evaluation for all indices;
the choice function `a(z, r)` may be taken constant. -/
theorem exists_choice_family {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (hAa : 0 < Aa) {I : Finset (Fin n)} :
    ∃ P : Fin Rr → Fin Aa → Fin 3 →
        PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2),
      (∀ r a, P r a = (transform C).poly) ∧
      (∀ r a i, (P r a i).DegreeBound
        (Fintype.card (Fin h ⊕ Fin h))) ∧
      ∃ achoice : (Fin n → Bool) → Fin Rr → Fin Aa,
        ∀ z r x,
          (⟨(transform C).thr, P r (achoice z r),
            (transform C).sumW, (transform C).sumT⟩ :
            TransformedCircuit n (Fin h ⊕ Fin h)).eval x =
            C.eval x := by
  refine ⟨choiceFamilyPoly C, fun r a => rfl,
    fun r a i => choiceFamily_degree C r a i,
    fun _ _ => ⟨0, hAa⟩, ?_⟩
  intro z r x
  exact choiceFamily_eval C r ⟨0, hAa⟩ x

/-- DISCHARGED (cost with both choice enumerations):
`Rr ≤ 2^q`, `Aa ≤ 2^v`, `(q+v) + t' ≤ t` give total
collective cost over all `Rr·Aa` choices `≤ 2^{n-t'}`
on `BoundedWidth b`. Paper fit: `q ~ n^{ε/100}`,
`v ~ 10 (log n)²` (resp. its Nat bound), `t ~ n^{ε/10}`:
`q + v + t' ≤ t` eventually (record computation). -/
theorem choiceFamily_totalCost_le {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n)
    (hR : Rr ≤ 2 ^ q) (hA : Aa ≤ 2 ^ v)
    (hqt : (q + v) + t' ≤ t) :
    collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t') := by
  apply collectiveTotalCost_le (Rr * Aa) C hb I hs hst htI
    hIn _ hqt
  calc Rr * Aa ≤ 2 ^ q * 2 ^ v := Nat.mul_le_mul hR hA
    _ = 2 ^ (q + v) := (pow_add 2 _ _).symm

/-! ## Stage 30 (mint_11): MintHypF composition

`MintHypF` bundles the discharged forms: `MintHypD`
identifications with paper sequences, the
hypergeometric packaged condition (per gated circuit),
BoundedWeight (gated), and `FastEstimateHyp`.
Assembly `capp12_gated_of_mintHypF`: gated accuracy +
fiber fraction at the hypergeometrically chosen
partition (singleton `𝒥 = {I*}`) + fiber-error tendsto
(at paper sequences, via identifications) + collective
cost over choice enumerations + exponent saving.

Field dispositions (verbatim):
- `MintHypD.errBad_tendsto`: NOT used — superseded by
  the fiber tendsto (component 3); the averaging form
  is defunct (mint_05). Dropped from the assembly with
  justification: fiber fraction replaces its role.
- `MintHypD.sens_bound`: used only inside
  `Hd.bad_bound` for gated accuracy (trivial exponent,
  mint_05); the fiber/hypergeometric route supersedes
  it for bad-spec fractions.
- Squared-growth abstract relations: discharged via
  sequence identifications (fields `hS hk hB hm`) +
  mint_10 `tendsto_errBadFiber_of_mintHypD_paper`.
- `MintHypD.runtime`: data field only — no field of
  `MintHypD` bounds search time for `part`; Thm 4.5
  search runtime for `I*` remains NAMED (existence by
  counting only).
- `FastEstimateHyp.lemma53_saving`: saving component
  from `Hf`; collective cost over choices discharged
  in component 4 conditional on `Rr ≤ 2^q`, `Aa ≤ 2^v`,
  `(q+v)+t' ≤ t` (paper fit in Stage 29 doc). -/

/-- MintHypF bundle (discharged forms + packaged
hypergeometric condition as named field). -/
structure MintHypF where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  hpackHyper : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∃ t : Nat, t ≤ Hd.partK n ∧ 0 < suppMin n ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - suppMin n + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card *
          Hd.partK n) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - suppMin n + 1) -
              t + 1)) ^ t)

/-- CONDITIONAL composition (mint_11): gated accuracy +
fiber fraction (hypergeometric `𝒥`) + fiber tendsto +
collective choice cost + saving. Remaining named
fields verbatim in the section doc. -/
theorem capp12_gated_of_mintHypF (H : MintHypF) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf⟩
  intro n h C hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := H.hpackHyper C hgate
  by_cases hk0 : 0 < H.Hd.partK n
  · obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper C hk0
        (H.Hd.partK_le n) hm0pos htk hpack
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j => by
          rw [Finset.mem_singleton] at hI'
          rw [hI']
          exact hgood D hD j)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ H.W0 n

/-! ## Stage 31 (mint_12): margin discharge at paper params

`hpackHyper` (mint_11) discharged EVENTUALLY at the
paper sequences, conditional on exactly these relations
(stated verbatim in the theorem):
- (R-size) `sizeOf C ≤ sizeBoundSeq ε n` (the gate);
- (R-margin) every hidden gate has
  `suppAll.card ≥ suppMinSeq n + 3·partKSeq ε n`.
(R-margin) is NOT in MintHypD: MintHypD has no
gate-support predicate at all (its fields are
partK/boundB/sizeBound/sensBound/errBad/runtime/part/
partK_le/part_card/errBad_*/sens_bound/bad_bound), so
(R-margin) is the exact missing relation. Small-support
gates (`s_g ≤ m0`, tail `=1`) violate (R-margin) and
cannot satisfy `hsupp` at any partition — they must be
excluded by the gated class; no separate treatment
repairs `hsupp` for them.

Proof: `t = partKSeq ε n / 8`. Margin ratio
`((n-t+1)(j0-t+1))/(s_g·k) ≥ 2` eventually
(`j0-t+1 ≥ 23k/8`, `n-t+1 ≥ 7n/8`, `s_g ≤ n`), and
`2h < 2^t` eventually: `2h ≤ sizeBoundSeq ~ n^{5/2}`,
`n^{5/2} ≤ (17t)^M` for archimedean `M` with
`M·(ε/10) ≥ 5/2`, and `(17t)^M ≤ 2^t/4` eventually by
`isLittleO_pow_const_const_pow_of_one_lt` composed
with `t n → ∞`. -/

/-- DISCHARGED (eventual margin discharge, packaged
form): at paper sequences, under (R-size) and
(R-margin) verbatim, the `hpackHyper` packaged
condition holds eventually with `t = k/8`. -/
theorem eventually_hpackHyper_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      (∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n + 3 * partKSeq ε n ≤
          (suppAll (D.hidden j)).card) →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => (2 : ℝ) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 2 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * (2 : ℝ) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              (2 : ℝ) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * (2 : ℝ) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate hmargin
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      (2 : ℝ) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j
  have hg := hmargin D hD j
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : (2 : ℝ) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (23 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 3 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((3 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 3 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < (2 : ℝ) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = ((2 : ℝ) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-! ## Stage 32 (mint_12): nontrivial restriction choice family

`restrictPoly G R`: monomials meeting `R` are dropped
(variable restriction `v i = 0` on `R`). Evaluation is
exact on assignments vanishing on `R`
(`eval_restrictPoly`), and degree bounds are preserved
(monomial subset). Restriction patterns are bit
patterns: `patternOf q = {v : bit_{code v}(q) = 0}` for
an explicit variable code, so `P_{r,a}` genuinely
depends on `r + a` (mint_11's family was constant).
`P_{r,a} :=` restrict the transform polys by
`patternOf (r.val + a.val)`; counts `Rr Aa`
parameterized (paper form `Rr = 2^{⌊n^{ε/100}⌋₊}`).

Degree: restriction does not increase degree, so on
`BoundedWidth b` the family has degree `≤ 2b`, hence
`≤ ⌊n^{1-ε/6}⌋₊` eventually
(`eventually_choice_family2_degree_floor`, from
mint_11 `eventually_two_mul_le_floor_rpow`).

Residuals (exact): (i) distinct patterns number at
most `2^{#vars} ≤ 2^{4h}` — on `BoundedWidth b`
(`h ≤ b`) at most `2^{4b}`, so the paper count
`2^{n^{ε/100}}` distinct restrictions is impossible
on the subclass; for general gates (`h` large) the
degree bound `2h` exceeds the paper floor. The two
requirements (many distinct restrictions, low degree)
are met in opposite regimes in this construction.
(ii) correctness is the exact restricted-evaluation
form under the pattern-vanishing hypothesis on the
assignment, not the paper's probabilistic
`a(z,r)` approximation statement. -/

/-- Variable restriction of a poly gate: drop
monomials meeting `R`. -/
def restrictPoly {ι : Type*} [DecidableEq ι] (G : PolyF2Gate ι)
    (R : Finset ι) : PolyF2Gate ι where
  mons := G.mons.filter (fun s => ∀ i ∈ s, i ∉ R)

/-- DISCHARGED: restricted monomials are a subset. -/
theorem restrictPoly_mons_subset {ι : Type*} [DecidableEq ι]
    (G : PolyF2Gate ι) (R : Finset ι) :
    (restrictPoly G R).mons ⊆ G.mons := by
  intro s hs
  exact (Finset.mem_filter.mp hs).1

/-- DISCHARGED: degree bounds pass to subsets. -/
theorem degreeBound_of_mons_subset {ι : Type*}
    {G G' : PolyF2Gate ι} {D : Nat}
    (hsub : G'.mons ⊆ G.mons) (hD : G.DegreeBound D) :
    G'.DegreeBound D :=
  fun s hs => hD s (hsub hs)

/-- DISCHARGED: degree bounds weaken upward. -/
theorem degreeBound_mono {ι : Type*} {G : PolyF2Gate ι}
    {D₁ D₂ : Nat} (h : D₁ ≤ D₂) (hD : G.DegreeBound D₁) :
    G.DegreeBound D₂ :=
  fun s hs => le_trans (hD s hs) h

/-- DISCHARGED (restricted evaluation): on assignments
vanishing on `R`, the restricted poly evaluates
exactly as the original. -/
theorem eval_restrictPoly {ι : Type*} [DecidableEq ι] (G : PolyF2Gate ι)
    (R : Finset ι) (v : ι → ZMod 2)
    (hv : ∀ i ∈ R, v i = 0) :
    (restrictPoly G R).eval v = G.eval v := by
  show (∑ s ∈ G.mons.filter (fun s => ∀ i ∈ s, i ∉ R),
      ∏ i ∈ s, v i) = ∑ s ∈ G.mons, ∏ i ∈ s, v i
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : ∀ i ∈ s, i ∉ R
  · rw [if_pos hs]
  · rw [if_neg hs]
    push_neg at hs
    obtain ⟨i, hi, hiR⟩ := hs
    exact (Finset.prod_eq_zero hi (hv i hiR)).symm

/-- Explicit variable code for hidden-bit indices. -/
def varCode {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  (match v.1 with
   | Sum.inl i => i.val
   | Sum.inr i => h + i.val) * 2 + v.2.val

/-- Bit restriction pattern of `q`: variables whose
code-indexed bit of `q` is `0`. -/
def patternOf {h : Nat} (q : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ varCode v) % 2 = 0)

/-- Nontrivial choice family: transform polys
restricted by the `(r + a)` bit pattern. -/
def choiceFamily2Poly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (patternOf (r.val + a.val))

/-- DISCHARGED: degree `≤ 2h` for the restricted
family (restriction does not increase degree). -/
theorem choiceFamily2_degree {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily2Poly C r a i).DegreeBound
      (Fintype.card (Fin h ⊕ Fin h)) :=
  degreeBound_of_mons_subset
    (restrictPoly_mons_subset _ _) (transform_degreeBound C i)

/-- DISCHARGED: degree `≤ 2b` on `BoundedWidth b`. -/
theorem choiceFamily2_degree_of_width {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily2Poly C r a i).DegreeBound (2 * b) :=
  degreeBound_of_mons_subset
    (restrictPoly_mons_subset _ _)
    ((transform_degreeBound_of_width C hb i).1)

/-- DISCHARGED (restricted-circuit evaluation on
column assignments): if the assignment's one-hot
hidden bits vanish on the `(r+a)` pattern, every
restricted poly evaluates as the transform poly. -/
theorem choiceFamily2_eval {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hv : ∀ i ∈ patternOf (r.val + a.val),
      oneHotVec ((transform C).hiddenBits x) i = 0)
    (i : Fin 3) :
    (choiceFamily2Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) :=
  eval_restrictPoly _ _ _ hv

/-- DISCHARGED (existence on the subclass): the
restricted family exists with degree `≤ 2b` and
exact restricted evaluation. -/
theorem exists_choice_family2_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} :
    ∃ P : Fin Rr → Fin Aa → Fin 3 →
        PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2),
      (∀ r a i, (P r a i).DegreeBound (2 * b)) ∧
      ∀ r a x,
        (∀ i ∈ patternOf (r.val + a.val),
          oneHotVec ((transform C).hiddenBits x) i = 0) →
        ∀ i, (P r a i).eval
            (oneHotVec ((transform C).hiddenBits x)) =
          ((transform C).poly i).eval
            (oneHotVec ((transform C).hiddenBits x)) :=
  ⟨choiceFamily2Poly C,
    fun r a i => choiceFamily2_degree_of_width C hb r a i,
    fun r a x hv i => choiceFamily2_eval C r a x hv i⟩

/-- DISCHARGED (paper degree form on the subclass):
eventually the restricted family has degree
`≤ ⌊n^{1-ε/6}⌋₊` on `BoundedWidth b` circuits. -/
theorem eventually_choice_family2_degree_floor {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (b : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
        ∀ {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3),
          (choiceFamily2Poly C r a i).DegreeBound
            ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  filter_upwards [eventually_two_mul_le_floor_rpow hε0 hε1 b]
    with n hn
  intro h C hb Rr Aa r a i
  exact degreeBound_mono hn
    (choiceFamily2_degree_of_width C hb r a i)

/-! ## Stage 33 (mint_12): Thm 4.5 search runtime accounting

`MintHypD.runtime` (line: `runtime : Nat → Nat`) is a
bare data field: no field of `MintHypD` relates it to
`part`, so no search-cost theorem can discharge it
without a new relation field (absent from MintHypF as
banked). Cost accounting here is therefore for the
named residual forms:

- Enumeration search: `enumSearchCost n k perCand =
  C(n,k)·perCand ≤ 2^n·perCand` (DISCHARGED). At
  `k ~ n/2` this is `~2^n/√n`, far above the fragment
  shape `2^{n/2+o(n)}`; at paper `k ~ n^{ε/10}`,
  `C(n,k)` is already super-polynomial — enumeration
  does not fit the fragment shape.
- Sequential greedy: `greedySearchCost k n perStep =
  k·n·perStep` (steps × candidates/position ×
  potential evaluation). DISCHARGED bound shape: if
  `perStep ≤ 2^{n-k}·(2h)` (full fiber recompute per
  candidate: `2^{n-k}` specs × `2h` gates), total
  `≤ (2h)·n²·2^{n-k}`. At paper parameters the
  polynomial factor `(2h)n²` is `≪ 2^{k/2}` eventually
  (same isLittleO method as Stage 31 — recorded, not
  formalized as an eventual theorem here), giving
  `≤ 2^{n-k/2}` saving shape — but NOT the fragment
  `2^{n/2+o(n)}`: full-recompute greedy exponent is
  `n-k+O(log n)`, not `n/2`.

Exact residuals (verbatim): (i) greedy potential
correctness (conditional-expectation identity over
completions — a candidate choice not increasing the
bad-completion potential exists at each step) is not
formalized; (ii) `perStep ≤ 2^{n-k}·(2h)` fiber
recompute bound is a cost-model hypothesis
(incremental fiber updates not modelled); (iii)
`MintHypD.runtime` relation field absent — discharging
runtime requires a MintHypF field
`runtime_bound : ∀ n, Hd.runtime n ≤ greedySearchCost …`
not present in the banked structure. -/

/-- Enumeration search cost model: all `C(n,k)`
candidate partitions × per-candidate cost. -/
def enumSearchCost (n k perCand : Nat) : Nat :=
  n.choose k * perCand

/-- DISCHARGED: enumeration cost `≤ 2^n · perCand`. -/
theorem enumSearchCost_le (n k perCand : Nat) :
    enumSearchCost n k perCand ≤ 2 ^ n * perCand :=
  Nat.mul_le_mul (Nat.choose_le_two_pow n k) (Nat.le_refl _)

/-- Sequential greedy cost model: `k` steps × `n`
candidate positions × per-step potential cost. -/
def greedySearchCost (k n perStep : Nat) : Nat :=
  k * n * perStep

/-- DISCHARGED (greedy cost shape, conditional on the
per-step fiber-recompute bound): if
`perStep ≤ 2^{n-k}·(2h)` and `k ≤ n`, total
`≤ (2h)·n²·2^{n-k}`. -/
theorem greedySearchCost_le {k n perStep h : Nat}
    (hk : k ≤ n) (hper : perStep ≤ 2 ^ (n - k) * (2 * h)) :
    greedySearchCost k n perStep ≤
      (2 * h) * n * n * (2 ^ (n - k)) := by
  unfold greedySearchCost
  calc k * n * perStep
      ≤ n * n * (2 ^ (n - k) * (2 * h)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.le_refl _)) hper
    _ = (2 * h) * n * n * (2 ^ (n - k)) := by ring

/-! ## Stage 34 (mint_13): MintHypF2 gated class + weakened margin

`GateMarginOK ε C` is the gated-class predicate
(margin `2k`, weakened from mint_12's `3k`: the mint_12
proof needs `(n-t+1)(j0-t+1) ≥ c·(s_g·k)` with `c>1`
any constant once `t→∞` beats `2h`; with `t=k/8`,
`j0 ≥ 2k`, ratio `≥ (7/8)(15/8) = 105/64 > 1` —
minimal margin at this `t` is `c > 71/56`, so `2k` is
a clean sufficient form, `3k` was not minimal).
`eventually_hpackHyper_paper2` re-proves the packaged
condition at margin `2k` (ratio `105/64`).
Non-vacuity: `suppMinSeq n + 2·partKSeq ε n ≤ n`
eventually (since `partKSeq ~ n^{ε/10} ≪ n`), and the
all-ones gate has `suppAll = univ`, so the gated
class is nonempty at paper parameters.
`MintHypF2` replaces MintHypF's `hpackHyper` hypothesis
field by class membership (GateMarginOK as theorem
hypothesis) and adds `runtime_rel` (named relation
field, Stage 35 disposition). -/

/-- Gated-class predicate (margin form, class
definition — not a hypothesis field). -/
def GateMarginOK (ε : ℝ) {n h : Nat} (C : XorThrThr2 n h) :
    Prop :=
  ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, suppMinSeq n + 2 * partKSeq ε n ≤
      (suppAll (D.hidden j)).card

/-- DISCHARGED (non-vacuity arithmetic):
`suppMinSeq n + 2·partKSeq ε n ≤ n` eventually. -/
theorem eventually_suppMin_add_two_mul_partK_le {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      suppMinSeq n + 2 * partKSeq ε n ≤ n := by
  have hge := ((tendsto_rpow_atTop
    (show (0 : ℝ) < 1 - ε / 10 by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (12 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hge]
    with n hn1 hge12
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hkR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) / 6 := by
    have hf : ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 10) :=
      Nat.floor_le (Real.rpow_nonneg hn0.le _)
    refine hf.trans ?_
    have hprod : (n : ℝ) ^ (ε / 10) *
        (n : ℝ) ^ (1 - ε / 10) = (n : ℝ) := by
      rw [← Real.rpow_add hn0,
        show ε / 10 + (1 - ε / 10) = (1 : ℝ) by ring,
        Real.rpow_one]
    have hge12' : (12 : ℝ) ≤ (n : ℝ) ^ (1 - ε / 10) := hge12
    have hle : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) / 12 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
      have h := mul_le_mul_of_nonneg_left hge12' 
        (Real.rpow_nonneg hn0.le (ε / 10))
      rw [hprod] at h
      linarith [h]
    linarith
  have hmR : ((suppMinSeq n : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
    unfold suppMinSeq
    exact Nat.floor_le (by positivity)
  have hsum : ((suppMinSeq n + 2 * partKSeq ε n : Nat) : ℝ) ≤
      (n : ℝ) := by
    push_cast
    linarith [hmR, hkR]
  exact_mod_cast hsum

/-- DISCHARGED (gated class nonempty): the all-ones
gate satisfies the margin predicate eventually. -/
theorem eventually_exists_gate_margin {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      ∃ g : ThrGate n, suppMinSeq n + 2 * partKSeq ε n ≤
        (suppAll g).card := by
  filter_upwards [eventually_suppMin_add_two_mul_partK_le
    hε0 hε1] with n hn
  refine ⟨⟨fun _ => 1, 0⟩, ?_⟩
  have hcard : (suppAll (⟨fun _ => 1, 0⟩ : ThrGate n)).card =
      n := by
    simp [suppAll]
  rw [hcard]
  exact hn

theorem eventually_hpackHyper_paper2 {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      (∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n + 2 * partKSeq ε n ≤
          (suppAll (D.hidden j)).card) →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 105 / 64 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate hmargin
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j
  have hg := hmargin D hD j
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : ((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (15 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 2 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((2 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 2 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = (((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-- MintHypF2 bundle: MintHypF fields minus the
`hpackHyper` hypothesis (replaced by GateMarginOK
class membership in the assembly), plus the named
`runtime_rel` relation field. -/
structure MintHypF2 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * n * 2 ^ (n - Hd.partK n)

/-- CONDITIONAL composition (mint_13): like MintHypF
but the fraction component is eventual and gated by
`GateMarginOK` class membership; runtime component is
the named `runtime_rel` field (per-step bound remains
inside it; greedy potential correctness is Stage 35,
`exists_completion_potential_le`). -/
theorem capp12_gated_of_mintHypF2 (H : MintHypF2) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n → GateMarginOK H.ε C →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      H.Hd.runtime n ≤
        (2 * h) * n * n * 2 ^ (n - H.Hd.partK n)) := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf,
    fun C hC => H.runtime_rel C hC⟩
  filter_upwards [eventually_hpackHyper_paper2 H.hε0 H.hε1]
    with n hn
  intro h C hgate hmargin
  have hgate' : sizeOf C ≤ sizeBoundSeq H.ε n := by
    rw [← H.hS]
    exact hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := hn C hgate' hmargin
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hmEq : H.suppMin n = suppMinSeq n := congrFun H.hm n
  by_cases hk0 : 0 < H.Hd.partK n
  · have hk0' : 0 < partKSeq H.ε n := by
      rw [← hkEq]
      exact hk0
    have hkn' : partKSeq H.ε n ≤ n := by
      rw [← hkEq]
      exact H.Hd.partK_le n
    obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper C hk0' hkn' hm0pos
        htk hpack
    have hkI2 : I.card = H.Hd.partK n := by
      rw [hkEq]
      exact hkI
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI2⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j => by
          rw [Finset.mem_singleton] at hI'
          rw [hI', hmEq]
          exact hgood D hD j)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ H.W0 n

end FrontierB3bMint
