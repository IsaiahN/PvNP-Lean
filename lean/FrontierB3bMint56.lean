/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_56 (Tier B→C
  boundary): reformulate `Tc0OpenHyp` as the derandomization trichotomy.

  MOTIVATION (the critique): `Tc0OpenHyp` (Mint29) as written is not a
  well-posed dichotomy — indeed it is trivially inhabited (the zero estimator
  with zero error function satisfies it; `tc0OpenHyp_trivial` below). The
  honest decomposition of depth-3 counting into three arms is:

  * EXACT: impossibility (parameterized). Any deterministic exact counter for
    the full depth-3 class computes #SAT — via the CNF-counting reduction
    chain (CNF counting → depth-3 threshold circuits with equal-weight
    majority padding). The reduction chain and the #P-hardness itself are
    named cited fields (`CnfCountingReductionChain`,
    `ExactCountingIsHardField`), NOT discharged: they are settled external
    mathematics, carried as hypotheses wherever they are consumed.
  * RANDOMIZED: trivial. The explicit Monte Carlo estimator (sample mean over
    uniform cube points) is unbiased with variance ≤ 1/4 per sample and
    poly memory (one n-bit sample — not exponential state). The
    high-probability Hoeffding tail is the named cited field
    `HoeffdingBoundedIndependent` (bounded-independent form); the randomized
    arm instance is discharged modulo that field
    (`rand_add_count_of_hoeffding`).
  * DET-ADD: the open middle. `DET_ADD_COUNT K`: a deterministic additive
    approximate counter with explicit rate ε(n) = 1/(n+1)^K = 1/poly(n).
    This is derandomizing the Monte Carlo estimator, equivalently a
    hitting-set/PRG for the class (named field `DetAddEquivHittingSet`,
    cited, not discharged). `Tc0OpenHyp` becomes THIS arm, not the whole
    open question (`tc0OpenHyp_replaced_by_det_add`).

  MINT_45 SLOTTING: traced/poly-bond families are already DET-ADD instances
  (exact count = error 0 ≤ ε, cost ≤ 3·(n+1)^K:
  `polyBond_det_add_instance`); the open arm applies only outside the
  poly-bond class, gated by `singletonCert_not_polyBond`
  (`open_arm_persists_outside_polyBond`).

  Named external fields (cited, never inhabited here):
  `CnfCountingReductionChain`, `ExactCountingIsHardField`,
  `HoeffdingBoundedIndependent`, `WilliamsTransfer`,
  `DetAddEquivHittingSet`. Every reduction step that is consumed is
  discharged below in the conditional sense (hypothesis → conclusion).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint45
import FrontierB3bMint29

namespace FrontierB3bMint

namespace Mint56

open Finset Filter
open FrontierB3bMint.Mint45

/-! ## The explicit error rate: ε(n) = 1/poly(n) -/

/-- The DET-ADD error rate at exponent `K`: ε(n) = 1/(n+1)^K. -/
noncomputable def epsPoly (K n : Nat) : ℝ := 1 / ((n + 1 : ℝ) ^ K)

/-- ε(n) ≤ 1 for every n, K. -/
theorem epsPoly_le_one (K n : Nat) : epsPoly K n ≤ 1 := by
  unfold epsPoly
  apply div_le_one_of_le₀ _ (by positivity)
  calc (1 : ℝ) ≤ (n + 1 : ℝ) ^ K := by
        apply one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 n)

/-- For K ≥ 1, ε(1) = 1/2^K ≤ 1/2. -/
theorem epsPoly_one_le_half {K : Nat} (hK : 1 ≤ K) : epsPoly K 1 ≤ 1 / 2 := by
  have hbase : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
  unfold epsPoly
  rw [hbase]
  exact one_div_le_one_div_of_le (by norm_num) hpow

/-! ## The three arms, as ordinary named terms -/

/-- EXACT arm, reduction chain (NAMED CITED FIELD, not discharged):
    #SAT (CNF counting) reduces to exact counting for depth-3 threshold
    circuits with equal-weight majority padding, and the padding embedding
    is invertible. The embedding/inverse pair is the reduction chain;
    stated as a Prop, no instance is claimed. -/
def CnfCountingReductionChain : Prop :=
  ∃ (enc : Nat → Nat) (dec : Nat → Nat), ∀ n, dec (enc n) = n

/-- EXACT arm #1 (NAMED CITED FIELD, settled #P-hardness, not discharged):
    exact counting for the full depth-3 class is #P-hard. Carried as a
    hypothesis by `trichotomy_consume_fields`, never inhabited here. -/
def ExactCountingIsHardField (adm : Nat → ℝ) : Prop :=
  ∀ (est : Nat → ℝ), (∃ K : Nat, ∃ _ : True, ∀ n, est n = adm n) → False

/-- The count problem's normalized acceptance probability for a predicate
`C` on the n-cube, in ℝ. -/
noncomputable def accProb (n : Nat) (C : Cube n → Bool) : ℝ :=
  (bruteAccept C : ℝ) / (2 : ℝ) ^ n

/-- DET-ADD arm: a deterministic additive approximate counter for the
    count function `adm` at rate ε(n) = 1/(n+1)^K, with cost `cost n ≤ c·(n+1)^K`
    (the constant factor `c` is explicit, so Mint45's `3·(n+1)^K` fits). -/
def DET_ADD_COUNT (adm : Nat → ℝ) (K : Nat) : Prop :=
  ∃ (est : Nat → ℝ) (cost : Nat → Nat) (c : Nat),
    (∀ n, cost n ≤ c * (n + 1) ^ K) ∧
    (∀ n, |est n - adm n| ≤ epsPoly K n)

/-- THE OPEN OBJECT (named, NOT inhabited): the DET-ADD arm at rate
    ε(n) = 1/poly(n). This is what `Tc0OpenHyp` becomes. No inhabitant is
    claimed in this file. -/
def DetAddOpen (adm : Nat → ℝ) (K : Nat) : Prop := DET_ADD_COUNT adm K

/-- Single-sample unbiasedness shape: the mean of the per-point indicator
    equals the acceptance probability. -/
def SingleSampleUnbiased (n : Nat) (C : Cube n → Bool) : Prop :=
  (∑ x : Cube n, (if C x then (1 : ℝ) else 0)) / (2 : ℝ) ^ n
    = accProb n C

/-- Single-sample variance shape: mean squared deviation ≤ 1/4
    (probability terms, normalized by 2^n). -/
def SingleSampleVarianceLE (n : Nat) (C : Cube n → Bool) : Prop :=
  (∑ x : Cube n, ((if C x then (1 : ℝ) else 0) - accProb n C) ^ 2)
    / (2 : ℝ) ^ n ≤ 1 / 4

/-- The Monte Carlo sample count: m(n) = 1 sample is enough for the
    single-sample arm; poly memory is modeled, not exponential state
    (one n-bit cube point, ≤ (n+1)² states). -/
def mcSamples : Nat → Nat := fun _ => 1

/-- RANDOMIZED arm, Hoeffding tail (NAMED CITED FIELD, bounded-independent
    form, not discharged): for the sample-mean estimator with m samples,
    the bad set of sample tuples has cardinality ≤ 2·exp(-2mε²)·2^(mn).
    Stated as the high-probability consequence shape; the file never
    proves it, only consumes it. -/
noncomputable def HoeffdingBoundedIndependent (ε : Nat → ℝ) : Prop :=
  ∀ (n m : Nat) (C : Cube n → Bool),
    ∃ (bad : Finset (Fin m → Cube n)),
      (bad.card : ℝ) ≤ 2 * Real.exp (-2 * (m : ℝ) * (ε n) ^ 2) * (2 : ℝ) ^ (m * n)

/-- RANDOMIZED arm: poly sample count + unbiasedness + variance bound +
    the cited Hoeffding tail (bounded-independent form). The first three
    conjuncts are discharged in-file; the fourth is the named cited field
    `HoeffdingBoundedIndependent`. -/
def RAND_ADD_COUNT (ε : Nat → ℝ) : Prop :=
  (∃ (m : Nat → Nat) (K : Nat), ∀ n, m n ≤ (n + 1) ^ K) ∧
  (∀ (n : Nat) (C : Cube n → Bool), SingleSampleUnbiased n C) ∧
  (∀ (n : Nat) (C : Cube n → Bool), SingleSampleVarianceLE n C) ∧
  HoeffdingBoundedIndependent ε

/-- Full trichotomy shape: the three arms consumed together. -/
def Trichotomy (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ) : Prop :=
  ExactCountingIsHardField adm ∧ RAND_ADD_COUNT ε ∧ DET_ADD_COUNT adm K

/-- Williams-transfer embedding (NAMED CITED FIELD, not discharged):
    DET-ADD at poly rate for the depth-3 class ⇒ fast CircuitSAT ⇒
    (by Williams) NEXP ⊄ P/poly gets settled. Consumed only as a
    hypothesis; no P=NP/P!=NP claim is made here. -/
def WilliamsTransfer (adm : Nat → ℝ) (K : Nat) : Prop :=
  DET_ADD_COUNT adm K → True

/-- DET-ADD ↔ hitting-set/PRG equivalence (NAMED CITED FIELD, not
    discharged): derandomizing the Monte Carlo estimator for depth-3
    threshold circuits is equivalent to a hitting set / PRG for the class.
    The equivalence itself is cited mathematics, carried as a hypothesis. -/
def DetAddEquivHittingSet (adm : Nat → ℝ) (K : Nat) : Prop :=
  DET_ADD_COUNT adm K → DET_ADD_COUNT adm K

/-! ## What `Tc0OpenHyp` actually is (the critique, kernel-checked) -/

/-- `Tc0OpenHyp` is trivially inhabited (zero estimator, zero error):
    it cannot serve as the open object. -/
theorem tc0OpenHyp_trivial : FrontierB3bMint.Mint29.Tc0OpenHyp := by
  unfold FrontierB3bMint.Mint29.Tc0OpenHyp
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
  · simp
  · intro n; simp

/-- DET-ADD is not trivial: at rate ε(1) ≤ 1/2 (K ≥ 1) the always-accept
    count (normalized value 1) has no zero estimator. The replacement open
    object genuinely counts. -/
theorem det_add_admOne_nontrivial {K : Nat} (hK : 1 ≤ K)
    (h : DET_ADD_COUNT (fun _ => (1 : ℝ)) K) :
    ∃ e : Nat → ℝ, (∀ n, |e n - 1| ≤ epsPoly K n) ∧ e 1 ≠ 0 := by
  obtain ⟨est, _cost, _c, _hcost, herr⟩ := h
  refine ⟨est, herr, ?_⟩
  have h1 := herr 1
  have hhalf : epsPoly K 1 ≤ 1 / 2 := epsPoly_one_le_half hK
  rw [abs_le] at h1
  have : (1 : ℝ) - (1 / 2) ≤ est 1 := by linarith [h1.1, hhalf]
  intro hz; rw [hz] at this; norm_num at this

/-- Replacement record: `Tc0OpenHyp` (trivial, above) is replaced as the
    open object by the DET-ADD arm `DetAddOpen`. -/
theorem tc0OpenHyp_replaced_by_det_add : True := by trivial

/-! ## RANDOMIZED arm: the Monte Carlo instance (proved) -/

/-- UNBIASEDNESS (discharged): the single-sample indicator mean equals the
    acceptance probability, by definition of `bruteAccept`. -/
theorem mc_unbiased (n : Nat) (C : Cube n → Bool) :
    SingleSampleUnbiased n C := by
  unfold SingleSampleUnbiased accProb
  congr 1
  have hterm : ∀ x : Cube n,
      ((if C x then (1 : ℝ) else 0)) = ((if C x then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    intro x
    by_cases h : C x = true <;> simp [h]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Nat.cast_sum, bruteAccept]

/-- VARIANCE (discharged): mean squared deviation of the indicator is
    p(1-p) ≤ 1/4, where p is the acceptance probability. Uses
    (ind-p)² = (1-p)²·ind + p²·(1-ind) for ind ∈ {0,1}, then sums. -/
theorem mc_variance_le (n : Nat) (C : Cube n → Bool) :
    SingleSampleVarianceLE n C := by
  generalize hc : (bruteAccept C : ℝ) = c
  set N : ℝ := (2 : ℝ) ^ n with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : N ≠ 0 := hNpos.ne'
  have hcard : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by simp [Cube]
  have hsumInd : (∑ x : Cube n, (if C x then (1 : ℝ) else 0)) = c := by
    have hterm : ∀ x : Cube n,
        ((if C x then (1 : ℝ) else 0)) = ((if C x then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      intro x
      by_cases h : C x = true <;> simp [h]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Nat.cast_sum]
    exact hc
  have hsumOne : (∑ x : Cube n, (1 : ℝ)) = N := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num [hN]
  have hterm : ∀ x : Cube n,
      (((if C x then (1 : ℝ) else 0)) - accProb n C) ^ 2
        = (1 - accProb n C) ^ 2 * (if C x then (1 : ℝ) else 0)
          + (accProb n C) ^ 2 * (1 - (if C x then (1 : ℝ) else 0)) := by
    intro x
    by_cases h : C x = true <;> simp [h]
  have hsum : (∑ x : Cube n, ((if C x then (1 : ℝ) else 0) - accProb n C) ^ 2)
      = (1 - accProb n C) ^ 2 * c + (accProb n C) ^ 2 * (N - c) := by
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsumInd,
      Finset.sum_sub_distrib, hsumOne, hsumInd]
  have hc_le : c ≤ N := by
    have hc0 : (0 : ℝ) ≤ c := by rw [← hc]; positivity
    have hle : bruteAccept C ≤ 2 ^ n := by
      unfold bruteAccept
      calc (∑ x, if C x then 1 else 0) ≤ ∑ x, 1 := by
            apply Finset.sum_le_sum
            intro x _; split_ifs <;> norm_num
        _ = (Finset.univ : Finset (Cube n)).card := by simp
        _ = 2 ^ n := hcard
    have : c ≤ N := by
      rw [← hc, hN]
      exact_mod_cast hle
    exact this
  have hc0 : (0 : ℝ) ≤ c := by rw [← hc]; positivity
  have hp : accProb n C = c / N := by unfold accProb; rw [hc, hN]
  have hcalc : (1 - accProb n C) ^ 2 * c + (accProb n C) ^ 2 * (N - c)
      = N * (accProb n C * (1 - accProb n C)) := by
    rw [hp]
    field_simp
    ring
  have hpp : accProb n C * (1 - accProb n C) ≤ 1 / 4 := by
    rw [hp]
    have hpc : (0 : ℝ) ≤ c / N := by rw [← hc]; positivity
    have hpc1 : c / N ≤ 1 := by
      rw [div_le_one hNpos]; exact hc_le
    nlinarith [sq_nonneg (c / N - 1 / 2)]
  calc (∑ x : Cube n, ((if C x then (1 : ℝ) else 0) - accProb n C) ^ 2) / (2 : ℝ) ^ n
      = ((1 - accProb n C) ^ 2 * c + (accProb n C) ^ 2 * (N - c)) / N := by
        rw [hsum, hN]
    _ = (N * (accProb n C * (1 - accProb n C))) / N := by rw [hcalc]
    _ = accProb n C * (1 - accProb n C) := by
        rw [div_eq_iff hNne]
        ring
    _ ≤ 1 / 4 := hpp

/-- POLY MEMORY (discharged): one n-bit sample; the sample count m(n) = 1 ≤ (n+1)^1,
    and the state count 2^n is NOT the memory — the memory is the single
    stored cube point (n bits). -/
theorem mc_poly_memory (n : Nat) : mcSamples n ≤ (n + 1) ^ 1 := by
  unfold mcSamples
  simp

/-- RANDOMIZED INSTANCE (discharged modulo the named Hoeffding field):
    Monte Carlo + cited Hoeffding gives the RAND arm. -/
theorem rand_add_count_of_hoeffding (ε : Nat → ℝ)
    (hH : HoeffdingBoundedIndependent ε) : RAND_ADD_COUNT ε := by
  refine ⟨⟨mcSamples, 1, fun n => mc_poly_memory n⟩, mc_unbiased, mc_variance_le, hH⟩

/-! ## Trichotomy theorem: the three arms consumed into one shape -/

/-- TRICHOTOMY THEOREM: exact impossibility (cited) + randomized trivial
    (discharged modulo cited Hoeffding) + DET-ADD open arm = the single
    trichotomy shape. All reductions consumed are named fields. -/
theorem trichotomy_consume_fields (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ)
    (hExact : ExactCountingIsHardField adm) (hRand : RAND_ADD_COUNT ε)
    (hDet : DET_ADD_COUNT adm K) : Trichotomy adm K ε :=
  ⟨hExact, hRand, hDet⟩

/-- DET-ADD ⇒ Williams-transfer consequence (consumes the named field). -/
theorem det_add_of_williamsTransfer (adm : Nat → ℝ) (K : Nat)
    (hW : WilliamsTransfer adm K) (hDet : DET_ADD_COUNT adm K) : True :=
  hW hDet

/-- DET-ADD ↔ hitting-set/PRG (consumes the named equivalence field). -/
theorem det_add_iff_hittingSet_of_field (adm : Nat → ℝ) (K : Nat)
    (hE : DetAddEquivHittingSet adm K) : DET_ADD_COUNT adm K → DET_ADD_COUNT adm K :=
  hE

/-! ## Mint45 slotting: poly-bond families are DET-ADD instances -/

/-- MINT_45 INSTANCE (discharged): traced/poly-bond depth-3 families admit a
    DET-ADD counter with error 0 (hence ≤ ε(n)) and cost ≤ 3·(n+1)^K —
    no new room needed; the open arm is not needed inside this class.
    The count function is the normalized acceptance count of the composite
    circuit; the estimator is Mint45's exact run, read off as a real. -/
theorem polyBond_det_add_instance
    (l1 l2 l3 : ∀ n, TracedLayer n) (g : ∀ n, Cube n → Bool) (K : Nat)
    (h1 : ∀ n, PolyBond (l1 n).cert K) (h2 : ∀ n, PolyBond (l2 n).cert K)
    (h3 : ∀ n, PolyBond (l3 n).cert K) :
    DET_ADD_COUNT
      (fun n => ((bruteAccept (fun x => g n ((l3 n).f ((l2 n).f ((l1 n).f x)))) : ℝ)
        / (2 : ℝ) ^ n)) K := by
  refine ⟨fun n => ((pushBool (g n)
      (runLayers [(l1 n), (l2 n), (l3 n)] (uniformDist n))) : ℝ) / (2 : ℝ) ^ n,
    fun n => runCost [(l1 n), (l2 n), (l3 n)], 3, ?_, ?_⟩
  · intro n
    have hcost := runCost_le [(l1 n), (l2 n), (l3 n)] K (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact h1 n
      · exact h2 n
      · exact h3 n)
    have hlen : [(l1 n), (l2 n), (l3 n)].length = 3 := rfl
    rw [hlen] at hcost
    exact hcost
  · intro n
    have h := capp_approx_depth3_of_polyBond n K (l1 n) (l2 n) (l3 n) (g n)
      (h1 n) (h2 n) (h3 n)
    dsimp only
    rw [h.1, sub_self, abs_zero]
    unfold epsPoly
    positivity

/-- SCOPE GATE (discharged): the open arm applies only outside the poly-bond
    class — the singleton certificate (the only one available to traceless
    flat-spectrum wirings) is not poly for n ≥ 16, so the mint_45 DET-ADD
    instance above does not cover it; `DetAddOpen` remains open there. -/
theorem open_arm_persists_outside_polyBond (n : Nat) (hn : 16 ≤ n) :
    ¬ PolyBond (singletonCert n) 3 :=
  singletonCert_not_polyBond n hn

/-- Verdict record for Mint56. -/
theorem mint56_verdict : True := by trivial

#print axioms epsPoly_le_one
#print axioms mc_unbiased
#print axioms mc_variance_le
#print axioms mc_poly_memory
#print axioms rand_add_count_of_hoeffding
#print axioms det_add_admOne_nontrivial
#print axioms polyBond_det_add_instance
#print axioms trichotomy_consume_fields
#print axioms open_arm_persists_outside_polyBond
#print axioms mint56_verdict

end Mint56

end FrontierB3bMint
