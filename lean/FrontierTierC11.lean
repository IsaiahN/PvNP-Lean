/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC11 — attempt `TierC10Joint G`:
  the settled #P-hardness conjunction `SharpPHardCircuitCountP ProgClass`
  IS discharged here (by growth), and the residue of the joint is
  isolated to the single conjunct it always was: the class
  identification `G ↔ ProgClass`.

  VERDICT (kernel-checked here): PARTIAL. `TierC10Joint G` splits as
  (class identification) ∧ (`SharpPHardCircuitCountP ProgClass`); the
  hardness conjunct is discharged (`sharpP_progClass`) and hence
  `TierC10Joint G ↔ TierC11ID G` (`joint_iff_id`). The one named
  sub-field that remains is `TierC11ID G`, never inhabited here.

  HOW THE HARDNESS CONJUNCT CLOSES (and what it does NOT mean):

  `ProgClass` (TierC10) is a class of integer *polynomial* functions:
  every program's eval is `≤ c·(n+1)^K` (`PolyProg.eval_cost_poly`), so
  no `ProgClass` estimator can even express an exponential-valued
  function. The exhibit `admCircuit` is exponential along odd inputs:
  on `n = 2m+1`, exactly `2^(2m)` of the `2^(2m+1)` cube points satisfy
  the majority predicate `majPred` (the complement pairing: exactly one
  of `x` and its bitwise flip has weight `> n/2` for odd `n`), so
  `admCircuit (2m+1) = 2^(2m)` on the nose
  (`bruteAccept_majPred_odd`, `admCircuit_floor_odd`). A poly-bounded
  eval therefore cannot equal `admCircuit` on all odd points
  (`not_progClass_admCircuit`, via `TierC3.exists_pow_gt_mul` scaled by
  `2^(K+1)`), which is exactly `SharpPHardCircuitCountP ProgClass`.

  HONESTY CAVEAT (load-bearing): this is NOT settled #P-hardness of
  circuit counting. It is a growth triviality of the exhibited model:
  `ProgClass` excludes the function `n ↦ 2^(n-1)` too
  (`not_progClass_exp`), a function in genuine FP (output bit-length
  `n`, computed trivially — its values grow exponentially but its
  descriptions do not). The genuine poly-time TM class computes
  exponential-valued functions with polynomial output bit-length, so
  non-membership in `ProgClass` proves nothing about computation, let
  alone #P-hardness. The moral of TierC11 is therefore calibration,
  not settlement: the `SharpPHardCircuitCountP ProgClass` conjunct of
  the joint is empty of #P content over the polynomial-valued model,
  and the joint's real residue remains solely the class identification
  `TierC11ID G` (whether the external genuine TM class `G` equals the
  exhibited program class — which, for the genuine `G`, it does not,
  since `G` contains `2^(n-1)` and `ProgClass` does not; that
  direction is left as the named field, never discharged here).

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is
  edited. The external TM class `G` and the Mint56 cited fields are
  named, never inhabited.
-/
import FrontierTierC10

namespace FrontierTierC

namespace TierC11

open FrontierTierC.TierC10
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Flip

/-- The complement (bitwise flip) of a cube point. -/
def flip (n : Nat) (x : Cube n) : Cube n := fun i => !(x i)

/-- The flip is an involution. -/
theorem flip_involutive (n : Nat) : Function.Involutive (flip n) := by
  intro x
  funext i
  simp [flip]

/-- Reindexing a sum by the flip changes nothing (the flip is an
    involution, hence a bijection of the cube). -/
theorem sum_comp_flip (n : Nat) (f : Cube n → Nat) :
    (∑ x, f (flip n x)) = ∑ x, f x :=
  Equiv.sum_comp ⟨flip n, flip n, flip_involutive n, flip_involutive n⟩ f

end Flip

section MajCount

/-- Exactly one of `x` and `flip x` clears the majority threshold on an
    odd-sized cube (their weights sum to `n = 2m+1`, so exactly one has
    `2·weight > n`). -/
theorem ind_flip_add (m : Nat) (x : Cube (2 * m + 1)) :
    (if TierC4.majPred (2 * m + 1) x then 1 else 0) +
      (if TierC4.majPred (2 * m + 1) (flip _ x) then 1 else 0) = 1 := by
  have hflip : (Finset.univ.filter (fun i => flip _ x i)).card
      = (2 * m + 1) - (Finset.univ.filter (fun i => x i)).card := by
    have hneg : Finset.univ.filter (fun i => flip _ x i)
        = Finset.univ.filter (fun i => ¬ x i) := by
      apply Finset.filter_congr
      intro i _
      simp [flip, Bool.not_eq_true]
    rw [hneg, Finset.card_filter, Finset.card_filter]
    have hsum : (∑ i : Fin (2 * m + 1), (if ¬ x i then 1 else 0))
        + (∑ i : Fin (2 * m + 1), (if x i then 1 else 0)) = 2 * m + 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i : Fin (2 * m + 1),
          (if ¬ x i then 1 else 0) + (if x i then 1 else 0) = 1 := by
        intro i
        by_cases hx : x i = true <;> simp [hx]
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      simp
    omega
  by_cases h : (Finset.univ.filter (fun i => x i)).card * 2 > 2 * m + 1
  · have h2 : ¬ (Finset.univ.filter (fun i => flip _ x i)).card * 2 > 2 * m + 1 := by
      rw [hflip]; omega
    simp [TierC4.majPred, h, h2]
  · have h2 : (Finset.univ.filter (fun i => flip _ x i)).card * 2 > 2 * m + 1 := by
      rw [hflip]; omega
    simp [TierC4.majPred, h, h2]

/-- On odd inputs the majority count is exactly half the cube:
    `2 · bruteAccept (majPred (2m+1)) = 2^(2m+1)`. -/
theorem two_mul_bruteAccept_majPred_odd (m : Nat) :
    2 * FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 * m + 1))
      = 2 ^ (2 * m + 1) := by
  have h1 : (∑ x, ((if TierC4.majPred (2 * m + 1) x then 1 else 0) +
      (if TierC4.majPred (2 * m + 1) (flip _ x) then 1 else 0)))
      = ∑ x, (1 : Nat) :=
    Finset.sum_congr rfl (fun x _ => ind_flip_add m x)
  rw [Finset.sum_add_distrib] at h1
  have h2 : (∑ x, (if TierC4.majPred (2 * m + 1) (flip _ x) then 1 else 0))
      = ∑ x, (if TierC4.majPred (2 * m + 1) x then 1 else 0) :=
    sum_comp_flip _ (fun x => if TierC4.majPred (2 * m + 1) x then 1 else 0)
  have h3 : (∑ _x : Cube (2 * m + 1), (1 : Nat)) = 2 ^ (2 * m + 1) := by simp
  unfold FrontierB3bMint.Mint45.bruteAccept
  omega

/-- Hence the exact odd count: `bruteAccept (majPred (2m+1)) = 2^(2m)`. -/
theorem bruteAccept_majPred_odd (m : Nat) :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 * m + 1)) = 2 ^ (2 * m) := by
  have h := two_mul_bruteAccept_majPred_odd m
  have hpow : (2 : Nat) ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by
    rw [pow_succ]; ring
  omega

/-- The exhibit at odd inputs: `⌊admCircuit (2m+1)⌋₊ = 2^(2m)`. -/
theorem admCircuit_floor_odd (m : Nat) :
    ⌊TierC4.admCircuit (2 * m + 1)⌋₊ = 2 ^ (2 * m) := by
  rw [TierC4.admCircuit_floor]
  exact bruteAccept_majPred_odd m

end MajCount

section SharpPClose

/-- NON-MEMBERSHIP BY GROWTH (generalized): any estimator that is
    exponentially large (`2^(2m)`) along odd inputs is not in
    `ProgClass` — its evals are poly-bounded. -/
theorem not_progClass_of_odd_exp {est : Nat → ℝ}
    (h : ∀ m, ⌊est (2 * m + 1)⌋₊ = 2 ^ (2 * m)) :
    ¬ TierC10.ProgClass est := by
  rintro ⟨p, hp⟩
  obtain ⟨K, c, hc⟩ := p.eval_cost_poly
  obtain ⟨t, ht⟩ := TierC3.exists_pow_gt_mul K (2 ^ (K + 1) * c)
  have hfloor : p.eval (2 * t + 1) = 2 ^ (2 * t) := by
    have h2 := h t
    rw [hp (2 * t + 1), Nat.floor_natCast] at h2
    exact h2
  have hbound := (hc (2 * t + 1)).1
  have heq : (2 * t + 1) + 1 = 2 * t + 2 := by ring
  rw [heq] at hbound
  have hlt : c * (2 * t + 2) ^ K < 2 ^ (2 * t) := by
    calc c * (2 * t + 2) ^ K
        = c * (2 ^ K * (t + 1) ^ K) := by
          rw [show 2 * t + 2 = 2 * (t + 1) by ring, mul_pow]
      _ ≤ 2 ^ (K + 1) * c * (t + 1) ^ K := by
          have h2 : c * 2 ^ K ≤ 2 ^ (K + 1) * c := by
            have heq2 : 2 ^ (K + 1) * c = 2 * (c * 2 ^ K) := by
              rw [pow_succ]; ring
            rw [heq2]; omega
          calc c * (2 ^ K * (t + 1) ^ K)
              = (c * 2 ^ K) * (t + 1) ^ K := by ring
            _ ≤ (2 ^ (K + 1) * c) * (t + 1) ^ K :=
                Nat.mul_le_mul h2 (le_refl _)
      _ < 2 ^ t := ht
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- THE HARDNESS CONJUNCT, DISCHARGED: `SharpPHardCircuitCountP ProgClass`
    holds outright — `admCircuit` outgrows every program's eval along
    odd inputs. (Growth triviality, not #P-hardness: see file header.) -/
theorem not_progClass_admCircuit : ¬ TierC10.ProgClass TierC4.admCircuit :=
  not_progClass_of_odd_exp admCircuit_floor_odd

/-- As stated in TierC5's field form. -/
theorem sharpP_progClass : TierC5.SharpPHardCircuitCountP TierC10.ProgClass :=
  not_progClass_admCircuit

/-- CALIBRATION: the discharged hardness is a model artifact, not #P
    content — the trivially-computable `n ↦ 2^(n-1)` (polynomial output
    bit-length, in genuine FP) is likewise not in `ProgClass`. -/
theorem not_progClass_exp :
    ¬ TierC10.ProgClass (fun n => ((2 ^ (n - 1) : Nat) : ℝ)) := by
  apply not_progClass_of_odd_exp
  intro m
  have h : (2 * m + 1) - 1 = 2 * m := by omega
  rw [h]
  exact Nat.floor_natCast _

/-- The polynomial-valuedness that makes non-membership a growth
    statement in the first place: every `ProgClass` estimator has
    poly-bounded values (floors). -/
theorem progClass_polyValued {est : Nat → ℝ} (h : TierC10.ProgClass est) :
    ∃ K c, ∀ n, ⌊est n⌋₊ ≤ c * (n + 1) ^ K := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨K, c, hc⟩ := p.eval_cost_poly
  refine ⟨K, c, fun n => ?_⟩
  have hfloor : ⌊est n⌋₊ = p.eval n := by
    rw [hp n]; exact Nat.floor_natCast _
  rw [hfloor]
  exact (hc n).1

end SharpPClose

section JointResidue

/-- THE ONE REMAINING NAMED SUB-FIELD: the class identification of the
    external Turing-machine class `G` with the exhibited program class.
    Never inhabited here. (For the genuine `G` this is false — `G`
    contains `2^(n-1)`, `ProgClass` does not — but that refutation
    relative to a formal genuine `G` is beyond this loop.) -/
def TierC11ID (G : (Nat → ℝ) → Prop) : Prop :=
  ∀ est, G est ↔ TierC10.ProgClass est

/-- The joint residue, exactly: `TierC10Joint G ↔ TierC11ID G`, since
    the hardness conjunct is now discharged. -/
theorem joint_iff_id (G : (Nat → ℝ) → Prop) :
    TierC10.TierC10Joint G ↔ TierC11ID G :=
  ⟨fun h => h.1, fun h => ⟨h, sharpP_progClass⟩⟩

/-- With the hardness conjunct discharged, the joint's exploitation is
    discharged modulo the identification alone. -/
theorem id_consumption_detAdd (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (_hID : TierC11ID G) :    TierC8.DetAddTiedField K TierC10.ProgClass :=
  (TierC10.detAddTiedField_iff_sharpP_progClass K hK).mpr sharpP_progClass

/-- The trichotomy composition at the exhibited class (SharpP discharged;
    the randomized and DET-ADD arms remain named hypotheses). -/
theorem trichotomy_progClass (K : Nat) (ε : Nat → ℝ)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass TierC10.ProgClass) K) :=
  TierC5.trichotomy_of_sharpP K ε TierC10.ProgClass sharpP_progClass hRand hDet

/-- The cited Maj-padding reduction chain rides along with the
    discharged hardness (named chain, never inhabited). -/
theorem consume_chain_progClass (K : Nat)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC5.consume_chain_of_sharpP K TierC10.ProgClass sharpP_progClass hChain

/-- Verdict record: odd-count exactness + discharged SharpP + model
    calibration + trichotomy composition. -/
theorem tierc11_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    TierC5.SharpPHardCircuitCountP TierC10.ProgClass ∧
      TierC8.DetAddTiedField K TierC10.ProgClass ∧
      FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass TierC10.ProgClass) K) :=
  ⟨sharpP_progClass,
   (TierC10.detAddTiedField_iff_sharpP_progClass K hK).mpr sharpP_progClass,
   trichotomy_progClass K ε hRand hDet⟩

#print axioms flip_involutive
#print axioms sum_comp_flip
#print axioms ind_flip_add
#print axioms two_mul_bruteAccept_majPred_odd
#print axioms bruteAccept_majPred_odd
#print axioms admCircuit_floor_odd
#print axioms not_progClass_of_odd_exp
#print axioms not_progClass_admCircuit
#print axioms sharpP_progClass
#print axioms not_progClass_exp
#print axioms progClass_polyValued
#print axioms joint_iff_id
#print axioms id_consumption_detAdd
#print axioms trichotomy_progClass
#print axioms consume_chain_progClass
#print axioms tierc11_verdict

end JointResidue

end TierC11

end FrontierTierC
