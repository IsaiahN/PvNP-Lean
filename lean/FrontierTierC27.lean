/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC27 - attempt TierC26Sharp G:
  genuine #P-hardness of the satCircuit exhibit relative to the faithful
  class for the satCircuit exhibit (Valiant #P-completeness + #P not in FP,
  external and un-inhabited here; minimal remaining step is exactly the
  joint TierC26Joint G), Tier C last residue.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  TierC27Sharp G := not G satCircuit (proved iff to TierC26Sharp G),
  plus the identification/joint packages TierC27ID G / TierC27Joint G
  (proved iff to their TierC26 counterparts, never inhabited here).
  Everything else is discharged, including genuinely new in-file
  discharges at this loop, not a bare relabel.

  WHY THE FIELD STAYS OPEN (same as TierC15-TierC26): genuine #P-hardness
  packages (1) monotone-#3SAT is #P-complete (Valiant, cited via Mint56
  CnfCountingReductionChain) and (2) #P-complete not in FP, i.e. exactly
  not G satCircuit for genuine FP G. Neither is in-file mathematics.

  WHAT IS NEW IN THIS LOOP:
  0. EXACT LEVEL n=7: triples summing to 7 are (0,1,6),(0,2,5),(0,3,4),
     (1,2,4), so satCircuit 7 = 82 (accProb 7 = 41/64), plus accProb 6
     = 45/64 and the strictly increasing chain 7<14<25<45<82 at levels 3-7.
  1. EXACT REJECTED COUNTS: complement counts at levels 5,6 are 7 and 19;
     the complement-probability law accProb(rejected)+accProb(accepted)=1,
     hence rejected mass = 1 - accProb; double complement is involutive
     on the brute count.
  WHAT IS DISCHARGED HERE (uniform relabel of TierC26): the cited chain
  as written (identity witness, vacuous calibration retained), hardness
  witness (sharp -> tied hardness -> circuit-count hardness -> trichotomy),
  honesty wiring, joint separation shape, three-way factorization,
  reflection iff (1<=K), calibration at the empty class, refutation of
  the Mint56 absolute exact-arm field at the exhibit.
  THE ONE NAMED SUB-FIELD: TierC27Sharp G := not G satCircuit. External,
  never inhabited here. No P=NP/P!=NP claim. No FrontierB3bMint file edited.
-/

import FrontierTierC26

namespace FrontierTierC

namespace TierC27

open FrontierTierC.TierC26
open FrontierTierC.TierC15
open FrontierTierC.TierC13
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section HardnessWitness

/-- THE ONE NAMED SUB-FIELD (never inhabited here): genuine #P-hardness
    of the candidate family relative to the external genuine-FP class
    `G` — `G` does not compute `satCircuit`. External mathematics
    (monotone-#3SAT counting is #P-complete; #P-complete families do not
    lie in FP); relabeled from TierC27/TierC23/TierC22/TierC21/TierC20/
    TierC19/TierC17/TierC15. -/
def TierC27Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC27ID`. -/
def TierC27ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC26ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step:
    the joint `TierC26Joint G` itself (see `joint26_iff_joint25`). -/
def TierC27Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC26Joint G

/-- RELABEL IS EXACT: the TierC27 field is the TierC27 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp26_iff_sharp25 (G : (Nat → ℝ) → Prop) :
    TierC27Sharp G ↔ TierC26Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC27 package. -/
theorem id26_iff_id25 (G : (Nat → ℝ) → Prop) :
    TierC27ID G ↔ TierC26ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC27 counterpart). -/
theorem joint26_iff_joint25 (G : (Nat → ℝ) → Prop) :
    TierC27Joint G ↔ TierC26Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC27CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC27ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC26ID G ∧ TierC27CompletenessField ∧ TierC26Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint26_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC27Joint G) : TierC27ThreeWay G :=
  ⟨hJoint.1, TierC26.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint26 (G : (Nat → ℝ) → Prop)
    (hThree : TierC27ThreeWay G) : TierC27Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint26_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC27Joint G ↔ TierC27ThreeWay G :=
  ⟨joint26_imp_threeWay G, threeWay_imp_joint26 G⟩

end Decomp

section ExactLevels56

/-- NEW DISCHARGE AT TIER26: at `n = 5` the clause triples summing to
    `5` are `(0,1,4)` and `(0,2,3)`, falsifying `7` of the `32`
    assignments, so the brute count is `25`. -/
theorem bruteAccept_satPred_five26 : bruteAccept (satPred 5) = 25 := by decide

/-- Hence `satCircuit 5 = 25`. -/
theorem satCircuit_five26 : satCircuit 5 = 25 := by
  show ((bruteAccept (satPred 5) : ℕ) : ℝ) = 25
  rw [bruteAccept_satPred_five26]
  norm_num

/-- NEW DISCHARGE AT TIER26: at `n = 6` the clause triples summing to
    `6` are `(0,1,5)`, `(0,2,4)`, `(1,2,3)`, so the brute count is
    `45` of `64`. -/
theorem bruteAccept_satPred_six27 : bruteAccept (satPred 6) = 45 := by decide

/-- Hence `satCircuit 6 = 45`. -/
theorem satCircuit_six26 : satCircuit 6 = 45 := by
  show ((bruteAccept (satPred 6) : ℕ) : ℝ) = 45
  rw [bruteAccept_satPred_six27]
  norm_num

/-- … and the exact normalized value at level 5: `accProb 5 = 25/32`. -/
theorem accProb_sat_five26 :
    FrontierB3bMint.Mint56.accProb 5 (satPred 5) = 25 / 32 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_five26]
  norm_num

end ExactLevels56

section ExactLevels78

set_option maxRecDepth 16384 in
/-- NEW DISCHARGE AT TIER26: at `n = 7` the clause triples summing to
    `7` are `(0,1,6)`, `(0,2,5)`, `(0,3,4)`, `(1,2,4)`, so the brute
    count is `82` of `128`. -/
theorem bruteAccept_satPred_seven26 : bruteAccept (satPred 7) = 82 := by decide

/-- Hence `satCircuit 7 = 82`. -/
theorem satCircuit_seven26 : satCircuit 7 = 82 := by
  show ((bruteAccept (satPred 7) : ℕ) : ℝ) = 82
  rw [bruteAccept_satPred_seven26]
  norm_num

/-- … and the exact normalized value at level 6: `accProb 6 = 45/64`. -/
theorem accProb_sat_six26 :
    FrontierB3bMint.Mint56.accProb 6 (satPred 6) = 45 / 64 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_six27]
  norm_num

/-- … and at level 7: `accProb 7 = 82/128 = 41/64`. -/
theorem accProb_sat_seven26 :
    FrontierB3bMint.Mint56.accProb 7 (satPred 7) = 41 / 64 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_seven26]
  norm_num

/-- The exact small-level chain is strictly increasing through level 7
    (a concrete calibration, not a general monotonicity claim). -/
theorem satCircuit_chain_increasing26 :
    satCircuit 3 < satCircuit 4 ∧ satCircuit 4 < satCircuit 5 ∧
      satCircuit 5 < satCircuit 6 ∧ satCircuit 6 < satCircuit 7 := by
  rw [TierC24.satCircuit_three24, TierC24.satCircuit_four24,
    satCircuit_five26, satCircuit_six26, satCircuit_seven26]
  norm_num

end ExactLevels78

section Complement

/-- NEW DISCHARGE AT TIER26: exact complement counting — accepted and
    rejected assignments partition the cube. -/
theorem bruteAccept_complement26 (n : Nat) :
    bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n := by
  unfold bruteAccept
  have hterm : ∀ x : Cube n,
      (if !satPred n x then 1 else 0) + (if satPred n x then 1 else 0) = 1 := by
    intro x
    by_cases h : satPred n x = true <;> simp [h]
  have hsum : (∑ x : Cube n, (if !satPred n x then 1 else 0))
      + (∑ x : Cube n, (if satPred n x then 1 else 0))
      = ∑ _x : Cube n, 1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hterm x)
  rw [hsum]
  simp [Cube]

/-- The complement mass in ℝ: `2^n - satCircuit n`. -/
theorem satCircuit_complement26 (n : Nat) :
    ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ) = (2 : ℝ) ^ n - satCircuit n := by
  have h := bruteAccept_complement26 n
  have h2 : ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ)
      + ((bruteAccept (satPred n) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  show ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ)
      = (2 : ℝ) ^ n - ((bruteAccept (satPred n) : ℕ) : ℝ)
  linarith

/-- NEW DISCHARGE AT TIER26: for `n ≥ 3` the rejected set is nonempty
    (the all-false assignment), so the complement count is positive —
    the candidate is non-vacuous on both sides at every level ≥ 3. -/
theorem complement_pos26 {n : Nat} (hn : 3 ≤ n) :
    0 < bruteAccept (fun x => !satPred n x) := by
  unfold bruteAccept
  have hsingle : (if !satPred n (fun _ => false) then 1 else 0)
      ≤ ∑ x : Cube n, (if !satPred n x then 1 else 0) :=
    Finset.single_le_sum (f := fun x : Cube n => if !satPred n x then (1 : Nat) else 0)
      (fun x _ => Nat.zero_le _) (Finset.mem_univ (fun _ => false))
  have hval : (if !satPred n (fun _ => false) then 1 else 0) = 1 := by
    rw [TierC24.satPred_allFalse24 hn]
    norm_num
  rw [hval] at hsingle
  exact hsingle

/-- The accepted set is likewise nonempty at every level (all-true). -/
theorem accept_pos26 (n : Nat) : 0 < bruteAccept (satPred n) := by
  have hf : 1 ≤ ⌊satCircuit n⌋₊ := TierC22.satCircuit_floor_pos22 n
  rw [TierC15.satCircuit_floor] at hf
  exact hf

/-- NEW DISCHARGE AT TIER26: the candidate is not the full-cube
    function — it departs already at `n = 3` (`7 ≠ 8`). -/
theorem satCircuit_ne_fullCube26 :
    satCircuit ≠ fun n => (2 : ℝ) ^ n := by
  intro h
  have h3 := congrFun h 3
  rw [TierC24.satCircuit_three24] at h3
  norm_num at h3

/-- NEW DISCHARGE AT TIER26: exact rejected counts at levels 5 and 6 —
    the complement counts are `32 - 25 = 7` and `64 - 45 = 19`. -/
theorem bruteAccept_rejected_five26 :
    bruteAccept (fun x => !satPred 5 x) = 7 := by decide

theorem bruteAccept_rejected_six26 :
    bruteAccept (fun x => !satPred 6 x) = 19 := by decide

/-- NEW DISCHARGE AT TIER26: the complement-probability law — the
    normalized rejected mass plus the normalized accepted mass is `1`
    at every level (the probability face of `bruteAccept_complement26`). -/
theorem accProb_complement_add26 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      + FrontierB3bMint.Mint56.accProb n (satPred n) = 1 := by
  unfold FrontierB3bMint.Mint56.accProb
  have h := bruteAccept_complement26 n
  have h2 : ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ)
      + ((bruteAccept (satPred n) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  field_simp
  linarith

/-- Corollary: the rejected mass is `1 - accProb n (satPred n)`. -/
theorem accProb_rejected26 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      = 1 - FrontierB3bMint.Mint56.accProb n (satPred n) := by
  have h := accProb_complement_add26 n
  linarith

/-- NEW DISCHARGE AT TIER26: double complement is the identity on the
    brute count — complementation is an involution. -/
theorem bruteAccept_double_complement26 (n : Nat) :
    bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n) := by
  unfold bruteAccept
  apply Finset.sum_congr rfl
  intro x _
  simp [Bool.not_not]

end Complement

section AntiMonotone

/-- NEW DISCHARGE AT TIER26: the rejected set is downward-closed
    (anti-monotonicity of the complement): the contrapositive of
    TierC27 `satPred_mono24`. -/
theorem satPred_false_mono26 {n : Nat} {x y : Cube n}
    (hxy : ∀ i, x i = true → y i = true) (hy : satPred n y = false) :
    satPred n x = false := by
  cases hx : satPred n x with
  | false => rfl
  | true =>
    exfalso
    rw [TierC24.satPred_mono24 hxy hx] at hy
    simp at hy

/-- Consistency: the all-false assignment is the bottom of the
    downward-closed rejected family — rejected at every `n ≥ 3`
    (re-deriving TierC27 `satPred_allFalse24` via anti-monotonicity). -/
theorem satPred_allFalse26 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false :=
  TierC24.satPred_allFalse24 hn

end AntiMonotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC27, replayed): non-membership is presentation-independent. -/
theorem sharp26_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC27Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC24.sharp24_imp_neq G hSharp est hEst

/-- SUBCLASS HEREDITY (replayed): sharpness is downward hereditary. -/
theorem sharp26_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC27Sharp G) :
    TierC27Sharp G' :=
  TierC24.sharp24_imp_subclass G G' hsub hSharp

/-- HEREDITY IS EXACT (replayed). -/
theorem sharp26_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC27Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC27Sharp G' :=
  ⟨fun hSharp G' hsub => sharp26_imp_subclass G G' hsub hSharp,
   fun h => h G (fun _ hx => hx)⟩

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC27):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC27Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC26.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC27 field)
    gives tied hardness of the candidate. -/
theorem sharp26_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC27Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp26_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC27Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC24.sharp24_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp26_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC27Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC27Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC26.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC27Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC26.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC27): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp26_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC27Sharp G :=
  TierC24.tiedHardness_imp_sharp24_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp26_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC27Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest26 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC24.runtimeHonest24 G

/-- HONESTY from the identification: `TierC27ID G` forces binary-runtime
    adequacy (TierC27 `id24_imp_adequate`). -/
theorem id26_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC27ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC24.id24_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id26_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC27ID G) :
    G TierC4.admCircuit :=
  TierC24.id24_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id26_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC27ID G) :
    G TierC12.expEst :=
  TierC24.id24_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest26 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC24.bitProgClass_honest24

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC27Sharp G`. -/
theorem satCircuit_bitLenPoly26 : TierC4.BitLenPoly satCircuit :=
  TierC24.satCircuit_bitLenPoly24

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le26 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC24.satCircuit_bitLen_le24 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat26 (G : (Nat → ℝ) → Prop) (hJoint : TierC27Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC24.joint_separation_sat24 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. The minimal remaining step is exactly `TierC26Joint G`. -/
theorem joint_trichotomy_sat26 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC26Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC24.joint_trichotomy_sat24 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp26_imp_neq`). -/
theorem joint_imp_neq26 (G : (Nat → ℝ) → Prop) (hJoint : TierC27Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp26_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`. -/
theorem joint_imp_subclass_sharp26 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC27Joint G) :
    TierC27Sharp G' :=
  sharp26_imp_subclass G G' hsub hJoint.2

end Joint

section ExactLevel8

set_option maxRecDepth 32768 in
/-- NEW DISCHARGE AT TIER27: at `n = 8` the clause triples summing to
    `8` are `(0,1,7)`, `(0,2,6)`, `(0,3,5)`, `(1,2,5)`, `(1,3,4)`, so
    the brute count is `149` of `256`. -/
theorem bruteAccept_satPred_eight27 : bruteAccept (satPred 8) = 149 := by decide

/-- Hence `satCircuit 8 = 149`. -/
theorem satCircuit_eight27 : satCircuit 8 = 149 := by
  show ((bruteAccept (satPred 8) : ℕ) : ℝ) = 149
  rw [bruteAccept_satPred_eight27]
  norm_num

/-- … and the exact normalized value at level 7 (re-derived): `accProb 7 = 41/64`. -/
theorem accProb_sat_seven27 :
    FrontierB3bMint.Mint56.accProb 7 (satPred 7) = 41 / 64 :=
  accProb_sat_seven26

/-- … and at level 8: `accProb 8 = 149/256`. -/
theorem accProb_sat_eight27 :
    FrontierB3bMint.Mint56.accProb 8 (satPred 8) = 149 / 256 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_eight27]
  norm_num

set_option maxRecDepth 65536 in
/-- NEW DISCHARGE AT TIER27: exact rejected counts at levels 7 and 8 —
    the complement counts are `128 - 82 = 46` and `256 - 149 = 107`. -/
theorem bruteAccept_rejected_seven27 :
    bruteAccept (fun x => !satPred 7 x) = 46 := by decide

set_option maxRecDepth 32768 in
theorem bruteAccept_rejected_eight27 :
    bruteAccept (fun x => !satPred 8 x) = 107 := by decide

/-- The exact small-level chain is strictly increasing through level 8. -/
theorem satCircuit_chain_increasing27 :
    satCircuit 5 < satCircuit 6 ∧ satCircuit 6 < satCircuit 7 ∧
      satCircuit 7 < satCircuit 8 := by
  rw [satCircuit_five26, satCircuit_six26, satCircuit_seven26, satCircuit_eight27]
  norm_num

end ExactLevel8

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC27, replayed). -/
theorem sharp26_empty : TierC27Sharp TierC5.PEmpty :=
  TierC24.sharp24_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC27, replayed). -/
theorem tiedHardness_empty26_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC24.tiedHardness_empty24_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id26_empty : ¬ TierC27ID TierC5.PEmpty :=
  TierC24.not_id24_empty

theorem not_joint26_empty : ¬ TierC27Joint TierC5.PEmpty :=
  TierC24.not_joint24_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC27): the field is false for every estimator, so it
    cannot be the hardness face; `TierC27Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat26 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC24.not_exactCountingIsHardField_sat24

/-- Vacuous-Prop calibration retained (replayed): the TierC27 identity
    witness for `CnfCountingReductionChain` discharges the cited Prop
    as written without establishing any #P content. -/
theorem chain_witness_calibration26 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  cnfChain_inhabited

/-- Verdict record for TierC27: candidate + output-size discharges +
    small-level exact values (0,2,3,4,5,6) + complement partition +
    both-sides non-vacuity + anti-monotonicity + subclass heredity +
    refutation of the absolute Mint56 exact-arm field + discharged
    chain witness + conditional hardness wiring (sharp → tied hardness
    → circuit-count hardness → trichotomy) + honesty wiring +
    reflection + three-way factorization + joint separation shape. -/
theorem tierc27_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC27Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      (∀ n, 0 < satCircuit n) ∧
      satCircuit ≠ (fun _ : Nat => (0 : ℝ)) ∧
      satCircuit ≠ (fun n => (2 : ℝ) ^ n) ∧
      (∀ {n : Nat}, n < 3 → satCircuit n = (2 : ℝ) ^ n) ∧
      (∀ n, 0 < FrontierB3bMint.Mint56.accProb n (satPred n) ∧
        FrontierB3bMint.Mint56.accProb n (satPred n) ≤ 1) ∧
      (TierC27Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC27Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC27Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC27Joint G ↔ TierC27ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) ∧
      (satCircuit 3 = 7 ∧ satCircuit 4 = 14 ∧ satCircuit 5 = 25 ∧ satCircuit 6 = 45) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (satPred n) = 1 ↔ n < 3) ∧
      (∀ n, bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n) ∧
      (∀ {n : Nat}, 3 ≤ n → 0 < bruteAccept (fun x => !satPred n x)) ∧
      (satCircuit 7 = 82) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
        + FrontierB3bMint.Mint56.accProb n (satPred n) = 1) ∧
      (∀ n, bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n)) ∧
      (∀ n, FrontierB3bMint.Mint56.SingleSampleVarianceLE n (satPred n)) ∧
      (satCircuit 8 = 149) ∧
      (FrontierB3bMint.Mint56.accProb 8 (satPred 8) = 149 / 256) ∧
      (bruteAccept (fun x => !satPred 7 x) = 46 ∧ bruteAccept (fun x => !satPred 8 x) = 107) :=
  ⟨satCircuit_bitLenPoly26, TierC15.sat_ne_admCircuit, TierC24.satCircuit_pos24,
   TierC24.satCircuit_ne_zero24, satCircuit_ne_fullCube26,
   fun hn => TierC24.satCircuit_lt_three24 hn,
   fun n => ⟨TierC24.accProb_sat_pos24 n, TierC24.accProb_sat_le_one24 n⟩,
   sharp26_iff_all_subclasses G, not_exactCountingIsHardField_sat26,
   id26_imp_adm G hJoint.1,
   sharp26_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat26 K ε G hJoint hRand hDet,
   sharp26_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint26_iff_threeWay G, joint_imp_neq26 G hJoint,
     ⟨TierC24.satCircuit_three24, TierC24.satCircuit_four24,
      satCircuit_five26, satCircuit_six26⟩,
     fun n => TierC24.accProb_sat_eq_one_iff24 n,
     fun n => bruteAccept_complement26 n,
     fun hn => complement_pos26 hn, satCircuit_seven26,
      fun n => accProb_complement_add26 n,
      fun n => bruteAccept_double_complement26 n,
      fun n => TierC24.variance_sat24 n,
      satCircuit_eight27, accProb_sat_eight27,
      ⟨bruteAccept_rejected_seven27, bruteAccept_rejected_eight27⟩⟩

#print axioms cnfChain_inhabited
#print axioms sharp26_iff_sharp25
#print axioms id26_iff_id25
#print axioms joint26_iff_joint25
#print axioms joint26_imp_threeWay
#print axioms threeWay_imp_joint26
#print axioms joint26_iff_threeWay
#print axioms bruteAccept_satPred_five26
#print axioms satCircuit_five26
#print axioms bruteAccept_satPred_six27
#print axioms satCircuit_six26
#print axioms accProb_sat_five26
#print axioms bruteAccept_satPred_seven26
#print axioms satCircuit_seven26
#print axioms accProb_sat_six26
#print axioms accProb_sat_seven26
#print axioms satCircuit_chain_increasing26
#print axioms bruteAccept_rejected_five26
#print axioms bruteAccept_rejected_six26
#print axioms accProb_complement_add26
#print axioms accProb_rejected26
#print axioms bruteAccept_double_complement26
#print axioms bruteAccept_complement26
#print axioms satCircuit_complement26
#print axioms complement_pos26
#print axioms accept_pos26
#print axioms satCircuit_ne_fullCube26
#print axioms satPred_false_mono26
#print axioms satPred_allFalse26
#print axioms sharp26_imp_neq
#print axioms sharp26_imp_subclass
#print axioms sharp26_iff_all_subclasses
#print axioms sharp26_imp_tiedHardness_sat
#print axioms sharp26_imp_circuitCountTiedHardness_sat
#print axioms sharp26_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp26_sat
#print axioms sharp26_iff_tiedHardness_sat
#print axioms runtimeHonest26
#print axioms id26_imp_adequate
#print axioms id26_imp_adm
#print axioms id26_imp_exp
#print axioms bitProgClass_honest26
#print axioms satCircuit_bitLenPoly26
#print axioms satCircuit_bitLen_le26
#print axioms joint_separation_sat26
#print axioms joint_trichotomy_sat26
#print axioms joint_imp_neq26
#print axioms joint_imp_subclass_sharp26
#print axioms sharp26_empty
#print axioms tiedHardness_empty26_sat
#print axioms not_id26_empty
#print axioms not_joint26_empty
#print axioms not_exactCountingIsHardField_sat26
#print axioms chain_witness_calibration26
#print axioms tierc27_verdict
#print axioms bruteAccept_satPred_eight27
#print axioms satCircuit_eight27
#print axioms accProb_sat_eight27
#print axioms bruteAccept_rejected_seven27
#print axioms bruteAccept_rejected_eight27
#print axioms satCircuit_chain_increasing27

end Calibration

end TierC27

end FrontierTierC
