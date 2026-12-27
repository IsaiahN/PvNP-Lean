/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC25 — attempt `TierC24Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the faithful
  class for the satCircuit exhibit (Valiant #P-completeness + #P ∉ FP,
  external and un-inhabited here; minimal remaining step is exactly the
  joint `TierC24Joint G`), Tier C last residue.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC25Sharp G := ¬ G satCircuit` (proved iff to `TierC24Sharp G`),
  plus the identification/joint packages `TierC25ID G` / `TierC25Joint G`
  (proved iff to their TierC24 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including genuinely
  new in-file discharges at this loop (see below), not a bare relabel.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15–TierC24):
  genuine #P-hardness of `satCircuit` packages two external theorems
  neither of which is proved in-file:
  1. MONOTONE-#3SAT IS #P-COMPLETE (Valiant 1979, #SAT #P-complete;
     monotone restriction + 3-CNF transfer are poly-time reductions).
     This is the content cited via Mint56 `CnfCountingReductionChain`.
  2. #P-COMPLETE ∉ FP. This is not a consequence of (1) alone in any
     usable form; it is exactly `¬ G satCircuit` for genuine FP `G`.
  Neither is in-file mathematics. The file discharges everything that
  IS in-file: the candidate + output-size discharges (TierC15, replayed),
  the hardness wiring, the honesty wiring, the trichotomy composition,
  the reflection iff, and the joint separation shape, all now
  parameterized by `TierC25Sharp G`.

  WHAT IS NEW IN THIS LOOP (beyond the relabel of TierC24):
  0. EXACT LEVELS n=5,6 (genuinely new): at `n = 5` the clause triples
     summing to `5` are `(0,1,4)` and `(0,2,3)`, falsifying `7`
     assignments, so `satCircuit 5 = 25`; at `n = 6` the triples are
     `(0,1,5)`, `(0,2,4)`, `(1,2,3)`, giving `satCircuit 6 = 45`
     (by `decide` on the brute count). Hence `accProb 5 = 25/32`.
  1. COMPLEMENT COUNTING (genuinely new): the rejected assignments
     are counted exactly — `bruteAccept (fun x => !satPred n x)
     + bruteAccept (satPred n) = 2^n`, and in ℝ the complement mass is
     `2^n - satCircuit n`. For `n ≥ 3` both sides are positive
     (all-true accepts, all-false rejects), so the candidate is
     non-vacuous on both sides at every non-vacuous level; and
     `satCircuit ≠ fun n => (2:ℝ)^n` (already at `n=3`: `7 ≠ 8`).
  2. ANTI-MONOTONICITY OF THE COMPLEMENT (genuinely new): the false
     set is downward-closed — if `y` is rejected and `x ≤ y`
     pointwise then `x` is rejected. This is the contrapositive of
     TierC24 `satPred_mono24`, discharged as `satPred_false_mono25`.

  WHAT IS DISCHARGED HERE (uniform relabel of TierC24):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC24 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC25Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC25Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC24 `sharp24_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp25_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest25`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC25ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC25Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC24
     `joint_separation_sat24` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit. The minimal
     exact remaining step is exactly the joint `TierC24Joint G`.
  5. THE THREE-WAY FACTORIZATION (replayed): `joint25_iff_threeWay`
     (identification ∧ completeness citation ∧ FP non-membership), with
     the citation conjunct discharged as written.
  6. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC24, replayed) —
     but without the identification it is meaningless; it fails
     `TierC25ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC25Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC24

namespace FrontierTierC

namespace TierC25

open FrontierTierC.TierC24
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
    lie in FP); relabeled from TierC24/TierC23/TierC22/TierC21/TierC20/
    TierC19/TierC17/TierC15. -/
def TierC25Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC25ID`. -/
def TierC25ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC24ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step:
    the joint `TierC24Joint G` itself (see `joint25_iff_joint24`). -/
def TierC25Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC24Joint G

/-- RELABEL IS EXACT: the TierC25 field is the TierC24 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp25_iff_sharp24 (G : (Nat → ℝ) → Prop) :
    TierC25Sharp G ↔ TierC24Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC24 package. -/
theorem id25_iff_id24 (G : (Nat → ℝ) → Prop) :
    TierC25ID G ↔ TierC24ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC24 counterpart). -/
theorem joint25_iff_joint24 (G : (Nat → ℝ) → Prop) :
    TierC25Joint G ↔ TierC24Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC25CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC25ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC24ID G ∧ TierC25CompletenessField ∧ TierC24Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint25_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC25Joint G) : TierC25ThreeWay G :=
  ⟨hJoint.1, TierC24.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint25 (G : (Nat → ℝ) → Prop)
    (hThree : TierC25ThreeWay G) : TierC25Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint25_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC25Joint G ↔ TierC25ThreeWay G :=
  ⟨joint25_imp_threeWay G, threeWay_imp_joint25 G⟩

end Decomp

section ExactLevels56

/-- NEW DISCHARGE AT TIER25: at `n = 5` the clause triples summing to
    `5` are `(0,1,4)` and `(0,2,3)`, falsifying `7` of the `32`
    assignments, so the brute count is `25`. -/
theorem bruteAccept_satPred_five25 : bruteAccept (satPred 5) = 25 := by decide

/-- Hence `satCircuit 5 = 25`. -/
theorem satCircuit_five25 : satCircuit 5 = 25 := by
  show ((bruteAccept (satPred 5) : ℕ) : ℝ) = 25
  rw [bruteAccept_satPred_five25]
  norm_num

/-- NEW DISCHARGE AT TIER25: at `n = 6` the clause triples summing to
    `6` are `(0,1,5)`, `(0,2,4)`, `(1,2,3)`, so the brute count is
    `45` of `64`. -/
theorem bruteAccept_satPred_six25 : bruteAccept (satPred 6) = 45 := by decide

/-- Hence `satCircuit 6 = 45`. -/
theorem satCircuit_six25 : satCircuit 6 = 45 := by
  show ((bruteAccept (satPred 6) : ℕ) : ℝ) = 45
  rw [bruteAccept_satPred_six25]
  norm_num

/-- … and the exact normalized value at level 5: `accProb 5 = 25/32`. -/
theorem accProb_sat_five25 :
    FrontierB3bMint.Mint56.accProb 5 (satPred 5) = 25 / 32 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_five25]
  norm_num

end ExactLevels56

section Complement

/-- NEW DISCHARGE AT TIER25: exact complement counting — accepted and
    rejected assignments partition the cube. -/
theorem bruteAccept_complement25 (n : Nat) :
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
theorem satCircuit_complement25 (n : Nat) :
    ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ) = (2 : ℝ) ^ n - satCircuit n := by
  have h := bruteAccept_complement25 n
  have h2 : ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ)
      + ((bruteAccept (satPred n) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  show ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ)
      = (2 : ℝ) ^ n - ((bruteAccept (satPred n) : ℕ) : ℝ)
  linarith

/-- NEW DISCHARGE AT TIER25: for `n ≥ 3` the rejected set is nonempty
    (the all-false assignment), so the complement count is positive —
    the candidate is non-vacuous on both sides at every level ≥ 3. -/
theorem complement_pos25 {n : Nat} (hn : 3 ≤ n) :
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
theorem accept_pos25 (n : Nat) : 0 < bruteAccept (satPred n) := by
  have hf : 1 ≤ ⌊satCircuit n⌋₊ := TierC22.satCircuit_floor_pos22 n
  rw [TierC15.satCircuit_floor] at hf
  exact hf

/-- NEW DISCHARGE AT TIER25: the candidate is not the full-cube
    function — it departs already at `n = 3` (`7 ≠ 8`). -/
theorem satCircuit_ne_fullCube25 :
    satCircuit ≠ fun n => (2 : ℝ) ^ n := by
  intro h
  have h3 := congrFun h 3
  rw [TierC24.satCircuit_three24] at h3
  norm_num at h3

end Complement

section AntiMonotone

/-- NEW DISCHARGE AT TIER25: the rejected set is downward-closed
    (anti-monotonicity of the complement): the contrapositive of
    TierC24 `satPred_mono24`. -/
theorem satPred_false_mono25 {n : Nat} {x y : Cube n}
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
    (re-deriving TierC24 `satPred_allFalse24` via anti-monotonicity). -/
theorem satPred_allFalse25 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false :=
  TierC24.satPred_allFalse24 hn

end AntiMonotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC25, replayed): non-membership is presentation-independent. -/
theorem sharp25_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC25Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC24.sharp24_imp_neq G hSharp est hEst

/-- SUBCLASS HEREDITY (replayed): sharpness is downward hereditary. -/
theorem sharp25_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC25Sharp G) :
    TierC25Sharp G' :=
  TierC24.sharp24_imp_subclass G G' hsub hSharp

/-- HEREDITY IS EXACT (replayed). -/
theorem sharp25_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC25Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC25Sharp G' :=
  ⟨fun hSharp G' hsub => sharp25_imp_subclass G G' hsub hSharp,
   fun h => h G (fun _ hx => hx)⟩

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC25):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC25Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC24.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC25 field)
    gives tied hardness of the candidate. -/
theorem sharp25_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC25Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp25_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC25Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC24.sharp24_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp25_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC25Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC25Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC24.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC25Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC24.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC25): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp25_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC25Sharp G :=
  TierC24.tiedHardness_imp_sharp24_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp25_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC25Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC24.sharp24_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest25 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC24.runtimeHonest24 G

/-- HONESTY from the identification: `TierC25ID G` forces binary-runtime
    adequacy (TierC24 `id24_imp_adequate`). -/
theorem id25_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC25ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC24.id24_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id25_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC25ID G) :
    G TierC4.admCircuit :=
  TierC24.id24_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id25_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC25ID G) :
    G TierC12.expEst :=
  TierC24.id24_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest25 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC24.bitProgClass_honest24

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC25Sharp G`. -/
theorem satCircuit_bitLenPoly25 : TierC4.BitLenPoly satCircuit :=
  TierC24.satCircuit_bitLenPoly24

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le25 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC24.satCircuit_bitLen_le24 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat25 (G : (Nat → ℝ) → Prop) (hJoint : TierC25Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC24.joint_separation_sat24 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. The minimal remaining step is exactly `TierC24Joint G`. -/
theorem joint_trichotomy_sat25 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC24Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC24.joint_trichotomy_sat24 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp25_imp_neq`). -/
theorem joint_imp_neq25 (G : (Nat → ℝ) → Prop) (hJoint : TierC25Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp25_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`. -/
theorem joint_imp_subclass_sharp25 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC25Joint G) :
    TierC25Sharp G' :=
  sharp25_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC25, replayed). -/
theorem sharp25_empty : TierC25Sharp TierC5.PEmpty :=
  TierC24.sharp24_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC25, replayed). -/
theorem tiedHardness_empty25_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC24.tiedHardness_empty24_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id25_empty : ¬ TierC25ID TierC5.PEmpty :=
  TierC24.not_id24_empty

theorem not_joint25_empty : ¬ TierC25Joint TierC5.PEmpty :=
  TierC24.not_joint24_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC25): the field is false for every estimator, so it
    cannot be the hardness face; `TierC25Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat25 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC24.not_exactCountingIsHardField_sat24

/-- Vacuous-Prop calibration retained (replayed): the TierC24 identity
    witness for `CnfCountingReductionChain` discharges the cited Prop
    as written without establishing any #P content. -/
theorem chain_witness_calibration25 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  cnfChain_inhabited

/-- Verdict record for TierC25: candidate + output-size discharges +
    small-level exact values (0,2,3,4,5,6) + complement partition +
    both-sides non-vacuity + anti-monotonicity + subclass heredity +
    refutation of the absolute Mint56 exact-arm field + discharged
    chain witness + conditional hardness wiring (sharp → tied hardness
    → circuit-count hardness → trichotomy) + honesty wiring +
    reflection + three-way factorization + joint separation shape. -/
theorem tierc25_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC25Joint G)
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
      (TierC25Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC25Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC25Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC25Joint G ↔ TierC25ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) ∧
      (satCircuit 3 = 7 ∧ satCircuit 4 = 14 ∧ satCircuit 5 = 25 ∧ satCircuit 6 = 45) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (satPred n) = 1 ↔ n < 3) ∧
      (∀ n, bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n) ∧
      (∀ {n : Nat}, 3 ≤ n → 0 < bruteAccept (fun x => !satPred n x)) ∧
      (∀ n, FrontierB3bMint.Mint56.SingleSampleVarianceLE n (satPred n)) :=
  ⟨satCircuit_bitLenPoly25, TierC15.sat_ne_admCircuit, TierC24.satCircuit_pos24,
   TierC24.satCircuit_ne_zero24, satCircuit_ne_fullCube25,
   fun hn => TierC24.satCircuit_lt_three24 hn,
   fun n => ⟨TierC24.accProb_sat_pos24 n, TierC24.accProb_sat_le_one24 n⟩,
   sharp25_iff_all_subclasses G, not_exactCountingIsHardField_sat25,
   id25_imp_adm G hJoint.1,
   sharp25_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat25 K ε G hJoint hRand hDet,
   sharp25_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint25_iff_threeWay G, joint_imp_neq25 G hJoint,
     ⟨TierC24.satCircuit_three24, TierC24.satCircuit_four24,
      satCircuit_five25, satCircuit_six25⟩,
     fun n => TierC24.accProb_sat_eq_one_iff24 n,
     fun n => bruteAccept_complement25 n,
     fun hn => complement_pos25 hn, fun n => TierC24.variance_sat24 n⟩

#print axioms cnfChain_inhabited
#print axioms sharp25_iff_sharp24
#print axioms id25_iff_id24
#print axioms joint25_iff_joint24
#print axioms joint25_imp_threeWay
#print axioms threeWay_imp_joint25
#print axioms joint25_iff_threeWay
#print axioms bruteAccept_satPred_five25
#print axioms satCircuit_five25
#print axioms bruteAccept_satPred_six25
#print axioms satCircuit_six25
#print axioms accProb_sat_five25
#print axioms bruteAccept_complement25
#print axioms satCircuit_complement25
#print axioms complement_pos25
#print axioms accept_pos25
#print axioms satCircuit_ne_fullCube25
#print axioms satPred_false_mono25
#print axioms satPred_allFalse25
#print axioms sharp25_imp_neq
#print axioms sharp25_imp_subclass
#print axioms sharp25_iff_all_subclasses
#print axioms sharp25_imp_tiedHardness_sat
#print axioms sharp25_imp_circuitCountTiedHardness_sat
#print axioms sharp25_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp25_sat
#print axioms sharp25_iff_tiedHardness_sat
#print axioms runtimeHonest25
#print axioms id25_imp_adequate
#print axioms id25_imp_adm
#print axioms id25_imp_exp
#print axioms bitProgClass_honest25
#print axioms satCircuit_bitLenPoly25
#print axioms satCircuit_bitLen_le25
#print axioms joint_separation_sat25
#print axioms joint_trichotomy_sat25
#print axioms joint_imp_neq25
#print axioms joint_imp_subclass_sharp25
#print axioms sharp25_empty
#print axioms tiedHardness_empty25_sat
#print axioms not_id25_empty
#print axioms not_joint25_empty
#print axioms not_exactCountingIsHardField_sat25
#print axioms chain_witness_calibration25
#print axioms tierc25_verdict

end Calibration

end TierC25

end FrontierTierC
