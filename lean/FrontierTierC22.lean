/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC22 — attempt `TierC21Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC21Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC21; Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC22Sharp G := ¬ G satCircuit` (proved iff to `TierC21Sharp G`),
  plus the identification/joint packages `TierC22ID G` / `TierC22Joint G`
  (proved iff to their TierC21 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including two
  genuinely new discharges at this loop (see below), not a bare relabel.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15–TierC21):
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
  parameterized by `TierC22Sharp G`.

  WHAT IS NEW IN THIS LOOP (beyond the uniform relabel of TierC21):
  1. The Mint56 exact-arm field is REFUTED at the candidate exhibit:
     `¬ FrontierB3bMint.Mint56.ExactCountingIsHardField satCircuit`
     (`not_exactCountingIsHardField_sat`), discharged outright. The Mint56
     field quantifies over ALL estimators, so it is false for every
     estimator — it cannot serve as the hardness face. The FP-relative
     `TierC22Sharp G` is the correct residue, and this loop records the
     refutation of the too-strong absolute field at the exhibit.
  2. The hardness witness is re-factorized into the two external
     sub-theorems as SEPARATE named fields with a three-way exact iff
     for the joint (`joint22_iff_threeWay`): identification ∧ the
     completeness citation (`TierC22CompletenessField`, the Mint56 chain
     as written, discharged vacuously by the replayed identity witness)
     ∧ the FP non-membership (`TierC22Sharp G`). The genuinely remaining
     step is still exactly the joint `TierC22Joint G`.
  3. New candidate non-degeneracy discharges: `satCircuit n ≥ 1` for all
     `n` (the all-true assignment satisfies every clause), hence
     `0 < satCircuit n` and `satCircuit ≠ 0` (`satCircuit_pos22`), so the
     candidate is a genuine positive counting function — the named
     non-membership is not a degenerate zero-estimator artifact. Plus
     the cast form of the output bound (`satCircuit_le_pow22`).
  4. The sharp field is shown to transfer to every `G`-computed
     estimator (`sharp22_imp_neq`: `TierC22Sharp G → ∀ est, G est →
     est ≠ satCircuit`), i.e. non-membership is not an artifact of the
     particular presentation of the candidate.

  WHAT IS DISCHARGED HERE (uniform relabel of TierC21):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC21 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC22Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC22Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC21 `sharp21_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp22_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest22`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC22ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC22Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC21
     `joint_separation_sat21` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC21, replayed) —
     but without the identification it is meaningless; it fails
     `TierC22ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC22Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC21

namespace FrontierTierC

namespace TierC22

open FrontierTierC.TierC21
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
    lie in FP); relabeled from TierC21/TierC20/TierC19/TierC18/TierC17/TierC15. -/
def TierC22Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC21ID`. -/
def TierC22ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC21ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step. -/
def TierC22Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC22ID G ∧ TierC22Sharp G

/-- RELABEL IS EXACT: the TierC22 field is the TierC21 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp22_iff_sharp21 (G : (Nat → ℝ) → Prop) :
    TierC22Sharp G ↔ TierC21Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC21 package. -/
theorem id22_iff_id21 (G : (Nat → ℝ) → Prop) :
    TierC22ID G ↔ TierC21ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint22_iff_joint21 (G : (Nat → ℝ) → Prop) :
    TierC22Joint G ↔ TierC21Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC22CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC22ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC22ID G ∧ TierC22CompletenessField ∧ TierC22Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint22_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC22Joint G) : TierC22ThreeWay G :=
  ⟨hJoint.1, TierC21.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint22 (G : (Nat → ℝ) → Prop)
    (hThree : TierC22ThreeWay G) : TierC22Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint22_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC22Joint G ↔ TierC22ThreeWay G :=
  ⟨joint22_imp_threeWay G, threeWay_imp_joint22 G⟩

end Decomp

section ExactFieldRefutation

/-- NEW DISCHARGE AT TIER22: Mint56's absolute exact-arm field
    `ExactCountingIsHardField` (quantifying over ALL estimators) is
    refuted at the candidate exhibit — indeed for every estimator, the
    estimator itself is a counterexample since the antecedent
    `∃ K, ∃ _ : True, ∀ n, est n = adm n` is inhabited by `est = adm`.
    The field is too strong to serve as the hardness face; the
    FP-relative `TierC22Sharp G` is the correct residue. -/
theorem not_exactCountingIsHardField_sat :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit := by
  intro h
  exact h TierC15.satCircuit ⟨0, trivial, fun _ => rfl⟩

end ExactFieldRefutation

section CandidatePositivity

/-- The all-true assignment satisfies `satPred n`: every clause is a
    disjunction containing a coordinate, and all coordinates are true. -/
theorem satPred_allTrue22 (n : Nat) : satPred n (fun _ => true) = true := by
  simp only [satPred, decide_eq_true_eq]
  intro i j k _ _ _
  exact Or.inl trivial

/-- A predicate accepting some cube point has positive brute count. -/
theorem bruteAccept_pos22 (n : Nat) (C : Cube n → Bool) (x0 : Cube n)
    (h : C x0 = true) : 1 ≤ bruteAccept C := by
  unfold bruteAccept
  calc (1 : Nat) = (if C x0 then 1 else 0) := by rw [h]; norm_num
    _ ≤ ∑ x, if C x then 1 else 0 :=
        Finset.single_le_sum (f := fun x => if C x then 1 else 0)
          (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ x0)

/-- NEW DISCHARGE: the candidate counts at least one assignment at every
    level — a genuine positive counting function, not a zero-estimator
    artifact. -/
theorem satCircuit_floor_pos22 (n : Nat) : 1 ≤ ⌊satCircuit n⌋₊ := by
  rw [satCircuit_floor]
  exact bruteAccept_pos22 n (satPred n) (fun _ => true) (satPred_allTrue22 n)

/-- … hence `satCircuit n ≥ 1` in ℝ. -/
theorem satCircuit_pos22 (n : Nat) : 0 < satCircuit n := by
  have h := satCircuit_floor_pos22 n
  rw [satCircuit_floor] at h
  have h2 : (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ) := by
    exact_mod_cast h
  show (0 : ℝ) < ((bruteAccept (satPred n) : ℕ) : ℝ)
  linarith

/-- The candidate is never the zero function. -/
theorem satCircuit_ne_zero22 : satCircuit ≠ fun _ => (0 : ℝ) := by
  intro heq
  have h := congrFun heq 0
  have := satCircuit_pos22 0
  rw [h] at this
  norm_num at this

/-- The real-valued form of the output bound: `satCircuit n ≤ 2^n`.
    (The floor form is TierC15 `satCircuit_floor_le`.) -/
theorem satCircuit_le_pow22 (n : Nat) : satCircuit n ≤ (2 : ℝ) ^ n := by
  have h : bruteAccept (satPred n) ≤ 2 ^ n :=
    bruteAccept_le_two_pow n _
  have h2 : ((bruteAccept (satPred n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  exact h2

end CandidatePositivity

section SharpTransfer

/-- The sharp field transfers to every `G`-computed estimator: if some
    `G`-estimator equaled the candidate, `G` would contain the
    candidate. Non-membership is presentation-independent. -/
theorem sharp22_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC22Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit := by
  intro heq
  exact hSharp (heq ▸ hEst)

end SharpTransfer

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC21):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC22Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC21.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC22 field)
    gives tied hardness of the candidate. -/
theorem sharp22_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC22Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC21.sharp21_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp22_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC22Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC21.sharp21_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp22_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC22Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC21.sharp21_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC22Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC21.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC22Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC21.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC21): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp22_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC22Sharp G :=
  TierC21.tiedHardness_imp_sharp21_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp22_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC22Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC21.sharp21_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest22 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC21.runtimeHonest21 G

/-- HONESTY from the identification: `TierC22ID G` forces binary-runtime
    adequacy (TierC21 `id21_imp_adequate`). -/
theorem id22_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC22ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC21.id21_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id22_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC22ID G) :
    G TierC4.admCircuit :=
  TierC21.id21_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id22_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC22ID G) :
    G TierC12.expEst :=
  TierC21.id21_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest22 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC21.bitProgClass_honest21

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC22Sharp G`. -/
theorem satCircuit_bitLenPoly22 : TierC4.BitLenPoly satCircuit :=
  TierC21.satCircuit_bitLenPoly21

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le22 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC21.satCircuit_bitLen_le21 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat22 (G : (Nat → ℝ) → Prop) (hJoint : TierC22Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC21.joint_separation_sat21 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat22 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC22Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC21.joint_trichotomy_sat21 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp22_imp_neq`). -/
theorem joint_imp_neq22 (G : (Nat → ℝ) → Prop) (hJoint : TierC22Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp22_imp_neq G hJoint.2 est hEst

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC21, replayed). -/
theorem sharp22_empty : TierC22Sharp TierC5.PEmpty :=
  TierC21.sharp21_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC21, replayed). -/
theorem tiedHardness_empty22_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC21.tiedHardness_empty21_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id22_empty : ¬ TierC22ID TierC5.PEmpty :=
  TierC21.not_id21_empty

theorem not_joint22_empty : ¬ TierC22Joint TierC5.PEmpty :=
  TierC21.not_joint21_empty

/-- Verdict record for TierC22: candidate + output-size discharges +
    new-exhibit separation + candidate positivity + refutation of the
    absolute Mint56 exact-arm field + discharged chain witness +
    conditional hardness wiring (sharp → tied hardness →
    circuit-count hardness → trichotomy) + honesty wiring + reflection
    + three-way factorization + joint separation shape + presentation
    transfer. -/
theorem tierc22_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC22Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      (∀ n, 0 < satCircuit n) ∧
      satCircuit ≠ (fun _ : Nat => (0 : ℝ)) ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC22Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC22Joint G ↔ TierC22ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) :=
  ⟨satCircuit_bitLenPoly22, TierC15.sat_ne_admCircuit, satCircuit_pos22,
   satCircuit_ne_zero22, not_exactCountingIsHardField_sat,
   id22_imp_adm G hJoint.1,
   sharp22_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat22 K ε G hJoint hRand hDet,
   sharp22_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint22_iff_threeWay G, joint_imp_neq22 G hJoint⟩

#print axioms cnfChain_inhabited
#print axioms sharp22_iff_sharp21
#print axioms id22_iff_id21
#print axioms joint22_iff_joint21
#print axioms joint22_imp_threeWay
#print axioms threeWay_imp_joint22
#print axioms joint22_iff_threeWay
#print axioms not_exactCountingIsHardField_sat
#print axioms satPred_allTrue22
#print axioms bruteAccept_pos22
#print axioms satCircuit_floor_pos22
#print axioms satCircuit_pos22
#print axioms satCircuit_ne_zero22
#print axioms satCircuit_le_pow22
#print axioms sharp22_imp_neq
#print axioms sharp22_imp_tiedHardness_sat
#print axioms sharp22_imp_circuitCountTiedHardness_sat
#print axioms sharp22_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp22_sat
#print axioms sharp22_iff_tiedHardness_sat
#print axioms runtimeHonest22
#print axioms id22_imp_adequate
#print axioms id22_imp_adm
#print axioms id22_imp_exp
#print axioms bitProgClass_honest22
#print axioms satCircuit_bitLenPoly22
#print axioms satCircuit_bitLen_le22
#print axioms joint_separation_sat22
#print axioms joint_trichotomy_sat22
#print axioms joint_imp_neq22
#print axioms sharp22_empty
#print axioms tiedHardness_empty22_sat
#print axioms not_id22_empty
#print axioms not_joint22_empty
#print axioms tierc22_verdict

end Calibration

end TierC22

end FrontierTierC
