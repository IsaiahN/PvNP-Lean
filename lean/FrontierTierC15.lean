/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC15 — attempt the GENUINE
  residue left by TierC14: a genuinely #P-complete family outside
  genuine FP.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC15Sharp G := ¬ G satCircuit` (genuine #P-hardness of the new
  candidate family relative to the external genuine-FP class `G`),
  plus the class-identification package `TierC15ID G` (named, never
  inhabited here, since `G` is external). Everything else is discharged.

  WHY THE EXHIBIT CHANGES (TierC14 calibration): TierC14 discharged
  `¬ BitProgClass admCircuit` by parity, but `admCircuit` (majority
  counting) is in genuine FP, so that non-membership refutes
  `BitProgClass` as FP-faithful (`BitProgClass ⊊ FP`) and says nothing
  about #P-hardness. The genuine residue needs a candidate that is
  not FP-easy: here `satCircuit`, the counting function of a monotone
  3-CNF family on the cube (`satPred`: every triple of distinct
  coordinates summing to `n` must contain a true coordinate — a
  clause family of positive 3-literal clauses, the monotone-#3SAT /
  vertex-cover counting shape whose generic completeness is cited via
  Mint56's `CnfCountingReductionChain`). No in-file argument is
  offered that this concrete `satPred` sequence is #P-complete; that
  external transfer is exactly what the named `TierC15Sharp` conjunct,
  consumed together with the cited chain, records. What is NOT
  repeated is the TierC14 error: no `BitProgClass` non-membership is
  claimed as hardness here.

  WHAT IS DISCHARGED HERE:
  1. THE CANDIDATE + OUTPUT SIZE: `satCircuit n = bruteAccept
     (satPred n)` (cast to ℝ), `⌊satCircuit n⌋₊ ≤ 2^n`
     (`satCircuit_floor_le`, from TierC4 `bruteAccept_le_two_pow`),
     hence poly bit-length (`satCircuit_bitLenPoly`) and the pinned
     exponent-1 bound (`satCircuit_bitLen_le`). So, as for every
     circuit count, hardness of `satCircuit` cannot come from output
     size — it must come from non-computability in poly time.
  2. NEW EXHIBIT: `satCircuit 1 = 2` while `⌊admCircuit 1⌋₊ = 1`
     (`sat_ne_admCircuit`), so this is a different estimator from
     TierC14's, and the TierC14 parity statement does not literally
     transfer to it.
  3. THE FP NON-MEMBERSHIP WIRING (discharged, conditional on the
     named sharp conjunct): `Sharp → TiedExactHardness satCircuit K
     (runtimeOfClass G)` (TierC4 `tiedHardness_of_not_poly`, using
     the discharged `BitLenPoly`), hence
     `CircuitCountTiedHardness satCircuit K` and the TierC3 genuine
     instance `RemainingField_PolyTimeExactHardness`, and the
     restricted trichotomy composition (randomized + DET-ADD arms
     still named hypotheses). The cited `CnfCountingReductionChain`
     is consumed alongside (`consume_chain_sat`).
  4. REFLECTION (discharged for `1 ≤ K`): tied hardness of
     `satCircuit` under `runtimeOfClass G` reflects `TierC15Sharp G`
     (`sharp_iff_tiedHardness_sat`), so the named field is exactly
     the tied hardness — nothing else remains in the wiring.
  5. IDENTIFICATION PACKAGE: `TierC15ID G := BinaryRuntimeAdequate G
     ∧ G admCircuit ∧ G expEst` — what genuine FP must contain
     (majority counting, in FP by binomial DP; `2^(n-1)`, in FP by
     bit-length). Projections are discharged (`id_imp_adm`,
     `id_imp_exp`, `id_imp_adequate`), and the joint gives the
     genuine separation shape `G admCircuit ∧ ¬ G satCircuit`
     (`joint_separation_sat`).
  6. CALIBRATION: `TierC15Sharp` holds at the empty class
     (`sharp_sat_empty`, TierC5) and tied hardness is inhabited there
     for every estimator (`tiedHardness_empty_sat`), but the empty
     class fails `TierC15ID` (`not_id_empty`) — so the sharp conjunct
     alone, without the identification, is meaningless, exactly as
     in TierC5. This is a discharged calibration, not a hardness claim.

  THE ONE NAMED SUB-FIELD: `TierC15Sharp G := ¬ G satCircuit` —
  genuine #P-hardness of the candidate family relative to genuine FP
  (equivalently, modulo the discharged reflection, tied hardness of
  `satCircuit`). External mathematics (generic #SAT/permanent
  #P-completeness + poly-time reduction transfer, cited via
  `CnfCountingReductionChain`), never inhabited here. No P=NP /
  P!=NP claim. No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC14
import FrontierTierC13
import FrontierTierC12
import FrontierTierC5
import FrontierTierC4
import FrontierTierC3
import FrontierTierC2

namespace FrontierTierC

namespace TierC15

open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Candidate

/-- The candidate predicate: `x : Cube n` satisfies the `n`-th member
    of the monotone 3-CNF family — for every triple of distinct
    coordinates `i < j < k` with `i + j + k = n`, at least one of the
    three coordinates is true. Each such triple is a positive
    3-literal clause, so this is a genuine CNF family (the
    monotone-#3SAT / vertex-cover counting shape). -/
def satPred (n : Nat) (x : Cube n) : Bool :=
  decide (∀ i j k : Fin n, i.val < j.val → j.val < k.val →
    i.val + j.val + k.val = n → (x i = true ∨ x j = true ∨ x k = true))

/-- THE CANDIDATE FAMILY (counting function, as a Nat→ℝ estimator):
    `satCircuit n` = the number of satisfying assignments of the
    `n`-th CNF in the family. Generic #P-completeness of this shape
    is cited (via `CnfCountingReductionChain`); it is not proved
    in-file. -/
noncomputable def satCircuit : Nat → ℝ :=
  fun n => ((bruteAccept (satPred n) : ℕ) : ℝ)

/-- `satCircuit n` is the brute satisfaction count, cast to ℝ. -/
theorem satCircuit_floor (n : Nat) : ⌊satCircuit n⌋₊ = bruteAccept (satPred n) :=
  Nat.floor_natCast _

/-- The candidate's output magnitude is at most `2^n` (whole cube). -/
theorem satCircuit_floor_le (n : Nat) :
    ⌊satCircuit n⌋₊ ≤ 2 ^ n := by
  rw [satCircuit_floor]
  exact TierC4.bruteAccept_le_two_pow n _

/-- MOST OF THE CONJUNCT IS DISCHARGED: the binary output length of
    the candidate is poly (≤ n+1). Counting satisfying assignments
    never has exponential output length — so `¬ (G satCircuit ∧
    BitLenPoly satCircuit)` will come entirely from `¬ G satCircuit`,
    the genuine #P fact. -/
theorem satCircuit_bitLenPoly : TierC4.BitLenPoly satCircuit := by
  refine ⟨1, 1, fun n => ?_⟩
  have hle : Nat.log 2 ⌊satCircuit n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊satCircuit n⌋₊ ≤ Nat.log 2 (2 ^ n) :=
      Nat.log_mono_right (satCircuit_floor_le n)
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold TierC4.bitLenOf
  have h3 : n + 1 ≤ 1 * (n + 1) ^ 1 := by
    rw [one_mul, pow_one]
  omega

/-- Pointwise bit-length bound at exponent 1 (pins the witness
    exponent for the `1 ≤ K` reflection below, as in TierC5). -/
theorem satCircuit_bitLen_le (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 := by
  have hle : Nat.log 2 ⌊satCircuit n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊satCircuit n⌋₊ ≤ Nat.log 2 (2 ^ n) :=
      Nat.log_mono_right (satCircuit_floor_le n)
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold TierC4.bitLenOf
  have h3 : n + 1 ≤ 1 * (n + 1) ^ 1 := by
    rw [one_mul, pow_one]
  omega

end Candidate

section NewExhibit

/-- At `n = 1` there are no triples of distinct coordinates, so the
    CNF is vacuous and every assignment satisfies it. -/
theorem satPred_one (x : Cube 1) : satPred 1 x = true := by
  simp only [satPred, decide_eq_true_eq]
  intro i j k hij hjk _
  have hk := k.isLt
  omega

/-- `satCircuit 1 = 2`: both assignments of `Cube 1` satisfy. -/
theorem satCircuit_one : satCircuit 1 = 2 := by
  have hcount : bruteAccept (satPred 1) = 2 := by
    have h1 : ∀ x : Cube 1, (if satPred 1 x then 1 else 0) = 1 := by
      intro x
      rw [satPred_one x]
      norm_num
    unfold bruteAccept
    have hsum : (∑ x : Cube 1, if satPred 1 x then 1 else 0)
        = ∑ _x : Cube 1, 1 := Finset.sum_congr rfl (fun x _ => h1 x)
    rw [hsum]
    simp [Cube]
  show ((bruteAccept (satPred 1) : ℕ) : ℝ) = 2
  rw [hcount]
  norm_num

/-- NEW EXHIBIT: the candidate is a different estimator from
    TierC14's majority count — at `n = 1` the floors are `2` vs `1`,
    so TierC14's parity statement does not literally transfer. -/
theorem sat_ne_admCircuit : satCircuit ≠ TierC4.admCircuit := by
  intro h
  have hsat : ⌊satCircuit 1⌋₊ = 2 := by
    rw [satCircuit_floor]
    have hcount : bruteAccept (satPred 1) = 2 := by
      have h1 : ∀ x : Cube 1, (if satPred 1 x then 1 else 0) = 1 := by
        intro x
        rw [satPred_one x]
        norm_num
      unfold bruteAccept
      have hsum : (∑ x : Cube 1, if satPred 1 x then 1 else 0)
          = ∑ _x : Cube 1, 1 := Finset.sum_congr rfl (fun x _ => h1 x)
      rw [hsum]
      simp [Cube]
    rw [hcount]
  have hadm : ⌊TierC4.admCircuit 1⌋₊ = 1 := by
    rw [TierC4.admCircuit_floor]
    have h := FrontierTierC.TierC11.bruteAccept_majPred_odd 0
    simpa using h
  rw [h] at hsat
  omega

end NewExhibit

section SharpField

/-- THE ONE NAMED SUB-FIELD (never inhabited here): genuine
    #P-hardness of the candidate family relative to the external
    genuine-FP class `G` — `G` does not compute `satCircuit`.
    External mathematics (generic #P-completeness + reduction
    transfer via the cited `CnfCountingReductionChain`). -/
def TierC15Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here,
    since `G` is the external TM class): `G` is binary-runtime
    adequate, and `G` contains the two FP-easy calibration
    estimators — majority counting (binomial DP) and `2^(n-1)`
    (bit-length `n`). -/
def TierC15ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC4.BinaryRuntimeAdequate G ∧ G TierC4.admCircuit ∧ G TierC12.expEst

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. -/
def TierC15Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC15ID G ∧ TierC15Sharp G

/-- The identification forces adequacy. -/
theorem id_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC15ID G) :
    TierC4.BinaryRuntimeAdequate G := hID.1

/-- … the FP-easy majority count. -/
theorem id_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC15ID G) :
    G TierC4.admCircuit := hID.2.1

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC15ID G) :
    G TierC12.expEst := hID.2.2

end SharpField

section Wiring

/-- CONSUMPTION (discharged): the named sharp conjunct gives tied
    hardness of the candidate — the FP non-membership wiring at the
    changed exhibit. -/
theorem sharp_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC15Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC4.tiedHardness_of_not_poly satCircuit K G
    (fun h => hSharp h.1)

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC15Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  ⟨TierC4.runtimeOfClass G, TierC4.runtimeOfClass_honest G,
   sharp_imp_tiedHardness_sat K G hSharp⟩

/-- The genuine instance at the changed exhibit. -/
theorem sharp_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC15Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  ⟨TierC4.runtimeOfClass_honest G, sharp_imp_tiedHardness_sat K G hSharp⟩

/-- Chain consumption site: `Sharp` + the cited CNF-counting
    reduction chain are carried together; neither is inhabited. -/
theorem consume_chain_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC15Sharp G)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨sharp_imp_circuitCountTiedHardness_sat K G hSharp, hChain⟩

/-- Trichotomy composition at the changed exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC15Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC3.trichotomy_tied satCircuit K ε (TierC4.runtimeOfClass G)
    (sharp_imp_genuine_instance_sat K G hSharp) hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC5 shape at the changed
    exhibit): tied hardness of `satCircuit` under the runtime model
    reflects the named field. -/
theorem tiedHardness_imp_sharp_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC15Sharp G := by
  intro hG
  apply hHard
  refine ⟨satCircuit, 1, ?_, fun _ => rfl⟩
  intro n
  rw [TierC4.runtimeOfClass_of_P G satCircuit hG n]
  have hpow : (n + 1) ^ 1 ≤ (n + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.le_add_left 1 n) hK
  have hb := satCircuit_bitLen_le n
  omega

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC15Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  ⟨sharp_imp_tiedHardness_sat K G, tiedHardness_imp_sharp_sat K hK G⟩

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat (G : (Nat → ℝ) → Prop) (hJoint : TierC15Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  ⟨id_imp_adm G hJoint.1, hJoint.2⟩

/-- The joint yields the trichotomy composition at the changed
    exhibit. -/
theorem joint_trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC15Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  trichotomy_sat K ε G hJoint.2 hRand hDet

end Wiring

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds
    at the empty class (discharged, TierC5). -/
theorem sharp_sat_empty : TierC15Sharp TierC5.PEmpty :=
  fun h => h

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (discharged, TierC5 `tiedHardness_empty`). -/
theorem tiedHardness_empty_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC5.tiedHardness_empty satCircuit K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id_empty : ¬ TierC15ID TierC5.PEmpty := by
  intro h
  exact h.2.1

/-- CALIBRATION: the joint fails at the empty class (its ID conjunct
    fails), so `TierC15Joint` — not the sharp conjunct alone — is the
    genuine residue. In particular no `BitProgClass` non-membership
    is claimed as hardness in this loop: TierC14's non-membership was
    an expressiveness gap at a different (FP-easy) exhibit, and here
    the candidate's FP non-membership is recorded only as the named
    `TierC15Sharp` field relative to the external genuine class `G`.
    -/
theorem not_joint_empty : ¬ TierC15Joint TierC5.PEmpty :=
  fun h => not_id_empty h.1

/-- Verdict record for TierC15: candidate + output-size discharges +
    new-exhibit separation + conditional wiring (sharp → tied
    hardness → circuit-count hardness → trichotomy, with chain
    consumption) + reflection + joint separation shape. -/
theorem tierc15_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC15Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC15Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨satCircuit_bitLenPoly, sat_ne_admCircuit, id_imp_adm G hJoint.1,
   sharp_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat K ε G hJoint hRand hDet,
   sharp_iff_tiedHardness_sat K hK G, hChain⟩

#print axioms satPred_one
#print axioms satCircuit_one
#print axioms sat_ne_admCircuit
#print axioms satCircuit_bitLenPoly
#print axioms satCircuit_bitLen_le
#print axioms id_imp_adequate
#print axioms id_imp_adm
#print axioms id_imp_exp
#print axioms sharp_imp_tiedHardness_sat
#print axioms sharp_imp_circuitCountTiedHardness_sat
#print axioms sharp_imp_genuine_instance_sat
#print axioms consume_chain_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp_sat
#print axioms sharp_iff_tiedHardness_sat
#print axioms joint_separation_sat
#print axioms joint_trichotomy_sat
#print axioms sharp_sat_empty
#print axioms tiedHardness_empty_sat
#print axioms not_id_empty
#print axioms not_joint_empty
#print axioms tierc15_verdict

end Calibration

end TierC15

end FrontierTierC
