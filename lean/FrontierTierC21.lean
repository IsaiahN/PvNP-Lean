/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC21 — attempt `TierC20Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC20Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC20; Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC21Sharp G := ¬ G satCircuit` (proved iff to `TierC20Sharp G`),
  plus the identification/joint packages `TierC21ID G` / `TierC21Joint G`
  (proved iff to their TierC20 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including the Mint56
  cited chain replayed from TierC20.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15–TierC20):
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
  parameterized by `TierC21Sharp G`.

  WHAT IS NEW IN THIS LOOP (beyond the uniform relabel of TierC20):
  the hardness witness is factorized into the two external sub-theorems
  as named fields (`TierC21SharpDecomp G := TierC21Sharp G ∧
  CnfCountingReductionChain`, and its joint form), and the factorization
  is proved exact (`sharp21_iff_decomp`, `joint21_iff_decompJoint`):
  the chain conjunct is discharged as written by the replayed identity
  witness (vacuous Prop — see calibration below), so the decomp is iff
  to the sharp field itself. The genuinely remaining step is therefore
  still exactly the joint `TierC21Joint G`.

  WHAT IS DISCHARGED HERE (uniform relabel of TierC20):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC20 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC21Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC21Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC20 `sharp20_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp21_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest21`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC21ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC21Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC20
     `joint_separation_sat20` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC20, replayed) —
     but without the identification it is meaningless; it fails
     `TierC21ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC21Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC20

namespace FrontierTierC

namespace TierC21

open FrontierTierC.TierC20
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
    lie in FP); relabeled from TierC20/TierC19/TierC18/TierC17/TierC15. -/
def TierC21Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC20ID`. -/
def TierC21ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC20ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step. -/
def TierC21Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC21ID G ∧ TierC21Sharp G

/-- RELABEL IS EXACT: the TierC21 field is the TierC20 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp21_iff_sharp20 (G : (Nat → ℝ) → Prop) :
    TierC21Sharp G ↔ TierC20Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC20 package. -/
theorem id21_iff_id20 (G : (Nat → ℝ) → Prop) :
    TierC21ID G ↔ TierC20ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint21_iff_joint20 (G : (Nat → ℝ) → Prop) :
    TierC21Joint G ↔ TierC20Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE FACTORIZATION (new at TierC21): the hardness witness packages
    the two external sub-theorems separately — the reduction-chain
    citation (Valiant completeness content, as cited) and the FP
    non-membership (genuine #P-hardness). The chain conjunct is the
    vacuous-as-written Prop; it is discharged as written below, so the
    decomp is iff to the sharp field itself. -/
def TierC21SharpDecomp (G : (Nat → ℝ) → Prop) : Prop :=
  TierC21Sharp G ∧ FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- The joint form of the factorization: identification plus the two
    hardness conjuncts. -/
def TierC21DecompJoint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC21ID G ∧ TierC21SharpDecomp G

/-- Sharp implies its factorization (using the discharged chain witness). -/
theorem sharp21_imp_decomp (G : (Nat → ℝ) → Prop) (hSharp : TierC21Sharp G) :
    TierC21SharpDecomp G :=
  ⟨hSharp, TierC20.cnfChain_inhabited⟩

/-- The factorization reflects the sharp field. -/
theorem decomp_imp_sharp21 (G : (Nat → ℝ) → Prop)
    (hDecomp : TierC21SharpDecomp G) : TierC21Sharp G :=
  hDecomp.1

/-- THE FACTORIZATION IS EXACT: the named field is exactly the packaged
    (completeness citation + FP non-membership) form. -/
theorem sharp21_iff_decomp (G : (Nat → ℝ) → Prop) :
    TierC21Sharp G ↔ TierC21SharpDecomp G :=
  ⟨sharp21_imp_decomp G, decomp_imp_sharp21 G⟩

/-- The joint implies the joint factorization. -/
theorem joint21_imp_decompJoint (G : (Nat → ℝ) → Prop)
    (hJoint : TierC21Joint G) : TierC21DecompJoint G :=
  ⟨hJoint.1, hJoint.2, TierC20.cnfChain_inhabited⟩

/-- And back: the second hardness conjunct is just the sharp field. -/
theorem decompJoint_imp_joint21 (G : (Nat → ℝ) → Prop)
    (hJoint : TierC21DecompJoint G) : TierC21Joint G :=
  ⟨hJoint.1, hJoint.2.1⟩

/-- The joint iff its factorization (the type of chain discharges is
    discharged as written, so the minimal remaining step is unchanged). -/
theorem joint21_iff_decompJoint (G : (Nat → ℝ) → Prop) :
    TierC21Joint G ↔ TierC21DecompJoint G :=
  ⟨joint21_imp_decompJoint G, decompJoint_imp_joint21 G⟩

end Decomp

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC20):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC21Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC20.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC21 field)
    gives tied hardness of the candidate. -/
theorem sharp21_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC21Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC20.sharp20_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp21 → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp21_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC21Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC20.sharp20_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp21_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC21Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC20.sharp20_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC21Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC20.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC21Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC20.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC20): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp21_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC21Sharp G :=
  TierC20.tiedHardness_imp_sharp20_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp21_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC21Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC20.sharp20_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest21 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC20.runtimeHonest20 G

/-- HONESTY from the identification: `TierC21ID G` forces binary-runtime
    adequacy (TierC20 `id20_imp_adequate`). -/
theorem id21_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC21ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC20.id20_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id21_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC21ID G) :
    G TierC4.admCircuit :=
  TierC20.id20_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id21_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC21ID G) :
    G TierC12.expEst :=
  TierC20.id20_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest21 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC20.bitProgClass_honest20

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC21Sharp G`. -/
theorem satCircuit_bitLenPoly21 : TierC4.BitLenPoly satCircuit :=
  TierC20.satCircuit_bitLenPoly20

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le21 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC20.satCircuit_bitLen_le20 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat21 (G : (Nat → ℝ) → Prop) (hJoint : TierC21Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC20.joint_separation_sat20 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat21 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC21Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC20.joint_trichotomy_sat20 K ε G hJoint hRand hDet

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC20, replayed). -/
theorem sharp21_empty : TierC21Sharp TierC5.PEmpty :=
  TierC20.sharp20_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC20, replayed). -/
theorem tiedHardness_empty21_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC20.tiedHardness_empty20_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id21_empty : ¬ TierC21ID TierC5.PEmpty :=
  TierC20.not_id20_empty

theorem not_joint21_empty : ¬ TierC21Joint TierC5.PEmpty :=
  TierC20.not_joint20_empty

/-- Verdict record for TierC21: candidate + output-size discharges +
    new-exhibit separation + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + factorization + joint
    separation shape. -/
theorem tierc21_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC21Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC21Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC21Sharp G ↔ TierC21SharpDecomp G) ∧
      (TierC21Joint G ↔ TierC21DecompJoint G) :=
  ⟨satCircuit_bitLenPoly21, TierC15.sat_ne_admCircuit, id21_imp_adm G hJoint.1,
   sharp21_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat21 K ε G hJoint hRand hDet,
   sharp21_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   sharp21_iff_decomp G, joint21_iff_decompJoint G⟩

#print axioms cnfChain_inhabited
#print axioms sharp21_iff_sharp20
#print axioms id21_iff_id20
#print axioms joint21_iff_joint20
#print axioms sharp21_imp_decomp
#print axioms decomp_imp_sharp21
#print axioms sharp21_iff_decomp
#print axioms joint21_imp_decompJoint
#print axioms decompJoint_imp_joint21
#print axioms joint21_iff_decompJoint
#print axioms sharp21_imp_tiedHardness_sat
#print axioms sharp21_imp_circuitCountTiedHardness_sat
#print axioms sharp21_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp21_sat
#print axioms sharp21_iff_tiedHardness_sat
#print axioms runtimeHonest21
#print axioms id21_imp_adequate
#print axioms id21_imp_adm
#print axioms id21_imp_exp
#print axioms bitProgClass_honest21
#print axioms satCircuit_bitLenPoly21
#print axioms satCircuit_bitLen_le21
#print axioms joint_separation_sat21
#print axioms joint_trichotomy_sat21
#print axioms sharp21_empty
#print axioms tiedHardness_empty21_sat
#print axioms not_id21_empty
#print axioms not_joint21_empty
#print axioms tierc21_verdict

end Calibration

end TierC21

end FrontierTierC
