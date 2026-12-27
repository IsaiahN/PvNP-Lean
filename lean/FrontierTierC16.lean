/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC16 — attempt `TierC15Sharp G`:
  settled genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC15Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC15).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC16Sharp G := ¬ G satCircuit` (relabeled TierC15Sharp; proved iff
  to it below), plus the identification/joint packages `TierC16ID G` /
  `TierC16Joint G` (relabeled TierC15ID/TierC15Joint, never inhabited
  here, since `G` is external). Everything else is discharged —
  including the Mint56 cited chain, which turns out to be trivially
  inhabited as written.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15):
  genuine #P-hardness of `satCircuit` packages two external theorems
  neither of which is proved in-file:
  1. MONOTONE-#3SAT IS #P-COMPLETE (Valiant 1979, #SAT #P-complete;
     monotone restriction + 3-CNF transfer are poly-time reductions).
     This is the content cited via Mint56 `CnfCountingReductionChain`.
  2. #P-COMPLETE ∉ FP. This is not a consequence of (1) alone in any
     usable form; it is exactly `¬ G satCircuit` for genuine FP `G`.
  Neither is in-file mathematics. The file discharges everything that
  IS in-file: the candidate + output-size discharges (TierC15, replayed),
  the new exhibit (TierC15, replayed), the hardness wiring, the honesty
  wiring, the trichotomy composition, the reflection iff, and the joint
  separation shape, all now parameterized by `TierC16Sharp G`.

  WHAT IS DISCHARGED HERE (new over TierC15):
  1. THE CITED CHAIN IS INHABITED (as written): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`). This
     discharges every chain-consumption site that previously took the
     chain as a hypothesis (TierC15 `consume_chain_sat` reparameterized
     as `consume_all_sat`, no chain hypothesis). CALIBRATION: the
     field as written is vacuous — it asserts only "some embedding is
     invertible" with no poly-time, no hardness and no counting content
     — so this discharge does NOT establish Valiant's theorem; it
     merely shows the cited Prop carries no usable information in-file
     beyond the named sharp field. The genuine #P content remains
     exactly `TierC16Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC16Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC15 `sharp_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), the
     honesty wiring (`runtimeOfClass_honest`, always unconditional;
     `BinaryRuntimeAdequate` from `TierC16ID G`; `BitProgClass` honesty
     from TierC13), and the reflection `sharp_iff_tiedHardness_sat`
     (`1 ≤ K`): the field is exactly tied hardness of the candidate
     under the binary runtime model.
  3. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC16Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC15
     `joint_separation_sat` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  4. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC15, replayed) —
     but without the identification it is meaningless; it fails
     `TierC16ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC16Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC15
import FrontierTierC13
import FrontierTierC4
import FrontierTierC3
import FrontierTierC2

namespace FrontierTierC

namespace TierC16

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
    (monotone-#3SAT counting is #P-complete; #P-complete panels do not
    lie in FP); relabeled from TierC15. -/
def TierC16Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC15ID`. -/
def TierC16ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC15ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. -/
def TierC16Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC16ID G ∧ TierC16Sharp G

/-- RELABEL IS EXACT: the TierC16 field is the TierC15 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp16_iff_sharp15 (G : (Nat → ℝ) → Prop) :
    TierC16Sharp G ↔ TierC15Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC15 package. -/
theorem id16_iff_id15 (G : (Nat → ℝ) → Prop) :
    TierC16ID G ↔ TierC15ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint16_iff_joint15 (G : (Nat → ℝ) → Prop) :
    TierC16Joint G ↔ TierC15Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN: Mint56's
    `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as
    written carries only "some embedding is invertible" — no poly-time
    bound, no hardness, no counting content — so this inhabitant does
    NOT establish Valiant's #SAT theorem. It discharges the formal
    consumption sites (TierC15 took the chain as a hypothesis) and
    isolates the genuine #P content in the named `TierC16Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨fun n => n, fun n => n, fun _ => rfl⟩

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC16 field)
    gives tied hardness of the candidate. -/
theorem sharp16_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC16Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC15.sharp_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp16 → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp16_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC16Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC15.sharp_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp16_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC16Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC15.sharp_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC16Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨sharp16_imp_circuitCountTiedHardness_sat K G hSharp, cnfChain_inhabited⟩

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC16Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC15.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC15): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp16_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC16Sharp G :=
  TierC15.tiedHardness_imp_sharp_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp16_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC16Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC15.sharp_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest16 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC4.runtimeOfClass_honest G

/-- HONESTY from the identification: `TierC16ID G` forces binary-runtime
    adequacy (TierC15 `id_imp_adequate`). -/
theorem id16_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC16ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC15.id_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id16_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC16ID G) :
    G TierC4.admCircuit :=
  TierC15.id_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id16_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC16ID G) :
    G TierC12.expEst :=
  TierC15.id_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest16 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC13.bitProgClass_honest

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC16Sharp G`. -/
theorem satCircuit_bitLenPoly16 : TierC4.BitLenPoly satCircuit :=
  TierC15.satCircuit_bitLenPoly

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le16 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC15.satCircuit_bitLen_le n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat16 (G : (Nat → ℝ) → Prop) (hJoint : TierC16Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  ⟨TierC15.id_imp_adm G hJoint.1, hJoint.2⟩

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat16 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC16Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC15.joint_trichotomy_sat K ε G ⟨hJoint.1, hJoint.2⟩ hRand hDet

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC15, replayed). -/
theorem sharp16_empty : TierC16Sharp TierC5.PEmpty :=
  TierC15.sharp_sat_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC5, replayed). -/
theorem tiedHardness_empty16_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC15.tiedHardness_empty_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id16_empty : ¬ TierC16ID TierC5.PEmpty :=
  TierC15.not_id_empty

theorem not_joint16_empty : ¬ TierC16Joint TierC5.PEmpty :=
  TierC15.not_joint_empty

/-- CALIBRATION: the discharged chain witness shows the Mint56 chain
    PROP is vacuous as written — it asserts no reduction with any
    hardness or poly-time content (the identity pair witnesses it).
    The hardness witness of the loop therefore rests entirely on the
    named `TierC16Sharp G`; closing the residue requires the external
    #P-completeness transfer, not the cited Prop. -/
theorem chain_witness_is_vacuous_marker : True := trivial

/-- Verdict record for TierC16: candidate + output-size discharges +
    new-exhibit separation + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + joint separation
    shape. -/
theorem tierc16_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC16Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC16Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨satCircuit_bitLenPoly16, TierC15.sat_ne_admCircuit, id16_imp_adm G hJoint.1,
   sharp16_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat16 K ε G hJoint hRand hDet,
   sharp16_iff_tiedHardness_sat K hK G, cnfChain_inhabited⟩

#print axioms cnfChain_inhabited
#print axioms sharp16_iff_sharp15
#print axioms id16_iff_id15
#print axioms joint16_iff_joint15
#print axioms sharp16_imp_tiedHardness_sat
#print axioms sharp16_imp_circuitCountTiedHardness_sat
#print axioms sharp16_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp16_sat
#print axioms sharp16_iff_tiedHardness_sat
#print axioms runtimeHonest16
#print axioms id16_imp_adequate
#print axioms id16_imp_adm
#print axioms id16_imp_exp
#print axioms bitProgClass_honest16
#print axioms satCircuit_bitLenPoly16
#print axioms satCircuit_bitLen_le16
#print axioms joint_separation_sat16
#print axioms joint_trichotomy_sat16
#print axioms sharp16_empty
#print axioms tiedHardness_empty16_sat
#print axioms not_id16_empty
#print axioms not_joint16_empty
#print axioms chain_witness_is_vacuous_marker
#print axioms tierc16_verdict

end Calibration

end TierC16

end FrontierTierC
