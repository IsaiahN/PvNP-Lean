/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC18 — attempt `TierC17Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC17Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC17).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC18Sharp G := ¬ G satCircuit` (proved iff to `TierC17Sharp G`),
  plus the identification/joint packages `TierC18ID G` / `TierC18Joint G`
  (proved iff to their TierC17 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including the Mint56
  cited chain replayed from TierC17.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15/TierC16/TierC17):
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
  parameterized by `TierC18Sharp G`.

  WHAT IS DISCHARGED HERE (uniform relabel of TierC17):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC17 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC18Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC18Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC17 `sharp17_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp18_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest18`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC18ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC18Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC17
     `joint_separation_sat17` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC17, replayed) —
     but without the identification it is meaningless; it fails
     `TierC18ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC18Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC17
import FrontierTierC15
import FrontierTierC13
import FrontierTierC4
import FrontierTierC3
import FrontierTierC2

namespace FrontierTierC

namespace TierC18

open FrontierTierC.TierC17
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
    lie in FP); relabeled from TierC17/TierC16/TierC15. -/
def TierC18Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC17ID`. -/
def TierC18ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC17ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. -/
def TierC18Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC18ID G ∧ TierC18Sharp G

/-- RELABEL IS EXACT: the TierC18 field is the TierC17 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp18_iff_sharp17 (G : (Nat → ℝ) → Prop) :
    TierC18Sharp G ↔ TierC17Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC17 package. -/
theorem id18_iff_id17 (G : (Nat → ℝ) → Prop) :
    TierC18ID G ↔ TierC17ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint18_iff_joint17 (G : (Nat → ℝ) → Prop) :
    TierC18Joint G ↔ TierC17Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC17):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC18Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC17.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC18 field)
    gives tied hardness of the candidate. -/
theorem sharp18_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC18Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC17.sharp17_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp18 → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp18_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC18Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC17.sharp17_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp18_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC18Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC17.sharp17_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC18Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨sharp18_imp_circuitCountTiedHardness_sat K G hSharp, cnfChain_inhabited⟩

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC18Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC17.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC17): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp18_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC18Sharp G :=
  TierC17.tiedHardness_imp_sharp17_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp18_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC18Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC17.sharp17_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest18 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC17.runtimeHonest17 G

/-- HONESTY from the identification: `TierC18ID G` forces binary-runtime
    adequacy (TierC17 `id17_imp_adequate`). -/
theorem id18_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC18ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC17.id17_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id18_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC18ID G) :
    G TierC4.admCircuit :=
  TierC17.id17_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id18_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC18ID G) :
    G TierC12.expEst :=
  TierC17.id17_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest18 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC17.bitProgClass_honest17

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC18Sharp G`. -/
theorem satCircuit_bitLenPoly18 : TierC4.BitLenPoly satCircuit :=
  TierC17.satCircuit_bitLenPoly17

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le18 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC17.satCircuit_bitLen_le17 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat18 (G : (Nat → ℝ) → Prop) (hJoint : TierC18Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC17.joint_separation_sat17 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat18 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC18Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC17.joint_trichotomy_sat17 K ε G hJoint hRand hDet

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC17, replayed). -/
theorem sharp18_empty : TierC18Sharp TierC5.PEmpty :=
  TierC17.sharp17_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC17, replayed). -/
theorem tiedHardness_empty18_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC17.tiedHardness_empty17_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id18_empty : ¬ TierC18ID TierC5.PEmpty :=
  TierC17.not_id17_empty

theorem not_joint18_empty : ¬ TierC18Joint TierC5.PEmpty :=
  TierC17.not_joint17_empty

/-- Verdict record for TierC18: candidate + output-size discharges +
    new-exhibit separation + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + joint separation
    shape. -/
theorem tierc18_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC18Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC18Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨satCircuit_bitLenPoly18, TierC15.sat_ne_admCircuit, id18_imp_adm G hJoint.1,
   sharp18_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat18 K ε G hJoint hRand hDet,
   sharp18_iff_tiedHardness_sat K hK G, cnfChain_inhabited⟩

#print axioms cnfChain_inhabited
#print axioms sharp18_iff_sharp17
#print axioms id18_iff_id17
#print axioms joint18_iff_joint17
#print axioms sharp18_imp_tiedHardness_sat
#print axioms sharp18_imp_circuitCountTiedHardness_sat
#print axioms sharp18_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp18_sat
#print axioms sharp18_iff_tiedHardness_sat
#print axioms runtimeHonest18
#print axioms id18_imp_adequate
#print axioms id18_imp_adm
#print axioms id18_imp_exp
#print axioms bitProgClass_honest18
#print axioms satCircuit_bitLenPoly18
#print axioms satCircuit_bitLen_le18
#print axioms joint_separation_sat18
#print axioms joint_trichotomy_sat18
#print axioms sharp18_empty
#print axioms tiedHardness_empty18_sat
#print axioms not_id18_empty
#print axioms not_joint18_empty
#print axioms tierc18_verdict

end Calibration

end TierC18

end FrontierTierC
