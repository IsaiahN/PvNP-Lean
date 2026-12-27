/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC19 — attempt `TierC18Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC18Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC18; Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC19Sharp G := ¬ G satCircuit` (proved iff to `TierC18Sharp G`),
  plus the identification/joint packages `TierC19ID G` / `TierC19Joint G`
  (proved iff to their TierC18 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including the Mint56
  cited chain replayed from TierC18.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15/TierC16/TierC17/TierC18):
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
  parameterized by `TierC19Sharp G`.

  WHAT IS DISCHARGED HERE (uniform relabel of TierC18):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC18 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC19Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC19Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC18 `sharp18_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp19_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest19`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC19ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC19Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC18
     `joint_separation_sat18` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC18, replayed) —
     but without the identification it is meaningless; it fails
     `TierC19ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC19Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC18

namespace FrontierTierC

namespace TierC19

open FrontierTierC.TierC18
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
    lie in FP); relabeled from TierC18/TierC17/TierC16/TierC15. -/
def TierC19Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC18ID`. -/
def TierC19ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC18ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. -/
def TierC19Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC19ID G ∧ TierC19Sharp G

/-- RELABEL IS EXACT: the TierC19 field is the TierC18 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp19_iff_sharp18 (G : (Nat → ℝ) → Prop) :
    TierC19Sharp G ↔ TierC18Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC18 package. -/
theorem id19_iff_id18 (G : (Nat → ℝ) → Prop) :
    TierC19ID G ↔ TierC18ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint19_iff_joint18 (G : (Nat → ℝ) → Prop) :
    TierC19Joint G ↔ TierC18Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC18):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC19Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC18.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC19 field)
    gives tied hardness of the candidate. -/
theorem sharp19_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC19Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC18.sharp18_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp19 → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp19_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC19Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC18.sharp18_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp19_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC19Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC18.sharp18_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC19Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC18.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC19Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC18.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC18): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp19_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC19Sharp G :=
  TierC18.tiedHardness_imp_sharp18_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp19_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC19Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC18.sharp18_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest19 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC18.runtimeHonest18 G

/-- HONESTY from the identification: `TierC19ID G` forces binary-runtime
    adequacy (TierC18 `id18_imp_adequate`). -/
theorem id19_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC19ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC18.id18_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id19_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC19ID G) :
    G TierC4.admCircuit :=
  TierC18.id18_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id19_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC19ID G) :
    G TierC12.expEst :=
  TierC18.id18_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest19 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC18.bitProgClass_honest18

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC19Sharp G`. -/
theorem satCircuit_bitLenPoly19 : TierC4.BitLenPoly satCircuit :=
  TierC18.satCircuit_bitLenPoly18

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le19 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC18.satCircuit_bitLen_le18 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat19 (G : (Nat → ℝ) → Prop) (hJoint : TierC19Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC18.joint_separation_sat18 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat19 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC19Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC18.joint_trichotomy_sat18 K ε G hJoint hRand hDet

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC18, replayed). -/
theorem sharp19_empty : TierC19Sharp TierC5.PEmpty :=
  TierC18.sharp18_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC18, replayed). -/
theorem tiedHardness_empty19_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC18.tiedHardness_empty18_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id19_empty : ¬ TierC19ID TierC5.PEmpty :=
  TierC18.not_id18_empty

theorem not_joint19_empty : ¬ TierC19Joint TierC5.PEmpty :=
  TierC18.not_joint18_empty

/-- Verdict record for TierC19: candidate + output-size discharges +
    new-exhibit separation + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + joint separation
    shape. -/
theorem tierc19_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC19Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC19Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨satCircuit_bitLenPoly19, TierC15.sat_ne_admCircuit, id19_imp_adm G hJoint.1,
   sharp19_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat19 K ε G hJoint hRand hDet,
   sharp19_iff_tiedHardness_sat K hK G, cnfChain_inhabited⟩

#print axioms cnfChain_inhabited
#print axioms sharp19_iff_sharp18
#print axioms id19_iff_id18
#print axioms joint19_iff_joint18
#print axioms sharp19_imp_tiedHardness_sat
#print axioms sharp19_imp_circuitCountTiedHardness_sat
#print axioms sharp19_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp19_sat
#print axioms sharp19_iff_tiedHardness_sat
#print axioms runtimeHonest19
#print axioms id19_imp_adequate
#print axioms id19_imp_adm
#print axioms id19_imp_exp
#print axioms bitProgClass_honest19
#print axioms satCircuit_bitLenPoly19
#print axioms satCircuit_bitLen_le19
#print axioms joint_separation_sat19
#print axioms joint_trichotomy_sat19
#print axioms sharp19_empty
#print axioms tiedHardness_empty19_sat
#print axioms not_id19_empty
#print axioms not_joint19_empty
#print axioms tierc19_verdict

end Calibration

end TierC19

end FrontierTierC
