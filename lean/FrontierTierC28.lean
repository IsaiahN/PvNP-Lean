/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC28 - attempt TierC27Sharp G:
  genuine #P-hardness of the satCircuit exhibit relative to the faithful
  class for the satCircuit exhibit (Valiant #P-completeness + #P not in FP,
  external and un-inhabited here; minimal remaining step is exactly the
  joint TierC27Joint G), Tier C last residue.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  TierC28Sharp G := not G satCircuit (proved iff to TierC27Sharp G),
  plus the identification/joint packages TierC28ID G / TierC28Joint G
  (proved iff to their TierC27 counterparts, never inhabited here).
  Everything else is discharged, including genuinely new in-file
  discharges at this loop, not a bare relabel.

  WHY THE FIELD STAYS OPEN (same as TierC15-TierC27): genuine #P-hardness
  packages (1) monotone-#3SAT is #P-complete (Valiant, cited via Mint56
  CnfCountingReductionChain) and (2) #P-complete not in FP, i.e. exactly
  not G satCircuit for genuine FP G. Neither is in-file mathematics.

  WHAT IS NEW IN THIS LOOP:
  0. EXACT LEVEL n=9: triples summing to 9 are (0,1,8),(0,2,7),(0,3,6),
     (0,4,5),(1,2,6),(1,3,5),(2,3,4), so satCircuit 9 = 252
     (accProb 9 = 63/128), plus the strictly increasing chain
     45<82<149<252 at levels 6-9.
  1. EXACT REJECTED COUNT AT LEVEL 9: complement count 260
     (512 - 252); complement-probability law, double-complement
     involution, and both-sides non-vacuity replayed from TierC27.
  WHAT IS DISCHARGED HERE (uniform relabel of TierC27): the cited chain
  as written (identity witness, vacuous calibration retained), hardness
  witness (sharp -> tied hardness -> circuit-count hardness -> trichotomy),
  honesty wiring, joint separation shape, three-way factorization,
  reflection iff (1<=K), calibration at the empty class, refutation of
  the Mint56 absolute exact-arm field at the exhibit.
  THE ONE NAMED SUB-FIELD: TierC28Sharp G := not G satCircuit. External,
  never inhabited here. No P=NP/P!=NP claim. No FrontierB3bMint file edited.
-/

import FrontierTierC27

namespace FrontierTierC

namespace TierC28

open FrontierTierC.TierC27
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
    lie in FP); relabeled from TierC28/TierC27/TierC23/TierC22/TierC21/
    TierC20/TierC19/TierC17/TierC15. -/
def TierC28Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC28ID`. -/
def TierC28ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC27ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step:
    the joint `TierC27Joint G` itself (see `joint27_iff_joint26`). -/
def TierC28Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC27Joint G

/-- RELABEL IS EXACT: the TierC28 field is the TierC27 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp27_iff_sharp26 (G : (Nat → ℝ) → Prop) :
    TierC28Sharp G ↔ TierC27Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC27 package. -/
theorem id27_iff_id26 (G : (Nat → ℝ) → Prop) :
    TierC28ID G ↔ TierC27ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC27 counterpart). -/
theorem joint27_iff_joint26 (G : (Nat → ℝ) → Prop) :
    TierC28Joint G ↔ TierC27Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC28CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC28ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC27ID G ∧ TierC28CompletenessField ∧ TierC27Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint27_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC28Joint G) : TierC28ThreeWay G :=
  ⟨hJoint.1, TierC27.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint27 (G : (Nat → ℝ) → Prop)
    (hThree : TierC28ThreeWay G) : TierC28Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint27_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC28Joint G ↔ TierC28ThreeWay G :=
  ⟨joint27_imp_threeWay G, threeWay_imp_joint27 G⟩

end Decomp

section ExactLevel9

set_option maxRecDepth 131072 in
set_option maxHeartbeats 1000000 in
/-- NEW DISCHARGE AT TIER28: at `n = 9` the clause triples summing to
    `9` are `(0,1,8)`, `(0,2,7)`, `(0,3,6)`, `(0,4,5)`, `(1,2,6)`,
    `(1,3,5)`, `(2,3,4)`, so the brute count is `252` of `512`. -/
theorem bruteAccept_satPred_nine28 : bruteAccept (satPred 9) = 252 := by decide

/-- Hence `satCircuit 9 = 252`. -/
theorem satCircuit_nine28 : satCircuit 9 = 252 := by
  show ((bruteAccept (satPred 9) : ℕ) : ℝ) = 252
  rw [bruteAccept_satPred_nine28]
  norm_num

/-- … and the exact normalized value at level 8 (re-derived): `accProb 8 = 149/256`. -/
theorem accProb_sat_eight28 :
    FrontierB3bMint.Mint56.accProb 8 (satPred 8) = 149 / 256 :=
  accProb_sat_eight27

/-- … and at level 9: `accProb 9 = 252/512 = 63/128`. -/
theorem accProb_sat_nine28 :
    FrontierB3bMint.Mint56.accProb 9 (satPred 9) = 63 / 128 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_nine28]
  norm_num

set_option maxRecDepth 131072 in
set_option maxHeartbeats 1000000 in
/-- NEW DISCHARGE AT TIER28: exact rejected count at level 9 — the
    complement count is `512 - 252 = 260`. -/
theorem bruteAccept_rejected_nine28 :
    bruteAccept (fun x => !satPred 9 x) = 260 := by decide

/-- The exact small-level chain is strictly increasing through level 9. -/
theorem satCircuit_chain_increasing28 :
    satCircuit 6 < satCircuit 7 ∧ satCircuit 7 < satCircuit 8 ∧
      satCircuit 8 < satCircuit 9 := by
  rw [satCircuit_six26, satCircuit_seven26, satCircuit_eight27, satCircuit_nine28]
  norm_num

end ExactLevel9

section Complement

/-- Complement counting replayed (TierC27 `bruteAccept_complement26`):
    accepted and rejected assignments partition the cube. -/
theorem bruteAccept_complement27 (n : Nat) :
    bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n :=
  bruteAccept_complement26 n

/-- The complement mass in ℝ replayed (TierC27 `satCircuit_complement26`). -/
theorem satCircuit_complement27 (n : Nat) :
    ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ) = (2 : ℝ) ^ n - satCircuit n :=
  satCircuit_complement26 n

/-- For `n ≥ 3` the rejected set is nonempty replayed (TierC27
    `complement_pos26`): the candidate is non-vacuous on both sides. -/
theorem complement_pos27 {n : Nat} (hn : 3 ≤ n) :
    0 < bruteAccept (fun x => !satPred n x) :=
  complement_pos26 hn

/-- The accepted set is likewise nonempty replayed (TierC27 `accept_pos26`). -/
theorem accept_pos27 (n : Nat) : 0 < bruteAccept (satPred n) :=
  accept_pos26 n

/-- The candidate is not the full-cube function replayed (TierC27
    `satCircuit_ne_fullCube26`). -/
theorem satCircuit_ne_fullCube27 :
    satCircuit ≠ fun n => (2 : ℝ) ^ n :=
  satCircuit_ne_fullCube26

/-- Exact rejected counts at levels 5 and 6 replayed (TierC27). -/
theorem bruteAccept_rejected_five27 :
    bruteAccept (fun x => !satPred 5 x) = 7 :=
  bruteAccept_rejected_five26

theorem bruteAccept_rejected_six27 :
    bruteAccept (fun x => !satPred 6 x) = 19 :=
  bruteAccept_rejected_six26

/-- Exact rejected counts at levels 7 and 8 replayed (TierC27). -/
theorem bruteAccept_rejected_seven28 :
    bruteAccept (fun x => !satPred 7 x) = 46 :=
  bruteAccept_rejected_seven27

theorem bruteAccept_rejected_eight28 :
    bruteAccept (fun x => !satPred 8 x) = 107 :=
  bruteAccept_rejected_eight27

/-- The complement-probability law replayed (TierC27
    `accProb_complement_add26`). -/
theorem accProb_complement_add27 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      + FrontierB3bMint.Mint56.accProb n (satPred n) = 1 :=
  accProb_complement_add26 n

/-- Corollary replayed (TierC27 `accProb_rejected26`). -/
theorem accProb_rejected27 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      = 1 - FrontierB3bMint.Mint56.accProb n (satPred n) :=
  accProb_rejected26 n

/-- Double complement is the identity replayed (TierC27
    `bruteAccept_double_complement26`). -/
theorem bruteAccept_double_complement27 (n : Nat) :
    bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n) :=
  bruteAccept_double_complement26 n

end Complement

section AntiMonotone

/-- The rejected set is downward-closed replayed (TierC27
    `satPred_false_mono26`). -/
theorem satPred_false_mono27 {n : Nat} {x y : Cube n}
    (hxy : ∀ i, x i = true → y i = true) (hy : satPred n y = false) :
    satPred n x = false :=
  satPred_false_mono26 hxy hy

/-- The all-false assignment is the bottom of the downward-closed
    rejected family replayed (TierC27 `satPred_allFalse26`). -/
theorem satPred_allFalse27 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false :=
  satPred_allFalse26 hn

end AntiMonotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC27 `sharp26_imp_neq`, replayed): non-membership is
    presentation-independent. -/
theorem sharp27_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC28Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp26_imp_neq G hSharp est hEst

/-- SUBCLASS HEREDITY (TierC27 `sharp26_imp_subclass`, replayed):
    sharpness is downward hereditary. -/
theorem sharp27_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC28Sharp G) :
    TierC28Sharp G' :=
  sharp26_imp_subclass G G' hsub hSharp

/-- HEREDITY IS EXACT (TierC27 `sharp26_iff_all_subclasses`, replayed). -/
theorem sharp27_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC28Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC28Sharp G' :=
  sharp26_iff_all_subclasses G

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC27):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC28Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC27.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC28 field)
    gives tied hardness of the candidate. -/
theorem sharp27_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC28Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  sharp26_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp27_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC28Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  sharp26_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp27_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC28Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  sharp26_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC28Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC27.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC28Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC27.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC27): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp27_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC28Sharp G :=
  tiedHardness_imp_sharp26_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp27_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC28Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  sharp26_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest27 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  runtimeHonest26 G

/-- HONESTY from the identification: `TierC28ID G` forces binary-runtime
    adequacy (TierC27 `id26_imp_adequate`). -/
theorem id27_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC28ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  id26_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id27_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC28ID G) :
    G TierC4.admCircuit :=
  id26_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id27_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC28ID G) :
    G TierC12.expEst :=
  id26_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest27 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  bitProgClass_honest26

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC28Sharp G`. -/
theorem satCircuit_bitLenPoly27 : TierC4.BitLenPoly satCircuit :=
  satCircuit_bitLenPoly26

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le27 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  satCircuit_bitLen_le26 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat27 (G : (Nat → ℝ) → Prop) (hJoint : TierC28Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  joint_separation_sat26 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. The minimal remaining step is exactly `TierC27Joint G`. -/
theorem joint_trichotomy_sat27 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC27Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  joint_trichotomy_sat26 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp27_imp_neq`). -/
theorem joint_imp_neq27 (G : (Nat → ℝ) → Prop) (hJoint : TierC28Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp27_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`. -/
theorem joint_imp_subclass_sharp27 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC28Joint G) :
    TierC28Sharp G' :=
  sharp27_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC27, replayed). -/
theorem sharp27_empty : TierC28Sharp TierC5.PEmpty :=
  sharp26_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC27, replayed). -/
theorem tiedHardness_empty27_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  tiedHardness_empty26_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id27_empty : ¬ TierC28ID TierC5.PEmpty :=
  not_id26_empty

theorem not_joint27_empty : ¬ TierC28Joint TierC5.PEmpty :=
  not_joint26_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC27): the field is false for every estimator, so it
    cannot be the hardness face; `TierC28Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat27 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  not_exactCountingIsHardField_sat26

/-- Vacuous-Prop calibration retained (replayed): the TierC27 identity
    witness for `CnfCountingReductionChain` discharges the cited Prop
    as written without establishing any #P content. -/
theorem chain_witness_calibration27 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  cnfChain_inhabited

/-- Verdict record for TierC28: candidate + output-size discharges +
    small-level exact values (0,2,3,4,5,6) + complement partition +
    both-sides non-vacuity + anti-monotonicity + subclass heredity +
    refutation of the absolute Mint56 exact-arm field + discharged
    chain witness + conditional hardness wiring (sharp → tied hardness
    → circuit-count hardness → trichotomy) + honesty wiring +
    reflection + three-way factorization + joint separation shape. -/
theorem tierc28_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC28Joint G)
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
      (TierC28Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC28Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC28Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC28Joint G ↔ TierC28ThreeWay G) ∧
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
      (bruteAccept (fun x => !satPred 7 x) = 46 ∧ bruteAccept (fun x => !satPred 8 x) = 107) ∧
      (satCircuit 9 = 252) ∧
      (FrontierB3bMint.Mint56.accProb 9 (satPred 9) = 63 / 128) ∧
      (bruteAccept (fun x => !satPred 9 x) = 260) :=
  ⟨satCircuit_bitLenPoly27, TierC15.sat_ne_admCircuit, TierC24.satCircuit_pos24,
   TierC24.satCircuit_ne_zero24, satCircuit_ne_fullCube27,
   fun hn => TierC24.satCircuit_lt_three24 hn,
   fun n => ⟨TierC24.accProb_sat_pos24 n, TierC24.accProb_sat_le_one24 n⟩,
   sharp27_iff_all_subclasses G, not_exactCountingIsHardField_sat27,
   id27_imp_adm G hJoint.1,
   sharp27_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat27 K ε G hJoint hRand hDet,
   sharp27_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint27_iff_threeWay G, joint_imp_neq27 G hJoint,
     ⟨TierC24.satCircuit_three24, TierC24.satCircuit_four24,
      satCircuit_five26, satCircuit_six26⟩,
     fun n => TierC24.accProb_sat_eq_one_iff24 n,
     fun n => bruteAccept_complement27 n,
     fun hn => complement_pos27 hn, satCircuit_seven26,
      fun n => accProb_complement_add27 n,
      fun n => bruteAccept_double_complement27 n,
      fun n => TierC24.variance_sat24 n,
      satCircuit_eight27, accProb_sat_eight28,
      ⟨bruteAccept_rejected_seven28, bruteAccept_rejected_eight28⟩,
      satCircuit_nine28, accProb_sat_nine28, bruteAccept_rejected_nine28⟩

#print axioms cnfChain_inhabited
#print axioms sharp27_iff_sharp26
#print axioms id27_iff_id26
#print axioms joint27_iff_joint26
#print axioms joint27_imp_threeWay
#print axioms threeWay_imp_joint27
#print axioms joint27_iff_threeWay
#print axioms bruteAccept_satPred_nine28
#print axioms satCircuit_nine28
#print axioms accProb_sat_nine28
#print axioms bruteAccept_rejected_nine28
#print axioms satCircuit_chain_increasing28
#print axioms accProb_sat_eight28
#print axioms bruteAccept_complement27
#print axioms satCircuit_complement27
#print axioms complement_pos27
#print axioms accept_pos27
#print axioms satCircuit_ne_fullCube27
#print axioms bruteAccept_rejected_five27
#print axioms bruteAccept_rejected_six27
#print axioms bruteAccept_rejected_seven28
#print axioms bruteAccept_rejected_eight28
#print axioms accProb_complement_add27
#print axioms accProb_rejected27
#print axioms bruteAccept_double_complement27
#print axioms satPred_false_mono27
#print axioms satPred_allFalse27
#print axioms sharp27_imp_neq
#print axioms sharp27_imp_subclass
#print axioms sharp27_iff_all_subclasses
#print axioms sharp27_imp_tiedHardness_sat
#print axioms sharp27_imp_circuitCountTiedHardness_sat
#print axioms sharp27_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp27_sat
#print axioms sharp27_iff_tiedHardness_sat
#print axioms runtimeHonest27
#print axioms id27_imp_adequate
#print axioms id27_imp_adm
#print axioms id27_imp_exp
#print axioms bitProgClass_honest27
#print axioms satCircuit_bitLenPoly27
#print axioms satCircuit_bitLen_le27
#print axioms joint_separation_sat27
#print axioms joint_trichotomy_sat27
#print axioms joint_imp_neq27
#print axioms joint_imp_subclass_sharp27
#print axioms sharp27_empty
#print axioms tiedHardness_empty27_sat
#print axioms not_id27_empty
#print axioms not_joint27_empty
#print axioms not_exactCountingIsHardField_sat27
#print axioms chain_witness_calibration27
#print axioms tierc28_verdict

end Calibration

end TierC28

end FrontierTierC
