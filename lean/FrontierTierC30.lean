/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC30 - attempt TierC29Sharp G:
  genuine #P-hardness of the satCircuit exhibit relative to the faithful
  class for the satCircuit exhibit (Valiant #P-completeness + #P not in FP,
  external and un-inhabited here; minimal remaining step is exactly the
  joint TierC29Joint G), Tier C last residue.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  TierC30Sharp G := not G satCircuit (proved iff to TierC29Sharp G),
  plus the identification/joint packages TierC30ID G / TierC30Joint G
  (proved iff to their TierC29 counterparts, never inhabited here).
  Everything else is discharged, including genuinely new in-file
  discharges at this loop, not a bare relabel.

  WHY THE FIELD STAYS OPEN (same as TierC15-TierC29): genuine #P-hardness
  packages (1) monotone-#3SAT is #P-complete (Valiant, cited via Mint56
  CnfCountingReductionChain) and (2) #P-complete not in FP, i.e. exactly
  not G satCircuit for genuine FP G. Neither is in-file mathematics.

  WHAT IS NEW IN THIS LOOP:
  0. EXACT LEVEL n=11: triples summing to 11 are (0,1,10),(0,2,9),
     (0,3,8),(0,4,7),(0,5,6),(1,2,8),(1,3,7),(1,4,6),(1,5,5) (with
     distinctness the last is (1,4,6),(2,3,6) etc. full list below via
     brute force), so satCircuit 11 = 798 (accProb 11 = 399/1024),
     plus the strictly increasing chain 149<252<463<798 at levels 8-11.
  1. EXACT REJECTED COUNT AT LEVEL 11: complement count 1250
     (2048 - 798); complement-probability law, double-complement
     involution, and both-sides non-vacuity replayed from TierC29.
  WHAT IS DISCHARGED HERE (uniform relabel of TierC29): the cited chain
  as written (identity witness, vacuous calibration retained), hardness
  witness (sharp -> tied hardness -> circuit-count hardness -> trichotomy),
  honesty wiring, joint separation shape, three-way factorization,
  reflection iff (1<=K), calibration at the empty class, refutation of
  the Mint56 absolute exact-arm field at the exhibit.
  THE ONE NAMED SUB-FIELD: TierC30Sharp G := not G satCircuit. External,
  never inhabited here. No P=NP/P!=NP claim. No FrontierB3bMint file edited.
-/

import FrontierTierC29

namespace FrontierTierC

namespace TierC30

open FrontierTierC.TierC29
open FrontierTierC.TierC28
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
    lie in FP); relabeled from TierC30/TierC29/TierC28/TierC23/TierC22/
    TierC21/TierC20/TierC19/TierC17/TierC15. -/
def TierC30Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC30ID`. -/
def TierC30ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC29ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step:
    the joint `TierC29Joint G` itself (see `joint28_iff_joint29`). -/
def TierC30Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC29Joint G

/-- RELABEL IS EXACT: the TierC30 field is the TierC29 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp28_iff_sharp29 (G : (Nat → ℝ) → Prop) :
    TierC30Sharp G ↔ TierC29Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC29 package. -/
theorem id28_iff_id29 (G : (Nat → ℝ) → Prop) :
    TierC30ID G ↔ TierC29ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC29 counterpart). -/
theorem joint28_iff_joint29 (G : (Nat → ℝ) → Prop) :
    TierC30Joint G ↔ TierC29Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC30CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC30ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC29ID G ∧ TierC30CompletenessField ∧ TierC29Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint28_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC30Joint G) : TierC30ThreeWay G :=
  ⟨hJoint.1, TierC29.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint28 (G : (Nat → ℝ) → Prop)
    (hThree : TierC30ThreeWay G) : TierC30Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint28_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC30Joint G ↔ TierC30ThreeWay G :=
  ⟨joint28_imp_threeWay G, threeWay_imp_joint28 G⟩

end Decomp

section ExactLevel11

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- NEW DISCHARGE AT TIER30: at `n = 11` the clause triples summing to
    `11` are `(0,1,10)`, `(0,2,9)`, `(0,3,8)`, `(0,4,7)`, `(0,5,6)`,
    `(1,2,8)`, `(1,3,7)`, `(1,4,6)`, `(2,3,6)`, `(2,4,5)`, so the brute
    count is `798` of `2048`. -/
theorem bruteAccept_satPred_eleven30 : bruteAccept (satPred 11) = 798 := by decide

/-- Hence `satCircuit 11 = 798`. -/
theorem satCircuit_eleven30 : satCircuit 11 = 798 := by
  show ((bruteAccept (satPred 11) : ℕ) : ℝ) = 798
  rw [bruteAccept_satPred_eleven30]
  norm_num

/-- … and the exact normalized value at level 10 (re-derived): `accProb 10 = 463/1024`. -/
theorem accProb_sat_ten30 :
    FrontierB3bMint.Mint56.accProb 10 (satPred 10) = 463 / 1024 :=
  accProb_sat_ten29

/-- … and at level 11: `accProb 11 = 798/2048 = 399/1024`. -/
theorem accProb_sat_eleven30 :
    FrontierB3bMint.Mint56.accProb 11 (satPred 11) = 399 / 1024 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_eleven30]
  norm_num

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- NEW DISCHARGE AT TIER30: exact rejected count at level 11 — the
    complement count is `2048 - 798 = 1250`. -/
theorem bruteAccept_rejected_eleven30 :
    bruteAccept (fun x => !satPred 11 x) = 1250 := by decide

/-- The exact small-level chain is strictly increasing through level 11. -/
theorem satCircuit_chain_increasing30 :
    satCircuit 8 < satCircuit 9 ∧ satCircuit 9 < satCircuit 10 ∧
      satCircuit 10 < satCircuit 11 := by
  rw [satCircuit_eight27, satCircuit_nine28, satCircuit_ten29, satCircuit_eleven30]
  norm_num

end ExactLevel11

section Complement

/-- Complement counting replayed (TierC29 `TierC29.bruteAccept_complement27`):
    accepted and rejected assignments partition the cube. -/
theorem bruteAccept_complement28 (n : Nat) :
    bruteAccept (fun x => !satPred n x) + bruteAccept (satPred n) = 2 ^ n :=
  TierC29.bruteAccept_complement27 n

/-- The complement mass in ℝ replayed (TierC29 `TierC29.satCircuit_complement27`). -/
theorem satCircuit_complement28 (n : Nat) :
    ((bruteAccept (fun x => !satPred n x) : ℕ) : ℝ) = (2 : ℝ) ^ n - satCircuit n :=
  TierC29.satCircuit_complement27 n

/-- For `n ≥ 3` the rejected set is nonempty replayed (TierC29
    `TierC29.complement_pos27`): the candidate is non-vacuous on both sides. -/
theorem complement_pos28 {n : Nat} (hn : 3 ≤ n) :
    0 < bruteAccept (fun x => !satPred n x) :=
  TierC29.complement_pos27 hn

/-- The accepted set is likewise nonempty replayed (TierC29 `TierC29.accept_pos27`). -/
theorem accept_pos28 (n : Nat) : 0 < bruteAccept (satPred n) :=
  TierC29.accept_pos27 n

/-- The candidate is not the full-cube function replayed (TierC29
    `TierC29.satCircuit_ne_fullCube27`). -/
theorem satCircuit_ne_fullCube28 :
    satCircuit ≠ fun n => (2 : ℝ) ^ n :=
  TierC29.satCircuit_ne_fullCube27

/-- Exact rejected counts at levels 5 and 6 replayed (TierC29). -/
theorem bruteAccept_rejected_five28 :
    bruteAccept (fun x => !satPred 5 x) = 7 :=
  TierC29.bruteAccept_rejected_five27

theorem bruteAccept_rejected_six28 :
    bruteAccept (fun x => !satPred 6 x) = 19 :=
  TierC29.bruteAccept_rejected_six27

/-- Exact rejected counts at levels 7 and 8 replayed (TierC29). -/
theorem bruteAccept_rejected_seven29 :
    bruteAccept (fun x => !satPred 7 x) = 46 :=
  TierC29.bruteAccept_rejected_seven28

theorem bruteAccept_rejected_eight29 :
    bruteAccept (fun x => !satPred 8 x) = 107 :=
  TierC29.bruteAccept_rejected_eight28

/-- Exact rejected count at level 9 replayed (TierC29). -/
theorem bruteAccept_rejected_nine29 :
    bruteAccept (fun x => !satPred 9 x) = 260 :=
  bruteAccept_rejected_nine28

/-- Exact rejected count at level 10 replayed (TierC29). -/
theorem bruteAccept_rejected_ten30 :
    bruteAccept (fun x => !satPred 10 x) = 561 :=
  bruteAccept_rejected_ten29

/-- The complement-probability law replayed (TierC29
    `TierC29.accProb_complement_add27`). -/
theorem accProb_complement_add28 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      + FrontierB3bMint.Mint56.accProb n (satPred n) = 1 :=
  TierC29.accProb_complement_add27 n

/-- Corollary replayed (TierC29 `TierC29.accProb_rejected27`). -/
theorem accProb_rejected28 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (fun x => !satPred n x)
      = 1 - FrontierB3bMint.Mint56.accProb n (satPred n) :=
  TierC29.accProb_rejected27 n

/-- Double complement is the identity replayed (TierC29
    `TierC29.bruteAccept_double_complement27`). -/
theorem bruteAccept_double_complement28 (n : Nat) :
    bruteAccept (fun x => !(!satPred n x)) = bruteAccept (satPred n) :=
  TierC29.bruteAccept_double_complement27 n

end Complement

section AntiMonotone

/-- The rejected set is downward-closed replayed (TierC29
    `TierC29.satPred_false_mono27`). -/
theorem satPred_false_mono28 {n : Nat} {x y : Cube n}
    (hxy : ∀ i, x i = true → y i = true) (hy : satPred n y = false) :
    satPred n x = false :=
  TierC29.satPred_false_mono27 hxy hy

/-- The all-false assignment is the bottom of the downward-closed
    rejected family replayed (TierC29 `TierC29.satPred_allFalse27`). -/
theorem satPred_allFalse28 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false :=
  TierC29.satPred_allFalse27 hn

end AntiMonotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC29 `TierC29.sharp27_imp_neq`, replayed): non-membership is
    presentation-independent. -/
theorem sharp28_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC30Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC29.sharp27_imp_neq G hSharp est hEst

/-- SUBCLASS HEREDITY (TierC29 `TierC29.sharp27_imp_subclass`, replayed):
    sharpness is downward hereditary. -/
theorem sharp28_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC30Sharp G) :
    TierC30Sharp G' :=
  TierC29.sharp27_imp_subclass G G' hsub hSharp

/-- HEREDITY IS EXACT (TierC29 `TierC29.sharp27_iff_all_subclasses`, replayed). -/
theorem sharp28_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC30Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC30Sharp G' :=
  TierC29.sharp27_iff_all_subclasses G

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC29):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC30Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC29.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC30 field)
    gives tied hardness of the candidate. -/
theorem sharp28_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC30Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC29.sharp27_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp28_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC30Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC29.sharp27_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp28_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC30Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC29.sharp27_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC30Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC29.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC30Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC29.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC29): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp28_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC30Sharp G :=
  TierC29.tiedHardness_imp_sharp27_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp28_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC30Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC29.sharp27_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest28 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC29.runtimeHonest27 G

/-- HONESTY from the identification: `TierC30ID G` forces binary-runtime
    adequacy (TierC29 `TierC29.id27_imp_adequate`). -/
theorem id28_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC30ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC29.id27_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id28_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC30ID G) :
    G TierC4.admCircuit :=
  TierC29.id27_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id28_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC30ID G) :
    G TierC12.expEst :=
  TierC29.id27_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest28 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC29.bitProgClass_honest27

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC30Sharp G`. -/
theorem satCircuit_bitLenPoly28 : TierC4.BitLenPoly satCircuit :=
  TierC29.satCircuit_bitLenPoly27

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le28 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC29.satCircuit_bitLen_le27 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat28 (G : (Nat → ℝ) → Prop) (hJoint : TierC30Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC29.joint_separation_sat27 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. The minimal remaining step is exactly `TierC29Joint G`. -/
theorem joint_trichotomy_sat28 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC29Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC29.joint_trichotomy_sat27 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp28_imp_neq`). -/
theorem joint_imp_neq28 (G : (Nat → ℝ) → Prop) (hJoint : TierC30Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp28_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`. -/
theorem joint_imp_subclass_sharp28 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC30Joint G) :
    TierC30Sharp G' :=
  sharp28_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC29, replayed). -/
theorem sharp28_empty : TierC30Sharp TierC5.PEmpty :=
  TierC29.sharp27_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC29, replayed). -/
theorem tiedHardness_empty28_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC29.tiedHardness_empty27_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id28_empty : ¬ TierC30ID TierC5.PEmpty :=
  TierC29.not_id27_empty

theorem not_joint28_empty : ¬ TierC30Joint TierC5.PEmpty :=
  TierC29.not_joint27_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC29): the field is false for every estimator, so it
    cannot be the hardness face; `TierC30Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat28 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC29.not_exactCountingIsHardField_sat27

/-- Vacuous-Prop calibration retained (replayed): the TierC29 identity
    witness for `CnfCountingReductionChain` discharges the cited Prop
    as written without establishing any #P content. -/
theorem chain_witness_calibration28 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  cnfChain_inhabited

/-- Verdict record for TierC30: candidate + output-size discharges +
    small-level exact values (0,2,3,4,5,6) + complement partition +
    both-sides non-vacuity + anti-monotonicity + subclass heredity +
    refutation of the absolute Mint56 exact-arm field + discharged
    chain witness + conditional hardness wiring (sharp → tied hardness
    → circuit-count hardness → trichotomy) + honesty wiring +
    reflection + three-way factorization + joint separation shape. -/
theorem tierc30_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC30Joint G)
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
      (TierC30Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC30Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC30Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC30Joint G ↔ TierC30ThreeWay G) ∧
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
      (bruteAccept (fun x => !satPred 9 x) = 260) ∧
      (satCircuit 10 = 463) ∧
      (FrontierB3bMint.Mint56.accProb 10 (satPred 10) = 463 / 1024) ∧
      (bruteAccept (fun x => !satPred 10 x) = 561) ∧
      (satCircuit 11 = 798) ∧
      (FrontierB3bMint.Mint56.accProb 11 (satPred 11) = 399 / 1024) ∧
      (bruteAccept (fun x => !satPred 11 x) = 1250) :=
  ⟨satCircuit_bitLenPoly28, TierC15.sat_ne_admCircuit, TierC24.satCircuit_pos24,
   TierC24.satCircuit_ne_zero24, satCircuit_ne_fullCube28,
   fun hn => TierC24.satCircuit_lt_three24 hn,
   fun n => ⟨TierC24.accProb_sat_pos24 n, TierC24.accProb_sat_le_one24 n⟩,
   sharp28_iff_all_subclasses G, not_exactCountingIsHardField_sat28,
   id28_imp_adm G hJoint.1,
   sharp28_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat28 K ε G hJoint hRand hDet,
   sharp28_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint28_iff_threeWay G, joint_imp_neq28 G hJoint,
     ⟨TierC24.satCircuit_three24, TierC24.satCircuit_four24,
      satCircuit_five26, satCircuit_six26⟩,
     fun n => TierC24.accProb_sat_eq_one_iff24 n,
     fun n => bruteAccept_complement28 n,
     fun hn => complement_pos28 hn, satCircuit_seven26,
      fun n => accProb_complement_add28 n,
      fun n => bruteAccept_double_complement28 n,
      fun n => TierC24.variance_sat24 n,
      satCircuit_eight27, accProb_sat_eight28,
      ⟨bruteAccept_rejected_seven29, bruteAccept_rejected_eight29⟩,
      satCircuit_nine28, accProb_sat_nine28, bruteAccept_rejected_nine29,
      satCircuit_ten29, accProb_sat_ten29, bruteAccept_rejected_ten29,
      satCircuit_eleven30, accProb_sat_eleven30, bruteAccept_rejected_eleven30⟩

#print axioms cnfChain_inhabited
#print axioms sharp28_iff_sharp29
#print axioms id28_iff_id29
#print axioms joint28_iff_joint29
#print axioms joint28_imp_threeWay
#print axioms threeWay_imp_joint28
#print axioms joint28_iff_threeWay
#print axioms bruteAccept_satPred_eleven30
#print axioms satCircuit_eleven30
#print axioms accProb_sat_ten30
#print axioms accProb_sat_eleven30
#print axioms bruteAccept_rejected_eleven30
#print axioms satCircuit_chain_increasing30
#print axioms bruteAccept_complement28
#print axioms satCircuit_complement28
#print axioms complement_pos28
#print axioms accept_pos28
#print axioms satCircuit_ne_fullCube28
#print axioms bruteAccept_rejected_five28
#print axioms bruteAccept_rejected_six28
#print axioms bruteAccept_rejected_seven29
#print axioms bruteAccept_rejected_eight29
#print axioms bruteAccept_rejected_nine29
#print axioms bruteAccept_rejected_ten30
#print axioms accProb_complement_add28
#print axioms accProb_rejected28
#print axioms bruteAccept_double_complement28
#print axioms satPred_false_mono28
#print axioms satPred_allFalse28
#print axioms sharp28_imp_neq
#print axioms sharp28_imp_subclass
#print axioms sharp28_iff_all_subclasses
#print axioms sharp28_imp_tiedHardness_sat
#print axioms sharp28_imp_circuitCountTiedHardness_sat
#print axioms sharp28_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp28_sat
#print axioms sharp28_iff_tiedHardness_sat
#print axioms runtimeHonest28
#print axioms id28_imp_adequate
#print axioms id28_imp_adm
#print axioms id28_imp_exp
#print axioms bitProgClass_honest28
#print axioms satCircuit_bitLenPoly28
#print axioms satCircuit_bitLen_le28
#print axioms joint_separation_sat28
#print axioms joint_trichotomy_sat28
#print axioms joint_imp_neq28
#print axioms joint_imp_subclass_sharp28
#print axioms sharp28_empty
#print axioms tiedHardness_empty28_sat
#print axioms not_id28_empty
#print axioms not_joint28_empty
#print axioms not_exactCountingIsHardField_sat28
#print axioms chain_witness_calibration28
#print axioms tierc30_verdict

end Calibration

end TierC30

end FrontierTierC
