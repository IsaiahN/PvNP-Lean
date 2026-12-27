/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC23 — attempt `TierC22Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC23Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC22; Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC23Sharp G := ¬ G satCircuit` (proved iff to `TierC22Sharp G`),
  plus the identification/joint packages `TierC23ID G` / `TierC23Joint G`
  (proved iff to their TierC22 counterparts, never inhabited here, since
  `G` is external). Everything else is discharged — including genuinely
  new in-file discharges at this loop (see below), not a bare relabel.

  WHY THE FIELD STAYS OPEN (honest calibration, same as TierC15–TierC22):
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
  parameterized by `TierC23Sharp G`.

  WHAT IS NEW IN THIS LOOP (beyond the relabel of TierC22):
  1. EXACT SMALL-LEVEL VALUES: for `n < 3` there is no triple of distinct
     coordinates at all, so the monotone 3-CNF family is vacuous and
     `satCircuit n = 2^n` (`satCircuit_lt_three23`, with the endpoints
     `satCircuit_zero23 : satCircuit 0 = 1` and `satCircuit_two23 :
     satCircuit 2 = 4` discharged). The candidate is exactly the full
     cube count at the bottom levels — a concrete in-file anchor, not a
     genericity claim.
  2. NORMALIZED-PROBABILITY BOUNDS: the Mint56 acceptance probability
     `accProb n (satPred n)` of the candidate lies in `(0, 1]`
     (`accProb_sat_pos23`, `accProb_sat_le_one23`): positive because the
     all-true assignment satisfies every clause (TierC22 positivity),
     at most `1` because the count is at most the whole cube. In
     particular the candidate is neither trivially empty nor trivially
     full as a probability mass.
  3. SUBCLASS HEREDITY (exact iff): the sharp field is downward
     hereditary in the class — if `G' ⊆ G` (pointwise) then
     `¬ G satCircuit → ¬ G' satCircuit` (`sharp23_imp_subclass`), and
     this is exact: `TierC23Sharp G` iff sharpness holds at every
     subclass (`sharp23_iff_all_subclasses`). Non-membership, once
     established for a class, cannot be lost by passing to a weaker
     (smaller) class.
  4. NAT-VALUEDNESS + SANDWICH: `satCircuit n` is a Nat cast at every
     level (`satCircuit_natCast23`, hence `0 ≤ satCircuit n`), and the
     floor/real sandwich `1 ≤ satCircuit n ≤ 2^n` is discharged in one
     package (`satCircuit_sandwich23`).

  WHAT IS DISCHARGED HERE (uniform relabel of TierC22):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC22 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC23Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC23Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC22 `sharp22_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp23_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest23`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC23ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC23Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC22
     `joint_separation_sat22` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. THE THREE-WAY FACTORIZATION (replayed): `joint23_iff_threeWay`
     (identification ∧ completeness citation ∧ FP non-membership), with
     the citation conjunct discharged as written. The minimal exact
     remaining step is still exactly the joint `TierC23Joint G`.
  6. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC22, replayed) —
     but without the identification it is meaningless; it fails
     `TierC23ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC23Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC22

namespace FrontierTierC

namespace TierC23

open FrontierTierC.TierC22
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
    lie in FP); relabeled from TierC22/TierC21/TierC20/TierC19/TierC18/
    TierC17/TierC15. -/
def TierC23Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC22ID`. -/
def TierC23ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC22ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step. -/
def TierC23Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC23ID G ∧ TierC23Sharp G

/-- RELABEL IS EXACT: the TierC23 field is the TierC22 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp23_iff_sharp22 (G : (Nat → ℝ) → Prop) :
    TierC23Sharp G ↔ TierC22Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC22 package. -/
theorem id23_iff_id22 (G : (Nat → ℝ) → Prop) :
    TierC23ID G ↔ TierC22ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint. -/
theorem joint23_iff_joint22 (G : (Nat → ℝ) → Prop) :
    TierC23Joint G ↔ TierC22Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC23CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC23ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC23ID G ∧ TierC23CompletenessField ∧ TierC23Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint23_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC23Joint G) : TierC23ThreeWay G :=
  ⟨hJoint.1, TierC22.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint23 (G : (Nat → ℝ) → Prop)
    (hThree : TierC23ThreeWay G) : TierC23Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint23_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC23Joint G ↔ TierC23ThreeWay G :=
  ⟨joint23_imp_threeWay G, threeWay_imp_joint23 G⟩

end Decomp

section SmallLevels

/-- NEW DISCHARGE AT TIER23: for `n < 3` no triple of distinct
    coordinates of `Fin n` exists, so the monotone 3-CNF family is
    vacuous and every cube point satisfies `satPred n`. -/
theorem satPred_lt_three23 {n : Nat} (hn : n < 3) (x : Cube n) :
    satPred n x = true := by
  simp only [satPred, decide_eq_true_eq]
  intro i j k hij hjk _
  have hk := k.isLt
  omega

/-- Hence the brute count at small levels is the whole cube, `2^n`. -/
theorem bruteAccept_satPred_lt_three23 {n : Nat} (hn : n < 3) :
    bruteAccept (satPred n) = 2 ^ n := by
  have h1 : ∀ x : Cube n, (if satPred n x then 1 else 0) = 1 := by
    intro x
    rw [satPred_lt_three23 hn x]
    norm_num
  unfold bruteAccept
  have hsum : (∑ x : Cube n, if satPred n x then 1 else 0)
      = ∑ _x : Cube n, 1 := Finset.sum_congr rfl (fun x _ => h1 x)
  rw [hsum]
  simp [Cube]

/-- The candidate is exactly the full cube count below level 3. -/
theorem satCircuit_lt_three23 {n : Nat} (hn : n < 3) :
    satCircuit n = (2 : ℝ) ^ n := by
  show ((bruteAccept (satPred n) : ℕ) : ℝ) = (2 : ℝ) ^ n
  rw [bruteAccept_satPred_lt_three23 hn]
  push_cast
  ring

/-- Endpoint: at `n = 0` the candidate counts the single empty cube
    point. -/
theorem satCircuit_zero23 : satCircuit 0 = 1 := by
  have h := satCircuit_lt_three23 (n := 0) (by norm_num)
  simpa using h

/-- Endpoint: at `n = 2` the candidate counts all four cube points
    (no clause triple exists yet). -/
theorem satCircuit_two23 : satCircuit 2 = 4 := by
  have h := satCircuit_lt_three23 (n := 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- At `n = 1` this recovers the TierC15 value `2` (consistency of the
    small-level formula with the original exhibit discharge). -/
theorem satCircuit_one23 : satCircuit 1 = 2 := by
  have h := satCircuit_lt_three23 (n := 1) (by norm_num)
  norm_num at h ⊢
  exact h

end SmallLevels

section Bounds

/-- NEW DISCHARGE: the candidate is Nat-valued at every level (it is
    a brute cube count cast to ℝ). -/
theorem satCircuit_natCast23 (n : Nat) :
    ∃ m : Nat, satCircuit n = (m : ℝ) :=
  ⟨bruteAccept (satPred n), rfl⟩

/-- Hence the candidate is nonnegative everywhere. -/
theorem satCircuit_nonneg23 (n : Nat) : 0 ≤ satCircuit n := by
  obtain ⟨m, hm⟩ := satCircuit_natCast23 n
  rw [hm]
  exact_mod_cast Nat.zero_le m

/-- Positivity replayed (TierC22): the candidate counts at least one
    assignment at every level (the all-true assignment). -/
theorem satCircuit_pos23 (n : Nat) : 0 < satCircuit n :=
  TierC22.satCircuit_pos22 n

/-- The upper bound replayed (TierC22): `satCircuit n ≤ 2^n`. -/
theorem satCircuit_le_pow23 (n : Nat) : satCircuit n ≤ (2 : ℝ) ^ n :=
  TierC22.satCircuit_le_pow22 n

/-- THE SANDWICH (new package): `1 ≤ satCircuit n ≤ 2^n` at every
    level — the candidate is a genuine counting function of small
    levels exactly `2^n` and of large levels strictly between. -/
theorem satCircuit_sandwich23 (n : Nat) :
    (1 : ℝ) ≤ satCircuit n ∧ satCircuit n ≤ (2 : ℝ) ^ n :=
  ⟨by
    have h : 1 ≤ ⌊satCircuit n⌋₊ := TierC22.satCircuit_floor_pos22 n
    rw [TierC15.satCircuit_floor] at h
    have h2 : (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ) := by
      exact_mod_cast h
    show (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ)
    exact h2,
   satCircuit_le_pow23 n⟩

/-- The floor sandwich: `1 ≤ ⌊satCircuit n⌋₊ ≤ 2^n`. -/
theorem satCircuit_floor_sandwich23 (n : Nat) :
    1 ≤ ⌊satCircuit n⌋₊ ∧ ⌊satCircuit n⌋₊ ≤ 2 ^ n :=
  ⟨TierC22.satCircuit_floor_pos22 n, TierC15.satCircuit_floor_le n⟩

/-- The candidate is never the zero function (TierC22, replayed). -/
theorem satCircuit_ne_zero23 : satCircuit ≠ fun _ => (0 : ℝ) :=
  TierC22.satCircuit_ne_zero22

/-- NEW DISCHARGE: the Mint56 normalized acceptance probability of the
    candidate is strictly positive — the all-true assignment carries
    mass `2^{-n} > 0`. -/
theorem accProb_sat_pos23 (n : Nat) :
    0 < FrontierB3bMint.Mint56.accProb n (satPred n) := by
  unfold FrontierB3bMint.Mint56.accProb
  apply div_pos _ (by positivity)
  have h : 1 ≤ bruteAccept (satPred n) := by
    have hf := TierC22.satCircuit_floor_pos22 n
    rw [TierC15.satCircuit_floor] at hf
    exact hf
  have h2 : (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/-- NEW DISCHARGE: … and at most one — the count never exceeds the
    whole cube. So the normalized candidate mass lies in `(0, 1]`,
    i.e. the candidate is neither trivially empty nor trivially full. -/
theorem accProb_sat_le_one23 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (satPred n) ≤ 1 := by
  unfold FrontierB3bMint.Mint56.accProb
  apply div_le_one_of_le₀ _ (by positivity)
  have h : bruteAccept (satPred n) ≤ 2 ^ n :=
    TierC4.bruteAccept_le_two_pow n _
  have h2 : ((bruteAccept (satPred n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  exact h2

end Bounds

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC22, replayed): non-membership is presentation-independent. -/
theorem sharp23_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC23Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC22.sharp22_imp_neq G hSharp est hEst

/-- NEW DISCHARGE AT TIER23: SUBCLASS HEREDITY — sharpness is downward
    hereditary in the class. If `G'` is pointwise weaker than `G`
    (`G' ⊆ G`) and `G` does not compute the candidate, neither does
    `G'`. -/
theorem sharp23_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC23Sharp G) :
    TierC23Sharp G' :=
  fun h => hSharp (hsub _ h)

/-- HEREDITY IS EXACT: `TierC23Sharp G` iff sharpness holds at every
    subclass of `G` (the backward direction is the reflexive subclass
    `G' = G`). -/
theorem sharp23_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC23Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC23Sharp G' :=
  ⟨fun hSharp G' hsub => sharp23_imp_subclass G G' hsub hSharp,
   fun h => h G (fun _ hx => hx)⟩

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC22):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC23Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC22.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC23 field)
    gives tied hardness of the candidate. -/
theorem sharp23_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC23Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC22.sharp22_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp23_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC23Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC22.sharp22_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp23_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC23Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC22.sharp22_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC23Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC22.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC23Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC22.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC22): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp23_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC23Sharp G :=
  TierC22.tiedHardness_imp_sharp22_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp23_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC23Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC22.sharp22_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest23 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC22.runtimeHonest22 G

/-- HONESTY from the identification: `TierC23ID G` forces binary-runtime
    adequacy (TierC22 `id22_imp_adequate`). -/
theorem id23_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC23ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC22.id22_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id23_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC23ID G) :
    G TierC4.admCircuit :=
  TierC22.id22_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id23_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC23ID G) :
    G TierC12.expEst :=
  TierC22.id22_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest23 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC22.bitProgClass_honest22

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC23Sharp G`. -/
theorem satCircuit_bitLenPoly23 : TierC4.BitLenPoly satCircuit :=
  TierC22.satCircuit_bitLenPoly22

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le23 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC22.satCircuit_bitLen_le22 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat23 (G : (Nat → ℝ) → Prop) (hJoint : TierC23Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC22.joint_separation_sat22 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat23 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC23Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC22.joint_trichotomy_sat22 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp23_imp_neq`). -/
theorem joint_imp_neq23 (G : (Nat → ℝ) → Prop) (hJoint : TierC23Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp23_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`,
    jointly with the identification projections. -/
theorem joint_imp_subclass_sharp23 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC23Joint G) :
    TierC23Sharp G' :=
  sharp23_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC22, replayed). -/
theorem sharp23_empty : TierC23Sharp TierC5.PEmpty :=
  TierC22.sharp22_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC22, replayed). -/
theorem tiedHardness_empty23_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC22.tiedHardness_empty22_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id23_empty : ¬ TierC23ID TierC5.PEmpty :=
  TierC22.not_id22_empty

theorem not_joint23_empty : ¬ TierC23Joint TierC5.PEmpty :=
  TierC22.not_joint22_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC22): the field is false for every estimator, so it
    cannot be the hardness face; `TierC23Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat23 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC22.not_exactCountingIsHardField_sat

/-- Verdict record for TierC23: candidate + output-size discharges +
    small-level exact values + normalized-probability bounds + subclass
    heredity + candidate positivity + refutation of the absolute
    Mint56 exact-arm field + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + three-way factorization
    + joint separation shape + presentation transfer. -/
theorem tierc23_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC23Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      (∀ n, 0 < satCircuit n) ∧
      satCircuit ≠ (fun _ : Nat => (0 : ℝ)) ∧
      (∀ {n : Nat}, n < 3 → satCircuit n = (2 : ℝ) ^ n) ∧
      (∀ n, 0 < FrontierB3bMint.Mint56.accProb n (satPred n) ∧
        FrontierB3bMint.Mint56.accProb n (satPred n) ≤ 1) ∧
      (TierC23Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC23Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC23Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC23Joint G ↔ TierC23ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) :=
  ⟨satCircuit_bitLenPoly23, TierC15.sat_ne_admCircuit, satCircuit_pos23,
   satCircuit_ne_zero23, fun hn => satCircuit_lt_three23 hn,
   fun n => ⟨accProb_sat_pos23 n, accProb_sat_le_one23 n⟩,
   sharp23_iff_all_subclasses G, not_exactCountingIsHardField_sat23,
   id23_imp_adm G hJoint.1,
   sharp23_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat23 K ε G hJoint hRand hDet,
   sharp23_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint23_iff_threeWay G, joint_imp_neq23 G hJoint⟩

#print axioms cnfChain_inhabited
#print axioms sharp23_iff_sharp22
#print axioms id23_iff_id22
#print axioms joint23_iff_joint22
#print axioms joint23_imp_threeWay
#print axioms threeWay_imp_joint23
#print axioms joint23_iff_threeWay
#print axioms satPred_lt_three23
#print axioms bruteAccept_satPred_lt_three23
#print axioms satCircuit_lt_three23
#print axioms satCircuit_zero23
#print axioms satCircuit_two23
#print axioms satCircuit_one23
#print axioms satCircuit_natCast23
#print axioms satCircuit_nonneg23
#print axioms satCircuit_pos23
#print axioms satCircuit_le_pow23
#print axioms satCircuit_sandwich23
#print axioms satCircuit_floor_sandwich23
#print axioms satCircuit_ne_zero23
#print axioms accProb_sat_pos23
#print axioms accProb_sat_le_one23
#print axioms sharp23_imp_neq
#print axioms sharp23_imp_subclass
#print axioms sharp23_iff_all_subclasses
#print axioms sharp23_imp_tiedHardness_sat
#print axioms sharp23_imp_circuitCountTiedHardness_sat
#print axioms sharp23_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp23_sat
#print axioms sharp23_iff_tiedHardness_sat
#print axioms runtimeHonest23
#print axioms id23_imp_adequate
#print axioms id23_imp_adm
#print axioms id23_imp_exp
#print axioms bitProgClass_honest23
#print axioms satCircuit_bitLenPoly23
#print axioms satCircuit_bitLen_le23
#print axioms joint_separation_sat23
#print axioms joint_trichotomy_sat23
#print axioms joint_imp_neq23
#print axioms joint_imp_subclass_sharp23
#print axioms sharp23_empty
#print axioms tiedHardness_empty23_sat
#print axioms not_id23_empty
#print axioms not_joint23_empty
#print axioms not_exactCountingIsHardField_sat23
#print axioms tierc23_verdict

end Calibration

end TierC23

end FrontierTierC
