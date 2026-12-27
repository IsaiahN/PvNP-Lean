/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC24 — attempt `TierC24Sharp G`:
  genuine #P-hardness of the `satCircuit` exhibit relative to the
  external genuine-FP class `G` (`TierC24Sharp G := ¬ G satCircuit`, the
  named genuine residue left by TierC23; Tier C last residue).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  `TierC24Sharp G := ¬ G satCircuit` (proved iff to `TierC23Sharp G`),
  plus the identification/joint packages `TierC24ID G` / `TierC24Joint G`
  (proved iff to their TierC23 counterparts, never inhabited here, since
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
  parameterized by `TierC24Sharp G`.

  WHAT IS NEW IN THIS LOOP (beyond the relabel of TierC23):
  0. FIRST NON-VACUOUS LEVELS (genuinely new): at `n = 3` the unique
     clause triple `(0,1,2)` falsifies exactly the all-false assignment,
     so `satCircuit 3 = 7` (not `8`); at `n = 4` the unique clause
     triple `(0,1,3)` falsifies exactly two assignments, so
     `satCircuit 4 = 14`. For every `n ≥ 3` the all-false assignment is
     rejected, so `satCircuit n < 2^n` and `accProb n (satPred n) < 1`,
     while below level 3 the probability is exactly `1`: hence the
     exact threshold `accProb n (satPred n) = 1 ↔ n < 3`. Plus the
     Monte-Carlo variance bound at the candidate (`mc_variance_le`)
     and the upward-closure (monotonicity) of `satPred`.
  1. EXACT SMALL-LEVEL VALUES (replayed): for `n < 3` there is no triple of distinct
     coordinates at all, so the monotone 3-CNF family is vacuous and
     `satCircuit n = 2^n` (`satCircuit_lt_three24`, with the endpoints
     `satCircuit_zero24 : satCircuit 0 = 1` and `satCircuit_two24 :
     satCircuit 2 = 4` discharged). The candidate is exactly the full
     cube count at the bottom levels — a concrete in-file anchor, not a
     genericity claim.
  2. NORMALIZED-PROBABILITY BOUNDS: the Mint56 acceptance probability
     `accProb n (satPred n)` of the candidate lies in `(0, 1]`
     (`accProb_sat_pos24`, `accProb_sat_le_one24`): positive because the
     all-true assignment satisfies every clause (TierC24 positivity),
     at most `1` because the count is at most the whole cube. In
     particular the candidate is neither trivially empty nor trivially
     full as a probability mass.
  3. SUBCLASS HEREDITY (exact iff): the sharp field is downward
     hereditary in the class — if `G' ⊆ G` (pointwise) then
     `¬ G satCircuit → ¬ G' satCircuit` (`sharp24_imp_subclass`), and
     this is exact: `TierC24Sharp G` iff sharpness holds at every
     subclass (`sharp24_iff_all_subclasses`). Non-membership, once
     established for a class, cannot be lost by passing to a weaker
     (smaller) class.
  4. NAT-VALUEDNESS + SANDWICH: `satCircuit n` is a Nat cast at every
     level (`satCircuit_natCast24`, hence `0 ≤ satCircuit n`), and the
     floor/real sandwich `1 ≤ satCircuit n ≤ 2^n` is discharged in one
     package (`satCircuit_sandwich24`).

  WHAT IS DISCHARGED HERE (uniform relabel of TierC23):
  1. THE CITED CHAIN, DISCHARGED AS WRITTEN (replayed): Mint56
     `CnfCountingReductionChain := ∃ enc dec, ∀ n, dec (enc n) = n` is
     witnessed by the identity pair (`cnfChain_inhabited`, replay of
     TierC24 `cnfChain_inhabited`). CALIBRATION: the field as written is
     vacuous — it asserts only "some embedding is invertible" with no
     poly-time, no hardness and no counting content — so this discharge
     does NOT establish Valiant's theorem; it merely shows the cited
     Prop carries no usable information in-file beyond the named sharp
     field. The genuine #P content remains exactly `TierC24Sharp G`.
  2. THE HARDNESS WITNESS (discharged conditional on the named field):
     `TierC24Sharp G` assembles — together with the discharged chain
     witness — the full witness `CircuitCountTiedHardness satCircuit K`
     (via TierC23 `sharp23_imp_circuitCountTiedHardness_sat`), the TierC3
     genuine instance, the restricted trichotomy (`trichotomy_sat`
     replay; randomized and DET-ADD arms still named hypotheses), and
     the reflection `sharp24_iff_tiedHardness_sat` (`1 ≤ K`): the field
     is exactly tied hardness of the candidate under the binary runtime
     model.
  3. THE HONESTY WIRING (discharged): `runtimeOfClass G` is honest
     unconditionally (`runtimeHonest24`, TierC4, replayed);
     `BinaryRuntimeAdequate` from `TierC24ID G`; `BitProgClass` honesty
     from TierC13.
  4. THE JOINT SEPARATION SHAPE (discharged conditional on the joint):
     `TierC24Joint G → G admCircuit ∧ ¬ G satCircuit` (TierC23
     `joint_separation_sat23` replay), i.e. the genuine shape `G`
     contains the FP-easy majority count and does not contain the
     candidate, + the trichotomy at the candidate exhibit.
  5. THE THREE-WAY FACTORIZATION (replayed): `joint24_iff_threeWay`
     (identification ∧ completeness citation ∧ FP non-membership), with
     the citation conjunct discharged as written. The minimal exact
     remaining step is still exactly the joint `TierC24Joint G`.
  6. CALIBRATION (discharged): the sharp conjunct holds at the empty
     class and tied hardness is inhabited there (TierC23, replayed) —
     but without the identification it is meaningless; it fails
     `TierC24ID G` there. Also: no parity argument is claimed for the
     candidate — TierC14's halfSwap parity was specific to majPred.

  THE ONE NAMED SUB-FIELD: `TierC24Sharp G := ¬ G satCircuit` — genuine
  #P-hardness of the monotone-3CNF counting family relative to genuine
  FP. External mathematics (Valiant-style #P-completeness + poly-time
  reduction transfer), never inhabited here. No P=NP / P!=NP claim.
  No existing FrontierB3bMint artefact is edited.
-/

import FrontierTierC23

namespace FrontierTierC

namespace TierC24

open FrontierTierC.TierC23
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
    lie in FP); relabeled from TierC23/TierC22/TierC21/TierC20/TierC19/
    TierC17/TierC15. -/
def TierC24Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- The class-identification package (named, never inhabited here, since
    `G` is the external TM class) — relabeled `TierC24ID`. -/
def TierC24ID (G : (Nat → ℝ) → Prop) : Prop :=
  TierC23ID G

/-- The joint: identification of `G` with genuine FP (as packaged
    above) and genuine #P-hardness of the candidate relative to it.
    Never inhabited here. This is the minimal exact remaining step. -/
def TierC24Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC23ID G ∧ TierC23Sharp G

/-- RELABEL IS EXACT: the TierC24 field is the TierC23 field, by
    definition (`¬ G satCircuit` both sides). -/
theorem sharp24_iff_sharp23 (G : (Nat → ℝ) → Prop) :
    TierC24Sharp G ↔ TierC23Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- … and the identification package is the TierC23 package. -/
theorem id24_iff_id23 (G : (Nat → ℝ) → Prop) :
    TierC24ID G ↔ TierC23ID G :=
  ⟨fun h => h, fun h => h⟩

/-- … and so is the joint (TierC23 counterpart). -/
theorem joint24_iff_joint23 (G : (Nat → ℝ) → Prop) :
    TierC24Joint G ↔ TierC23Joint G :=
  ⟨fun h => h, fun h => h⟩

end HardnessWitness

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain` is
    the cited face of Valiant-style #P-completeness. As written it is
    the vacuous invertible-embedding Prop; it is discharged as written
    below, so it contributes no genuine content beyond the named sharp
    field. -/
def TierC24CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: the genuine residue presented as
    (identification ∧ completeness citation ∧ FP non-membership). The
    completeness conjunct is discharged as written; the remaining
    content is exactly the joint. -/
def TierC24ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC23ID G ∧ TierC24CompletenessField ∧ TierC23Sharp G

/-- The joint implies the three-way factorization (using the discharged
    chain witness). -/
theorem joint24_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC24Joint G) : TierC24ThreeWay G :=
  ⟨hJoint.1, TierC23.cnfChain_inhabited, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay_imp_joint24 (G : (Nat → ℝ) → Prop)
    (hThree : TierC24ThreeWay G) : TierC24Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT: the minimal remaining step is exactly
    the three-way (identification + completeness citation + FP
    non-membership) form, with only the first and third conjuncts
    carrying genuine content. -/
theorem joint24_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC24Joint G ↔ TierC24ThreeWay G :=
  ⟨joint24_imp_threeWay G, threeWay_imp_joint24 G⟩

end Decomp

section SmallLevels

/-- NEW DISCHARGE AT TIER24: for `n < 3` no triple of distinct
    coordinates of `Fin n` exists, so the monotone 3-CNF family is
    vacuous and every cube point satisfies `satPred n`. -/
theorem satPred_lt_three24 {n : Nat} (hn : n < 3) (x : Cube n) :
    satPred n x = true := by
  simp only [satPred, decide_eq_true_eq]
  intro i j k hij hjk _
  have hk := k.isLt
  omega

/-- Hence the brute count at small levels is the whole cube, `2^n`. -/
theorem bruteAccept_satPred_lt_three24 {n : Nat} (hn : n < 3) :
    bruteAccept (satPred n) = 2 ^ n := by
  have h1 : ∀ x : Cube n, (if satPred n x then 1 else 0) = 1 := by
    intro x
    rw [satPred_lt_three24 hn x]
    norm_num
  unfold bruteAccept
  have hsum : (∑ x : Cube n, if satPred n x then 1 else 0)
      = ∑ _x : Cube n, 1 := Finset.sum_congr rfl (fun x _ => h1 x)
  rw [hsum]
  simp [Cube]

/-- The candidate is exactly the full cube count below level 3. -/
theorem satCircuit_lt_three24 {n : Nat} (hn : n < 3) :
    satCircuit n = (2 : ℝ) ^ n := by
  show ((bruteAccept (satPred n) : ℕ) : ℝ) = (2 : ℝ) ^ n
  rw [bruteAccept_satPred_lt_three24 hn]
  push_cast
  ring

/-- Endpoint: at `n = 0` the candidate counts the single empty cube
    point. -/
theorem satCircuit_zero24 : satCircuit 0 = 1 := by
  have h := satCircuit_lt_three24 (n := 0) (by norm_num)
  simpa using h

/-- Endpoint: at `n = 2` the candidate counts all four cube points
    (no clause triple exists yet). -/
theorem satCircuit_two24 : satCircuit 2 = 4 := by
  have h := satCircuit_lt_three24 (n := 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- At `n = 1` this recovers the TierC15 value `2` (consistency of the
    small-level formula with the original exhibit discharge). -/
theorem satCircuit_one24 : satCircuit 1 = 2 := by
  have h := satCircuit_lt_three24 (n := 1) (by norm_num)
  norm_num at h ⊢
  exact h

end SmallLevels

section Bounds

/-- NEW DISCHARGE: the candidate is Nat-valued at every level (it is
    a brute cube count cast to ℝ). -/
theorem satCircuit_natCast24 (n : Nat) :
    ∃ m : Nat, satCircuit n = (m : ℝ) :=
  ⟨bruteAccept (satPred n), rfl⟩

/-- Hence the candidate is nonnegative everywhere. -/
theorem satCircuit_nonneg24 (n : Nat) : 0 ≤ satCircuit n := by
  obtain ⟨m, hm⟩ := satCircuit_natCast24 n
  rw [hm]
  exact_mod_cast Nat.zero_le m

/-- Positivity replayed (TierC24): the candidate counts at least one
    assignment at every level (the all-true assignment). -/
theorem satCircuit_pos24 (n : Nat) : 0 < satCircuit n :=
  TierC23.satCircuit_pos23 n

/-- The upper bound replayed (TierC24): `satCircuit n ≤ 2^n`. -/
theorem satCircuit_le_pow24 (n : Nat) : satCircuit n ≤ (2 : ℝ) ^ n :=
  TierC23.satCircuit_le_pow23 n

/-- THE SANDWICH (new package): `1 ≤ satCircuit n ≤ 2^n` at every
    level — the candidate is a genuine counting function of small
    levels exactly `2^n` and of large levels strictly between. -/
theorem satCircuit_sandwich24 (n : Nat) :
    (1 : ℝ) ≤ satCircuit n ∧ satCircuit n ≤ (2 : ℝ) ^ n :=
  ⟨by
    have h : 1 ≤ ⌊satCircuit n⌋₊ := TierC22.satCircuit_floor_pos22 n
    rw [TierC15.satCircuit_floor] at h
    have h2 : (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ) := by
      exact_mod_cast h
    show (1 : ℝ) ≤ ((bruteAccept (satPred n) : ℕ) : ℝ)
    exact h2,
   satCircuit_le_pow24 n⟩

/-- The floor sandwich: `1 ≤ ⌊satCircuit n⌋₊ ≤ 2^n`. -/
theorem satCircuit_floor_sandwich24 (n : Nat) :
    1 ≤ ⌊satCircuit n⌋₊ ∧ ⌊satCircuit n⌋₊ ≤ 2 ^ n :=
  ⟨TierC22.satCircuit_floor_pos22 n, TierC15.satCircuit_floor_le n⟩

/-- The candidate is never the zero function (TierC24, replayed). -/
theorem satCircuit_ne_zero24 : satCircuit ≠ fun _ => (0 : ℝ) :=
  TierC23.satCircuit_ne_zero23

/-- NEW DISCHARGE: the Mint56 normalized acceptance probability of the
    candidate is strictly positive — the all-true assignment carries
    mass `2^{-n} > 0`. -/
theorem accProb_sat_pos24 (n : Nat) :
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
theorem accProb_sat_le_one24 (n : Nat) :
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

section FirstNonVacuous

/-- NEW DISCHARGE AT TIER24: the first non-vacuous level. At `n = 3` the
    only clause triple is `(0,1,2)` (sum `3`), falsifying exactly the
    all-false assignment, so the brute count is `8 - 1 = 7`. -/
theorem bruteAccept_satPred_three24 : bruteAccept (satPred 3) = 7 := by decide

/-- Hence `satCircuit 3 = 7`, strictly below the full cube `2^3 = 8`. -/
theorem satCircuit_three24 : satCircuit 3 = 7 := by
  show ((bruteAccept (satPred 3) : ℕ) : ℝ) = 7
  rw [bruteAccept_satPred_three24]
  norm_num

/-- NEW DISCHARGE AT TIER24: at `n = 4` the only clause triple summing to
    `4` is `(0,1,3)`, falsifying exactly the two assignments with
    `x 0 = x 1 = x 3 = false` (`x 2` free), so the count is `16 - 2 = 14`. -/
theorem bruteAccept_satPred_four24 : bruteAccept (satPred 4) = 14 := by decide

/-- Hence `satCircuit 4 = 14`. -/
theorem satCircuit_four24 : satCircuit 4 = 14 := by
  show ((bruteAccept (satPred 4) : ℕ) : ℝ) = 14
  rw [bruteAccept_satPred_four24]
  norm_num

/-- NEW DISCHARGE AT TIER24: for every `n ≥ 3` the all-false assignment is
    rejected — the triple `(0, 1, n-1)` sums to `n` and has all three
    coordinates false. So the candidate is never the full cube above
    level 2. -/
theorem satPred_allFalse24 {n : Nat} (hn : 3 ≤ n) :
    satPred n (fun _ => false) = false := by
  rw [satPred, decide_eq_false_iff_not]
  intro h
  have hsum : (0 : Nat) + 1 + (n - 1) = n := by omega
  have hcon := h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 1, by omega⟩
    (by show (0 : Nat) < 1; norm_num)
    (by show (1 : Nat) < n - 1; omega) hsum
  simp at hcon

/-- NEW DISCHARGE AT TIER24: the brute count is strictly below the cube
    size for every `n ≥ 3` (strict sum comparison at the all-false point). -/
theorem bruteAccept_lt_two_pow24 {n : Nat} (hn : 3 ≤ n) :
    bruteAccept (satPred n) < 2 ^ n := by
  unfold bruteAccept
  have hsum1 : (∑ _x : Cube n, (1 : Nat)) = 2 ^ n := by simp [Cube]
  rw [← hsum1]
  apply Finset.sum_lt_sum
  · intro x _
    split_ifs <;> norm_num
  · refine ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    rw [satPred_allFalse24 hn]
    norm_num

/-- The candidate is strictly below `2^n` for `n ≥ 3`. -/
theorem satCircuit_lt_pow24 {n : Nat} (hn : 3 ≤ n) :
    satCircuit n < (2 : ℝ) ^ n := by
  show ((bruteAccept (satPred n) : ℕ) : ℝ) < (2 : ℝ) ^ n
  have h := bruteAccept_lt_two_pow24 hn
  have h2 : ((bruteAccept (satPred n) : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [h3] at h2
  exact h2

/-- NEW DISCHARGE AT TIER24: the normalized candidate mass is `< 1` for
    `n ≥ 3` (complementing TierC23's `(0,1]` bounds). -/
theorem accProb_sat_lt_one24 {n : Nat} (hn : 3 ≤ n) :
    FrontierB3bMint.Mint56.accProb n (satPred n) < 1 := by
  unfold FrontierB3bMint.Mint56.accProb
  apply (div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
  exact satCircuit_lt_pow24 hn

/-- NEW DISCHARGE AT TIER24: the exact probability threshold — the
    candidate is the full cube (`accProb = 1`) exactly below level 3. -/
theorem accProb_sat_eq_one_iff24 (n : Nat) :
    FrontierB3bMint.Mint56.accProb n (satPred n) = 1 ↔ n < 3 := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hlt := accProb_sat_lt_one24 hn
    linarith
  · intro hn
    unfold FrontierB3bMint.Mint56.accProb
    have h := satCircuit_lt_three24 hn
    have h2 : ((bruteAccept (satPred n) : ℕ) : ℝ) = (2 : ℝ) ^ n := h
    show ((bruteAccept (satPred n) : ℕ) : ℝ) / (2 : ℝ) ^ n = 1
    rw [h2]
    exact div_self (by positivity)

/-- … and the exact value at level 3: `accProb 3 (satPred 3) = 7/8`. -/
theorem accProb_sat_three24 :
    FrontierB3bMint.Mint56.accProb 3 (satPred 3) = 7 / 8 := by
  unfold FrontierB3bMint.Mint56.accProb
  rw [bruteAccept_satPred_three24]
  norm_num

/-- NEW DISCHARGE AT TIER24: the Mint56 Monte-Carlo variance bound at the
    candidate (`mc_variance_le`), hence the randomized arm's variance
    conjunct holds at `satPred`. -/
theorem variance_sat24 (n : Nat) :
    FrontierB3bMint.Mint56.SingleSampleVarianceLE n (satPred n) :=
  FrontierB3bMint.Mint56.mc_variance_le n (satPred n)

/-- NEW DISCHARGE AT TIER24: single-sample unbiasedness at the candidate. -/
theorem unbiased_sat24 (n : Nat) :
    FrontierB3bMint.Mint56.SingleSampleUnbiased n (satPred n) :=
  FrontierB3bMint.Mint56.mc_unbiased n (satPred n)

end FirstNonVacuous

section Monotone

/-- NEW DISCHARGE AT TIER24: `satPred` is upward-closed (monotone in the
    cube order): every clause is a positive disjunction, so flipping a
    coordinate from false to true never destroys satisfaction. The
    candidate family is therefore a monotone Boolean function family. -/
theorem satPred_mono24 {n : Nat} {x y : Cube n}
    (hxy : ∀ i, x i = true → y i = true) (hx : satPred n x = true) :
    satPred n y = true := by
  simp only [satPred, decide_eq_true_eq] at hx ⊢
  intro i j k hij hjk hsum
  obtain h | h | h := hx i j k hij hjk hsum
  · exact Or.inl (hxy i h)
  · exact Or.inr (Or.inl (hxy j h))
  · exact Or.inr (Or.inr (hxy k h))

/-- Corollary: the all-true assignment satisfies at every level
    (the top of the upward-closed family) — re-deriving TierC23
    positivity from monotonicity as a consistency check. -/
theorem satPred_allTrue24 (n : Nat) : satPred n (fun _ => true) = true := by
  simp [satPred]

end Monotone

section Heredity

/-- The sharp field transfers to every `G`-computed estimator
    (TierC24, replayed): non-membership is presentation-independent. -/
theorem sharp24_imp_neq (G : (Nat → ℝ) → Prop) (hSharp : TierC24Sharp G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  TierC23.sharp23_imp_neq G hSharp est hEst

/-- NEW DISCHARGE AT TIER24: SUBCLASS HEREDITY — sharpness is downward
    hereditary in the class. If `G'` is pointwise weaker than `G`
    (`G' ⊆ G`) and `G` does not compute the candidate, neither does
    `G'`. -/
theorem sharp24_imp_subclass (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hSharp : TierC24Sharp G) :
    TierC24Sharp G' :=
  fun h => hSharp (hsub _ h)

/-- HEREDITY IS EXACT: `TierC24Sharp G` iff sharpness holds at every
    subclass of `G` (the backward direction is the reflexive subclass
    `G' = G`). -/
theorem sharp24_iff_all_subclasses (G : (Nat → ℝ) → Prop) :
    TierC24Sharp G ↔
      ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC24Sharp G' :=
  ⟨fun hSharp G' hsub => sharp24_imp_subclass G G' hsub hSharp,
   fun h => h G (fun _ hx => hx)⟩

end Heredity

section ChainDischarge

/-- THE CITED CHAIN, DISCHARGED AS WRITTEN (replay of TierC24):
    Mint56's `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`)
    is inhabited by the identity pair. CALIBRATION: this Prop as written
    carries only "some embedding is invertible" — no poly-time bound, no
    hardness, no counting content — so this inhabitant does NOT establish
    Valiant's #SAT theorem. It discharges the formal consumption sites
    and isolates the genuine #P content in the named `TierC24Sharp G`. -/
theorem cnfChain_inhabited : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC23.cnfChain_inhabited

end ChainDischarge

section Wiring

/-- Consumption (discharged): the named sharp conjunct (TierC24 field)
    gives tied hardness of the candidate. -/
theorem sharp24_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC24Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC23.sharp23_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp24_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC24Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC23.sharp23_imp_circuitCountTiedHardness_sat K G hSharp

/-- The genuine instance at the candidate exhibit. -/
theorem sharp24_imp_genuine_instance_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC24Sharp G) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass G) :=
  TierC23.sharp23_imp_genuine_instance_sat K G hSharp

/-- FULL HARDNESS-WITNESS ASSEMBLY: sharp field + the discharged chain
    witness together give tied hardness and the chain citation, with NO
    remaining chain hypothesis. -/
theorem consume_all_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC24Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  TierC23.consume_all_sat K G hSharp

/-- Trichotomy composition at the candidate exhibit (randomized and
    DET-ADD arms still named hypotheses). -/
theorem trichotomy_sat (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC24Sharp G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC23.trichotomy_sat K ε G hSharp hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`, TierC24): tied hardness under
    the runtime model reflects the named field. -/
theorem tiedHardness_imp_sharp24_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC24Sharp G :=
  TierC23.tiedHardness_imp_sharp23_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`): the named field is exactly
    tied hardness of the candidate under the binary runtime model. -/
theorem sharp24_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC24Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC23.sharp23_iff_tiedHardness_sat K hK G

end Wiring

section Honesty

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` is honest
    for every `G` (TierC4, replayed). -/
theorem runtimeHonest24 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC23.runtimeHonest23 G

/-- HONESTY from the identification: `TierC24ID G` forces binary-runtime
    adequacy (TierC24 `id23_imp_adequate`). -/
theorem id24_imp_adequate (G : (Nat → ℝ) → Prop) (hID : TierC24ID G) :
    TierC4.BinaryRuntimeAdequate G :=
  TierC23.id23_imp_adequate G hID

/-- … the FP-easy majority count. -/
theorem id24_imp_adm (G : (Nat → ℝ) → Prop) (hID : TierC24ID G) :
    G TierC4.admCircuit :=
  TierC23.id23_imp_adm G hID

/-- … and the value-faithful witness `2^(n-1)`. -/
theorem id24_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC24ID G) :
    G TierC12.expEst :=
  TierC23.id23_imp_exp G hID

/-- HONESTY at the exhibited class: `BitProgClass` is binary-runtime
    adequate and its runtime is honest (TierC13, replayed). -/
theorem bitProgClass_honest24 : TierC3.TiedCostHonest
    (TierC4.runtimeOfClass BitProgClass) :=
  TierC23.bitProgClass_honest23

/-- Output-size discharge replayed: the candidate's bit-length is poly
    (TierC15 `satCircuit_bitLenPoly`), so hardness can only come from
    non-computability — which is exactly the named `TierC24Sharp G`. -/
theorem satCircuit_bitLenPoly24 : TierC4.BitLenPoly satCircuit :=
  TierC23.satCircuit_bitLenPoly23

/-- The pinned exponent-1 bound, replayed (witnesses the `1 ≤ K`
    reflection above). -/
theorem satCircuit_bitLen_le24 (n : Nat) :
    TierC4.bitLenOf satCircuit n ≤ 1 * (n + 1) ^ 1 :=
  TierC23.satCircuit_bitLen_le23 n

end Honesty

section Joint

/-- The joint gives the genuine separation shape: `G` contains the
    FP-easy majority count and does not contain the candidate. -/
theorem joint_separation_sat24 (G : (Nat → ℝ) → Prop) (hJoint : TierC24Joint G) :
    G TierC4.admCircuit ∧ ¬ G satCircuit :=
  TierC23.joint_separation_sat23 G hJoint

/-- The joint yields the trichotomy composition at the candidate
    exhibit. -/
theorem joint_trichotomy_sat24 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC24Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC23.joint_trichotomy_sat23 K ε G hJoint hRand hDet

/-- The joint sharp conjunct transfers to every `G`-estimator (via
    `sharp24_imp_neq`). -/
theorem joint_imp_neq24 (G : (Nat → ℝ) → Prop) (hJoint : TierC24Joint G)
    (est : Nat → ℝ) (hEst : G est) : est ≠ satCircuit :=
  sharp24_imp_neq G hJoint.2 est hEst

/-- The joint sharp conjunct is hereditary to every subclass of `G`,
    jointly with the identification projections. -/
theorem joint_imp_subclass_sharp24 (G G' : (Nat → ℝ) → Prop)
    (hsub : ∀ est, G' est → G est) (hJoint : TierC24Joint G) :
    TierC24Sharp G' :=
  sharp24_imp_subclass G G' hsub hJoint.2

end Joint

section Calibration

/-- CALIBRATION: the sharp conjunct alone is meaningless — it holds at
    the empty class (TierC24, replayed). -/
theorem sharp24_empty : TierC24Sharp TierC5.PEmpty :=
  TierC23.sharp23_empty

/-- … and tied hardness is inhabited at the empty class for the
    candidate too (TierC24, replayed). -/
theorem tiedHardness_empty24_sat (K : Nat) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass TierC5.PEmpty) :=
  TierC23.tiedHardness_empty23_sat K

/-- … but the empty class fails the identification package, so the
    joint — not the sharp conjunct alone — is the genuine residue. -/
theorem not_id24_empty : ¬ TierC24ID TierC5.PEmpty :=
  TierC23.not_id23_empty

theorem not_joint24_empty : ¬ TierC24Joint TierC5.PEmpty :=
  TierC23.not_joint23_empty

/-- The Mint56 absolute exact-arm field refutation at the exhibit,
    replayed (TierC24): the field is false for every estimator, so it
    cannot be the hardness face; `TierC24Sharp G` is the correct
    residue. -/
theorem not_exactCountingIsHardField_sat24 :
    ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit :=
  TierC23.not_exactCountingIsHardField_sat23

/-- Verdict record for TierC24: candidate + output-size discharges +
    small-level exact values + normalized-probability bounds + subclass
    heredity + candidate positivity + refutation of the absolute
    Mint56 exact-arm field + discharged chain witness + conditional
    hardness wiring (sharp → tied hardness → circuit-count hardness →
    trichotomy) + honesty wiring + reflection + three-way factorization
    + joint separation shape + presentation transfer. -/
theorem tierc24_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC24Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    TierC4.BitLenPoly satCircuit ∧
      satCircuit ≠ TierC4.admCircuit ∧
      (∀ n, 0 < satCircuit n) ∧
      satCircuit ≠ (fun _ : Nat => (0 : ℝ)) ∧
      (∀ {n : Nat}, n < 3 → satCircuit n = (2 : ℝ) ^ n) ∧
      (∀ n, 0 < FrontierB3bMint.Mint56.accProb n (satPred n) ∧
        FrontierB3bMint.Mint56.accProb n (satPred n) ≤ 1) ∧
      (TierC24Sharp G ↔
        ∀ G' : (Nat → ℝ) → Prop, (∀ est, G' est → G est) → TierC24Sharp G') ∧
      ¬ FrontierB3bMint.Mint56.ExactCountingIsHardField TierC15.satCircuit ∧
      G TierC4.admCircuit ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC24Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain ∧
      (TierC24Joint G ↔ TierC24ThreeWay G) ∧
      (∀ est, G est → est ≠ satCircuit) ∧
      (satCircuit 3 = 7 ∧ satCircuit 4 = 14) ∧
      (∀ n, 3 ≤ n → FrontierB3bMint.Mint56.accProb n (satPred n) < 1) ∧
      (∀ n, FrontierB3bMint.Mint56.accProb n (satPred n) = 1 ↔ n < 3) ∧
      (∀ n, FrontierB3bMint.Mint56.SingleSampleVarianceLE n (satPred n)) :=
  ⟨satCircuit_bitLenPoly24, TierC15.sat_ne_admCircuit, satCircuit_pos24,
   satCircuit_ne_zero24, fun hn => satCircuit_lt_three24 hn,
   fun n => ⟨accProb_sat_pos24 n, accProb_sat_le_one24 n⟩,
   sharp24_iff_all_subclasses G, not_exactCountingIsHardField_sat24,
   id24_imp_adm G hJoint.1,
   sharp24_imp_circuitCountTiedHardness_sat K G hJoint.2,
   joint_trichotomy_sat24 K ε G hJoint hRand hDet,
   sharp24_iff_tiedHardness_sat K hK G, cnfChain_inhabited,
   joint24_iff_threeWay G, joint_imp_neq24 G hJoint,
    ⟨satCircuit_three24, satCircuit_four24⟩,
    fun n hn => accProb_sat_lt_one24 hn,
    fun n => accProb_sat_eq_one_iff24 n, fun n => variance_sat24 n⟩

#print axioms cnfChain_inhabited
#print axioms sharp24_iff_sharp23
#print axioms id24_iff_id23
#print axioms joint24_iff_joint23
#print axioms joint24_imp_threeWay
#print axioms threeWay_imp_joint24
#print axioms joint24_iff_threeWay
#print axioms satPred_lt_three24
#print axioms bruteAccept_satPred_lt_three24
#print axioms satCircuit_lt_three24
#print axioms satCircuit_zero24
#print axioms satCircuit_two24
#print axioms satCircuit_one24
#print axioms satCircuit_natCast24
#print axioms satCircuit_nonneg24
#print axioms satCircuit_pos24
#print axioms satCircuit_le_pow24
#print axioms satCircuit_sandwich24
#print axioms satCircuit_floor_sandwich24
#print axioms satCircuit_ne_zero24
#print axioms accProb_sat_pos24
#print axioms accProb_sat_le_one24
#print axioms bruteAccept_satPred_three24
#print axioms satCircuit_three24
#print axioms bruteAccept_satPred_four24
#print axioms satCircuit_four24
#print axioms satPred_allFalse24
#print axioms bruteAccept_lt_two_pow24
#print axioms satCircuit_lt_pow24
#print axioms accProb_sat_lt_one24
#print axioms accProb_sat_eq_one_iff24
#print axioms accProb_sat_three24
#print axioms variance_sat24
#print axioms unbiased_sat24
#print axioms satPred_mono24
#print axioms satPred_allTrue24
#print axioms sharp24_imp_neq
#print axioms sharp24_imp_subclass
#print axioms sharp24_iff_all_subclasses
#print axioms sharp24_imp_tiedHardness_sat
#print axioms sharp24_imp_circuitCountTiedHardness_sat
#print axioms sharp24_imp_genuine_instance_sat
#print axioms consume_all_sat
#print axioms trichotomy_sat
#print axioms tiedHardness_imp_sharp24_sat
#print axioms sharp24_iff_tiedHardness_sat
#print axioms runtimeHonest24
#print axioms id24_imp_adequate
#print axioms id24_imp_adm
#print axioms id24_imp_exp
#print axioms bitProgClass_honest24
#print axioms satCircuit_bitLenPoly24
#print axioms satCircuit_bitLen_le24
#print axioms joint_separation_sat24
#print axioms joint_trichotomy_sat24
#print axioms joint_imp_neq24
#print axioms joint_imp_subclass_sharp24
#print axioms sharp24_empty
#print axioms tiedHardness_empty24_sat
#print axioms not_id24_empty
#print axioms not_joint24_empty
#print axioms not_exactCountingIsHardField_sat24
#print axioms tierc24_verdict

end Calibration

end TierC24

end FrontierTierC
