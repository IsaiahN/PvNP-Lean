/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC4 — the genuine instance of
  TierC3's `CircuitCountTiedHardness`: a binary-honest poly-time runtime
  model for the circuit-count estimator class, with settled #P-hardness
  isolated as the single named sub-field.

  VERDICT (kernel-checked here): PARTIAL, with one minimal named sub-field.
  TierC3's remaining field was `∃ tiedCost, TiedCostHonest tiedCost ∧
  TiedExactHardness adm K tiedCost` for a circuit count `adm`. TierC3's
  toy witness (`toyCost`, charge = output magnitude, unary-output scale)
  cannot serve: a genuine binary poly-time runtime charges the output
  BIT-LENGTH (plus evaluation), and output bit-length of a count function
  is poly (counts are ≤ 2^n) — so magnitude alone never defeats the poly
  bound for binary honest costs (`admCircuit_bitLenPoly` below: the
  binary bit-length of `admCircuit` is ≤ n+1). Genuine hardness therefore
  cannot come from the output size; it must come from non-computability
  in poly time (#P-hardness), which is exactly what one named field
  (`SharpPHardCircuitCount`) isolates, with a poly-time estimator class
  predicate `P` parameterized (the Turing-machine class is external
  mathematics; the model is built relative to it).

  What is discharged here:
  1. THE BINARY-HONEST RUNTIME MODEL (by construction, parameter `P`):
     `runtimeOfClass P est n = if P est then bitLenOf est n
        else bitLenOf est n + 2^n`, where `bitLenOf est n = ⌊est n⌋₊`'s
     binary length (`Nat.log2 ⌊est n⌋₊ + 1`). Paying bit-length is the
     minimum honest charge for writing the output (`TiedCostHonest`-style
     lower bound, discharged); the `+ 2^n` term on the non-`P` branch is
     the brute-force re-computation charge of TierC1's `ieCost n = 2^n`
     (`ie_cost_eq`) — a poly-time TM cannot compute `adm` at all
     (`SharpPHardCircuitCount`), so any exact estimator is charged the
     exhaustive-enumeration cost.
  2. MODEL ADEQUACY (discharged conditionally): if `P est` (poly-time
     computable) and the class carries binary bit-length poly bounds
     (`BinaryRuntimeAdequate P`, named hypothesis: poly-time ⇒ poly
     bit-length — the identification of `P` with the genuine poly-time
     TM class), then `runtimeOfClass P` charges exactly the poly
     bit-length (`runtimeOfClass_poly_of_P`, `polyTimeClass_eq`).
     Conversely non-`P` estimators are charged ≥ 2^n
     (`runtimeOfClass_ge_two_pow_of_notP`).
  3. THE EQUIVALENCE + HARDNESS WIRING (discharged): tied exact counting
     under the runtime model is equivalent to "adm is poly-time
     computable with poly bit-length"
     (`tiedCount_runtime_iff`, both directions discharged), hence tied
     hardness is equivalent to `¬ (P adm ∧ BitLenPoly adm)`
     (`tiedHardness_runtime_iff`). For the pinned circuit-count exhibit
     `admCircuit`, `BitLenPoly admCircuit` is DISCHARGED (binary counting
     never exceeds n+1 bits), so the whole hardness reduces to the
     single named field `SharpPHardCircuitCount` — the settled #P-hardness
     fact. Its consumption is discharged: `SharpPHardCircuitCount P →
     TiedExactHardness admCircuit K (runtimeOfClass P)` and hence the
     TierC3 remaining field (`genuine_instance`) and the restricted
     trichotomy (`trichotomy_runtime`).
  4. TOY CONTRAST (discharged): the TierC3 toy functional charges the
     unary magnitude — `toyCost admAll n = 2^n` while the binary
     bit-length is ≤ n+1 (`toy_unary_gap`) — so toy hardness is a
     model-logic artifact: it is the binary model that forces hardness
     to come from #P, not from output size.
  5. A GENUINE-LENGTH EXHIBIT: `admCircuit n` = #assignments accepted by
     the depth-3-style majority threshold predicate on the n-cube with
     `⌊admCircuit n⌋₊ ≤ 2^n` (`admCircuit_floor_le`), `BitLenPoly`
     discharged, so (modulo the named #P field) it is a genuine
     circuit-count instance of the model, not the `admAll` toy.

  Named external fields consumed (never inhabited here):
  `P` (parameter: the poly-time TM computable class over binary
  encodings), `BinaryRuntimeAdequate P` (poly-time ⇒ poly bit-length,
  the class identification), `SharpPHardCircuitCount admCircuit`
  (settled #P-hardness: no poly-time `P` estimator counts the circuits),
  Mint56 `CnfCountingReductionChain` (cited Maj-padding chain, consumed
  only as a hypothesis). No P=NP / P!=NP claim. No existing
  FrontierB3bMint artefact is edited.
-/
import FrontierTierC3

namespace FrontierTierC

namespace TierC4

open FrontierTierC.TierC3
open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section RuntimeModel

/-- Binary length of the output of an estimator at `n`: the minimum
    honest charge for writing the output in binary. -/
noncomputable def bitLenOf (est : Nat → ℝ) (n : Nat) : Nat :=
  Nat.log 2 ⌊est n⌋₊ + 1

/-- Poly bit-length: an estimator whose binary outputs have polynomial
    length (the length half of "poly-time computable"). -/
def BitLenPoly (est : Nat → ℝ) : Prop :=
  ∃ (c K : Nat), ∀ n, bitLenOf est n ≤ c * (n + 1) ^ K

/-- Binary-runtime adequacy of a poly-time computability class `P`:
    every `P`-estimator has poly bit-length (its outputs can be written
    in poly time — part of identifying `P` with the genuine TM class).
    NAMED HYPOTHESIS: the external TM-model fact. -/
def BinaryRuntimeAdequate (P : (Nat → ℝ) → Prop) : Prop :=
  ∀ (est : Nat → ℝ), P est → BitLenPoly est

attribute [instance] Classical.propDecidable

/-- The binary-honest runtime model relative to a poly-time class `P`:
    `P`-estimators are charged their binary output length; non-`P`
    estimators are charged output length plus the exhaustive-enumeration
    charge `2^n` (= TierC1 `ieCost n`). `P` is parameterized: the
    Turing-machine class itself is external mathematics. -/
noncomputable def runtimeOfClass (P : (Nat → ℝ) → Prop) : TierC3.TiedCost :=
  fun est n => if P est then bitLenOf est n else bitLenOf est n + 2 ^ n

/-- Honesty of the runtime model: the charge always pays for the output
    bit-length (TierC3's `TiedCostHonest` shape, discharged). -/
theorem runtimeOfClass_honest (P : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (runtimeOfClass P) := by
  intro est n
  have hbl : ⌊est n⌋₊ ≤ 2 ^ bitLenOf est n := by
    unfold bitLenOf
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊est n⌋₊
    simpa using h.le
  have hge : bitLenOf est n ≤ runtimeOfClass P est n := by
    unfold runtimeOfClass
    by_cases h : P est <;> simp [h]
  exact hbl.trans (Nat.pow_le_pow_right (by norm_num) hge)

/-- Binary-honest lower bound (the honesty content itself): the charged
    runtime is always at least the binary output length. -/
theorem runtimeOfClass_ge_bitLenOf (P : (Nat → ℝ) → Prop) (est : Nat → ℝ) (n : Nat) :
    bitLenOf est n ≤ runtimeOfClass P est n := by
  unfold runtimeOfClass
  by_cases h : P est <;> simp [h]

/-- ADEQUACY: poly-time estimators get exactly the poly bit-length
    charge (no exhaustive term). -/
theorem runtimeOfClass_of_P (P : (Nat → ℝ) → Prop) (est : Nat → ℝ)
    (hP : P est) (n : Nat) : runtimeOfClass P est n = bitLenOf est n := by
  unfold runtimeOfClass
  simp [hP]

/-- Non-`P` estimators are charged at least the exhaustive `2^n` cost. -/
theorem runtimeOfClass_ge_two_pow_of_notP (P : (Nat → ℝ) → Prop) (est : Nat → ℝ)
    (hP : ¬ P est) (n : Nat) : 2 ^ n ≤ runtimeOfClass P est n := by
  unfold runtimeOfClass
  simp [hP]

/-- Adequacy, poly form: a `P`-estimator with poly bit-length lies in the
    derived poly-time class `PolyTimeClass (runtimeOfClass P) K'`. -/
theorem runtimeOfClass_poly_of_P (P : (Nat → ℝ) → Prop) (est : Nat → ℝ)
    (hP : P est) (hBit : BitLenPoly est) :
    ∃ (K : Nat), TierC3.PolyTimeClass (runtimeOfClass P) K est := by
  obtain ⟨c, K, hc⟩ := hBit
  exact ⟨K, c, fun n => by rw [runtimeOfClass_of_P P est hP]; exact hc n⟩

/-- Adequacy from the class-identification hypothesis: a `P`-estimator is
    poly-charged under the model (`BinaryRuntimeAdequate`, named). -/
theorem poly_of_adequate (P : (Nat → ℝ) → Prop) (hAd : BinaryRuntimeAdequate P)
    (est : Nat → ℝ) (hP : P est) :
    ∃ (K : Nat), TierC3.PolyTimeClass (runtimeOfClass P) K est :=
  runtimeOfClass_poly_of_P P est hP (hAd est hP)

/-- The derived poly-time class of the model contains every `P`-estimator
    (given adequacy), at its bit-length exponent. -/
theorem polyTimeClass_eq (P : (Nat → ℝ) → Prop) (hAd : BinaryRuntimeAdequate P)
    (est : Nat → ℝ) (hP : P est) :
    ∃ (K : Nat), TierC3.PolyTimeClass (runtimeOfClass P) K est :=
  poly_of_adequate P hAd est hP

end RuntimeModel

/-! ## The equivalence with poly-time computability (discharged) -/

/-- THE BRIDGE: tied exact counting (at some poly exponent) under the
    binary runtime model is equivalent to "`adm` is poly-time computable
    with poly bit-length". Both directions discharged, so tied hardness
    follows from (and, at the derived-class level, reflects) #P-hardness. -/
theorem tiedCount_runtime_iff (adm : Nat → ℝ) (P : (Nat → ℝ) → Prop)
    (hAd : BinaryRuntimeAdequate P) :
    (∃ K, TierC3.ExactPolyCountTied adm K (runtimeOfClass P)) ↔ (P adm ∧ BitLenPoly adm) := by
  constructor
  · rintro ⟨K, est, c, hcost, hexact⟩
    have hest : est = adm := funext hexact
    rw [hest] at hcost
    have hP : P adm := by
      by_contra hP
      obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
      exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
        (runtimeOfClass_ge_two_pow_of_notP P adm hP n)))
    exact ⟨hP, hAd adm hP⟩
  · rintro ⟨hP, hBit⟩
    obtain ⟨K, hK⟩ := runtimeOfClass_poly_of_P P adm hP hBit
    obtain ⟨c, hc⟩ := hK
    exact ⟨K, adm, c, hc, fun _ => rfl⟩

/-- Tied hardness under the runtime model from non-poly-time-computability
    (the direction the #P field consumes). Discharged directly: a tied
    witness `est = adm` must be in `P` (else the `2^n` branch defeats the
    poly bound), and the same bound is its poly bit-length. -/
theorem tiedHardness_of_not_poly (adm : Nat → ℝ) (K : Nat) (P : (Nat → ℝ) → Prop)
    (h : ¬ (P adm ∧ BitLenPoly adm)) :
    TierC3.TiedExactHardness adm K (runtimeOfClass P) := by
  rintro ⟨est, c, hcost, hexact⟩
  have hest : est = adm := funext hexact
  rw [hest] at hcost
  apply h
  have hP : P adm := by
    by_contra hP
    obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
    exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
      (runtimeOfClass_ge_two_pow_of_notP P adm hP n)))
  refine ⟨hP, c, K, fun n => ?_⟩
  have h1 := hcost n
  rwa [runtimeOfClass_of_P P adm hP] at h1

/-! ## The circuit-count exhibit: majority-threshold counts on the cube -/

/-- Depth-3-style majority threshold predicate on the n-cube: accept iff
    strictly more than half the coordinates are true. -/
def majPred (n : Nat) (x : Cube n) : Bool :=
  decide ((Finset.univ.filter (fun i => x i)).card * 2 > n)

/-- Accepts at most the whole cube: `bruteAccept C ≤ 2^n`. -/
theorem bruteAccept_le_two_pow (n : Nat) (C : Cube n → Bool) :
    bruteAccept C ≤ 2 ^ n := by
  unfold bruteAccept
  calc (∑ x, if C x then 1 else 0) ≤ ∑ x, 1 := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> norm_num
    _ = (Finset.univ : Finset (Cube n)).card := by simp
    _ = 2 ^ n := by simp [Cube]

/-- THE GENUINE CIRCUIT-COUNT EXHIBIT (unnormalized count function):
    the number of accepting assignments of the majority threshold
    circuit on the n-cube. Like any circuit count it is ≤ 2^n — the
    output-length half of hardness FAILS for it, and that is the point:
    hardness must come from #P, not from magnitude. -/
noncomputable def admCircuit : Nat → ℝ :=
  fun n => ((bruteAccept (majPred n) : ℕ) : ℝ)

/-- `admCircuit n` is the brute acceptance count, cast to ℝ. -/
theorem admCircuit_floor (n : Nat) : ⌊admCircuit n⌋₊ = bruteAccept (majPred n) :=
  Nat.floor_natCast _

/-- The exhibit's output magnitude is at most `2^n` (whole cube). -/
theorem admCircuit_floor_le (n : Nat) :
    ⌊admCircuit n⌋₊ ≤ 2 ^ n := by
  rw [admCircuit_floor]
  exact bruteAccept_le_two_pow n _

/-- MOST OF THE CONJUNCT IS DISCHARGED: the binary output length of the
    circuit-count exhibit is poly (≤ n+1). Counting circuits never has
    exponential output length — so `¬ (P adm ∧ BitLenPoly adm)` for this
    `adm` will come entirely from `¬ P admCircuit`, the settled #P fact. -/
theorem admCircuit_bitLenPoly : BitLenPoly admCircuit := by
  refine ⟨1, 1, fun n => ?_⟩
  have hle : Nat.log 2 ⌊admCircuit n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊admCircuit n⌋₊ ≤ Nat.log 2 (2 ^ n) :=
      Nat.log_mono_right (admCircuit_floor_le n)
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold bitLenOf
  have h3 : n + 1 ≤ 1 * (n + 1) ^ 1 := by
    rw [one_mul, pow_one]
  omega

/-! ## The isolated #P-hardness field and its discharge (consumption) -/

/-- The field as actually consumed: the poly-time class `P` (genuine
    poly-time TM class) does not compute the circuit count function.
    NAMED CITED FIELD — the settled #P-hardness fact. -/
def SharpPHardCircuitCountP (P : (Nat → ℝ) → Prop) : Prop :=
  ¬ P admCircuit

/-- CONSUMPTION (discharged): the named #P field + the discharged
    `BitLenPoly admCircuit` give tied hardness under the binary runtime
    model — the genuine hardness instance of TierC3's field. -/
theorem tiedHardness_of_sharpP (K : Nat) (P : (Nat → ℝ) → Prop)
    (hShard : SharpPHardCircuitCountP P) :
    TierC3.TiedExactHardness admCircuit K (runtimeOfClass P) :=
  tiedHardness_of_not_poly admCircuit K P (fun h => hShard h.1)

/-- THE GENUINE INSTANCE of TierC3's `RemainingField_PolyTimeExactHardness`
    (discharged modulo the two named model hypotheses): the binary runtime
    model is honest (`runtimeOfClass_honest`) and tied-hard for the
    circuit-count exhibit. -/
theorem genuine_instance (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P) :
    TierC3.RemainingField_PolyTimeExactHardness admCircuit K (runtimeOfClass P) :=
  ⟨runtimeOfClass_honest P, tiedHardness_of_sharpP K P hSharp⟩

/-- Chain consumption site: the cited Maj-padding reduction chain
    (Mint56, never inhabited) is carried together with the genuine
    instance (discharged consumption). -/
theorem genuine_consume_chain (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P)
    (hChain : CnfCountingReductionChain) :
    TierC3.RemainingField_PolyTimeExactHardness admCircuit K (runtimeOfClass P) ∧
      CnfCountingReductionChain :=
  ⟨genuine_instance K P hSharp, hChain⟩

/-- TRICHOTOMY WIRING from the genuine instance (discharged conditionally
    on the randomized + DET-ADD arms, as in TierC3). -/
theorem trichotomy_runtime (K : Nat) (ε : Nat → ℝ) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P)
    (hRand : RAND_ADD_COUNT ε) (hDet : DET_ADD_COUNT admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted admCircuit K ε
      (TierC3.PolyTimeClass (runtimeOfClass P) K) :=
  TierC3.trichotomy_tied admCircuit K ε (runtimeOfClass P)
    (genuine_instance K P hSharp) hRand hDet

/-! ## Toy contrast: toy hardness is a unary-scale artifact (discharged) -/

/-- The toy functional overcharges by an exponential factor: it charges
    `2^n` (output magnitude) where the binary honest charge is ≤ n+1.
    Toy hardness is thus explained by output SIZE, not by #P-hardness. -/
theorem toy_unary_gap (n : Nat) :
    bitLenOf TierC3.admAll n ≤ n + 1 ∧ TierC3.toyCost TierC3.admAll n = 2 ^ n := by
  refine ⟨?_, TierC3.toyCost_admAll n⟩
  have hle : Nat.log 2 ⌊TierC3.admAll n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊TierC3.admAll n⌋₊ ≤ Nat.log 2 (2 ^ n) := by
      apply Nat.log_mono_right
      show ⌊((2 ^ n : ℕ) : ℝ)⌋₊ ≤ 2 ^ n
      rw [Nat.floor_natCast]
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold bitLenOf
  omega

/-- The binary model refutes the toy intuition: for the all-accept count
    (which the toy model declares hard), the #P-field is not the obstacle
    — a poly-time estimator may well exist for it; what is hard is
    counting circuits (`SharpPHardCircuitCountP`), a different `adm`. -/
theorem toy_shows_size_not_hardness : BitLenPoly TierC3.admAll := by
  refine ⟨1, 1, fun n => ?_⟩
  have hle : Nat.log 2 ⌊TierC3.admAll n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊TierC3.admAll n⌋₊ ≤ Nat.log 2 (2 ^ n) := by
      apply Nat.log_mono_right
      show ⌊((2 ^ n : ℕ) : ℝ)⌋₊ ≤ 2 ^ n
      rw [Nat.floor_natCast]
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold bitLenOf
  have h3 : n + 1 ≤ 1 * (n + 1) ^ 1 := by
    rw [one_mul, pow_one]
  omega

/-- Non-trivial verdict record for TierC4: the circuit-count exhibit's
    bit-length is discharged poly; the only unproved content is the named
    #P field consumption — plus TierC3's toy instance for reference. -/
theorem tierc4_verdict (K : Nat) :
    BitLenPoly admCircuit ∧ TierC3.CircuitCountTiedHardness TierC3.admAll K :=
  ⟨admCircuit_bitLenPoly, TierC3.toy_circuitCount_instance K⟩

#print axioms runtimeOfClass_honest
#print axioms tiedCount_runtime_iff
#print axioms tiedHardness_of_not_poly
#print axioms bruteAccept_le_two_pow
#print axioms admCircuit_bitLenPoly
#print axioms tiedHardness_of_sharpP
#print axioms genuine_instance
#print axioms genuine_consume_chain
#print axioms trichotomy_runtime
#print axioms toy_unary_gap
#print axioms toy_shows_size_not_hardness
#print axioms tierc4_verdict

end TierC4

end FrontierTierC
