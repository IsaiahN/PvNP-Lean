/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC5 — the sharp index: the
  `SharpPHardCircuitCountP` hypothesis field is wired into TierC3's
  `CircuitCountTiedHardness` and `trichotomy_tied` from both sides, and
  the field's status is pinned: it is dischargeable only RELATIVE to the
  class parameter `P`, never absolutely.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field.
  TierC4 discharged the runtime model (`runtimeOfClass P`, honest and
  adequate), the bridge (`tiedCount_runtime_iff`), the `BitLenPoly`
  half for the circuit-count exhibit `admCircuit`, and the consumption
  of the single named field `SharpPHardCircuitCountP P := ¬ P admCircuit`
  into `genuine_instance` / `trichotomy_runtime`. This file attempts
  the field itself. What is discharged here:

  1. THE FIELD AS STATED (`SharpPHardCircuitCountP P := ¬ P admCircuit`,
     alias of TierC4's field, `sharpP_iff_tierc4` by `Iff.rfl`) AND ITS
     TWO DERIVED FACES:
     (a) FORWARD (consumption, discharged): `SharpP → TiedExactHardness
     admCircuit K (runtimeOfClass P)` for every `K`
     (`sharpP_imp_tiedHardness`, via TierC4 `tiedHardness_of_sharpP`),
     hence `SharpP → CircuitCountTiedHardness admCircuit K` — the
     existential wiring into TierC3's minimal sub-field
     (`circuitCountTiedHardness_of_sharpP`), the cited reduction-chain
     consumption site (`consume_chain_of_sharpP`), and the
     `trichotomy_tied` composition (`trichotomy_of_sharpP`,
     TierC2 restricted trichotomy over `PolyTimeClass (runtimeOfClass P) K`).
     (b) BACKWARD (reflection, discharged for `1 ≤ K`): tied hardness
     under the runtime model reflects the named field
     (`tiedHardness_imp_sharpP`, `sharpP_iff_tiedHardness` for
     `1 ≤ K`). The `1 ≤ K` padding is discharged from a pointwise
     bit-length bound at exponent 1 (`admCircuit_bitLen_le`, re-derived
     from TierC4's `admCircuit_floor_le`), NOT from the existential
     `BitLenPoly` (whose witness exponent is not pinned). So for the
     exhibit, `SharpP` is EXACTLY tied hardness at every `1 ≤ K` —
     the hypothesis is the whole content, isolated at a sharp index.
  2. MINT56 LINK (discharged): Mint56's `ExactCountingIsHardField` is
     CONTRADICTORY AS STATED (`exactField_false`: `est := adm` itself
     witnesses the exactness premise), hence it implies the named
     field (`exactField_imp_sharpP`, by ex falso), and the Mint56
     trichotomy consumption site stays available
     (`mint56_trichotomy_of_exactField`). Sharp-index moral: any
     hardness route through Mint56's ungated field is vacuous; the
     gated `SharpPHardCircuitCountP` is the non-vacuous form.
  3. WHY THE FIELD CANNOT BE DISCHARGED ABSOLUTELY (discharged
     calibration): the empty class `PEmpty := fun _ => False`
     satisfies `SharpP` AND `BinaryRuntimeAdequate` AND tied hardness
     AND the full trichotomy composition
     (`sharpP_empty`, `adequate_empty`, `tiedHardness_empty`,
     `trichotomy_empty`, `tierc5_verdict`). So "SharpP holds" is
     trivially inhabited by a degenerate class — its content is
     entirely the identification of `P` with the genuine poly-time TM
     class. Conversely the singleton class contains `admCircuit`, so
     `SharpP` is a REAL restriction on classes
     (`not_sharpP_singleton`). The irreducible named sub-field is
     therefore the JOINT ("`P` is the genuine poly-time class" ∧
     `SharpPHardCircuitCountP P`), i.e. settled #P-hardness of
     circuit counting (Valiant 1979 / #SAT) — cited, never inhabited
     here. No P=NP / P!=NP claim. No existing FrontierB3bMint artefact
     is edited.
-/
import FrontierTierC4

namespace FrontierTierC

namespace TierC5

open FrontierTierC.TierC3
open FrontierTierC.TierC4
open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section SharpField

/-- The field as attempted, as stated: `SharpPHardCircuitCountP P := ¬ P
    admCircuit` for the circuit-count exhibit `admCircuit` — the settled
    #P-hardness fact relative to the class parameter `P`. -/
def SharpPHardCircuitCountP (P : (Nat → ℝ) → Prop) : Prop :=
  ¬ P TierC4.admCircuit

/-- Alias record: TierC5's field is definitionally TierC4's. -/
theorem sharpP_iff_tierc4 (P : (Nat → ℝ) → Prop) :
    SharpPHardCircuitCountP P ↔ TierC4.SharpPHardCircuitCountP P :=
  Iff.rfl

end SharpField

/-! ## Forward: consumption of the named field (discharged) -/

/-- CONSUMPTION: `SharpP` gives tied hardness for the exhibit, at every
    exponent `K` (TierC4 `tiedHardness_of_sharpP` across the alias). -/
theorem sharpP_imp_tiedHardness (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P) :
    TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass P) :=
  TierC4.tiedHardness_of_sharpP K P (show TierC4.SharpPHardCircuitCountP P from hSharp)

/-- WIRING INTO TierC3's minimal sub-field: `SharpP → CircuitCountTiedHardness
    admCircuit K`, with witness the binary runtime model. -/
theorem circuitCountTiedHardness_of_sharpP (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  ⟨TierC4.runtimeOfClass P, TierC4.genuine_instance K P
    (show TierC4.SharpPHardCircuitCountP P from hSharp)⟩

/-- Chain consumption site: `SharpP` + the cited Maj-padding reduction
    chain are carried together; neither is inhabited. -/
theorem consume_chain_of_sharpP (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨circuitCountTiedHardness_of_sharpP K P hSharp, hChain⟩

/-- Composition: `SharpP` + randomized arm + DET-ADD open arm give the
    restricted trichotomy, via TierC3 `trichotomy_tied` on the genuine
    instance. -/
theorem trichotomy_of_sharpP (K : Nat) (ε : Nat → ℝ) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε) (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass P) K) :=
  TierC3.trichotomy_tied TierC4.admCircuit K ε (TierC4.runtimeOfClass P)
    (TierC4.genuine_instance K P (show TierC4.SharpPHardCircuitCountP P from hSharp))
    hRand hDet

/-! ## Backward: reflection of tied hardness (discharged for 1 ≤ K) -/

/-- Pointwise bit-length bound at exponent 1 (re-derived from TierC4's
    `admCircuit_floor_le`): pins the witness exponent so the padding
    `1 ≤ K` below is available (the existential `BitLenPoly` alone
    does not pin it). -/
theorem admCircuit_bitLen_le (n : Nat) :
    TierC4.bitLenOf TierC4.admCircuit n ≤ 1 * (n + 1) ^ 1 := by
  have hle : Nat.log 2 ⌊TierC4.admCircuit n⌋₊ ≤ n := by
    have h1 : Nat.log 2 ⌊TierC4.admCircuit n⌋₊ ≤ Nat.log 2 (2 ^ n) :=
      Nat.log_mono_right (TierC4.admCircuit_floor_le n)
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    exact h1
  unfold TierC4.bitLenOf
  have h3 : n + 1 ≤ 1 * (n + 1) ^ 1 := by
    rw [one_mul, pow_one]
  omega

/-- REFLECTION: tied hardness under the runtime model reflects `SharpP`
    (for `1 ≤ K`): if `P admCircuit` held, `admCircuit` with the exponent-1
    bit-length bound is a tied witness at `K`. -/
theorem tiedHardness_imp_sharpP (K : Nat) (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass P)) :
    SharpPHardCircuitCountP P := by
  intro hP
  apply hHard
  refine ⟨TierC4.admCircuit, 1, ?_, fun _ => rfl⟩
  intro n
  rw [TierC4.runtimeOfClass_of_P P TierC4.admCircuit hP n]
  have hpow : (n + 1) ^ 1 ≤ (n + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.le_add_left 1 n) hK
  have hb := admCircuit_bitLen_le n
  omega

/-- THE INDEX (discharged iff for `1 ≤ K`): `SharpP` is exactly tied
    hardness of the exhibit under the binary runtime model. The field
    is the whole content; nothing else remains. -/
theorem sharpP_iff_tiedHardness (K : Nat) (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop) :
    SharpPHardCircuitCountP P ↔
      TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass P) :=
  ⟨sharpP_imp_tiedHardness K P, tiedHardness_imp_sharpP K hK P⟩

/-! ## Mint56 link: the ungated field is contradictory (discharged) -/

/-- Mint56's `ExactCountingIsHardField` is empty as stated: `adm` itself
    witnesses the exactness premise — the field is never inhabited for
    any `adm`, which is why hardness must be gated a class. -/
theorem exactField_false (adm : Nat → ℝ) :
    FrontierB3bMint.Mint56.ExactCountingIsHardField adm → False :=
  fun h => h adm ⟨0, True.intro, fun _ => rfl⟩

/-- The ungated field implies the named field (vacuously, by the
    contradiction above): Sharp-index wiring, discharged. -/
theorem exactField_imp_sharpP (P : (Nat → ℝ) → Prop)
    (hExact : FrontierB3bMint.Mint56.ExactCountingIsHardField TierC4.admCircuit) :
    SharpPHardCircuitCountP P :=
  (exactField_false TierC4.admCircuit hExact).elim

/-- Mint56 trichotomy consumption site (cited fields, never inhabited
    as a triple from genuine premises). -/
theorem mint56_trichotomy_of_exactField (K : Nat) (ε : Nat → ℝ)
    (hExact : FrontierB3bMint.Mint56.ExactCountingIsHardField TierC4.admCircuit)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε) (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierB3bMint.Mint56.Trichotomy TierC4.admCircuit K ε :=
  FrontierB3bMint.Mint56.trichotomy_consume_fields TierC4.admCircuit K ε hExact hRand hDet

/-! ## Calibration: `SharpP` holds exactly relative to `P` (discharged) -/

/-- The empty class: no estimator is poly-time. SharpP AND adequacy
    hold vacuously — the field's content is all in the identification
    of `P`; discharging it absolutely is meaningless. -/
def PEmpty : (Nat → ℝ) → Prop := fun _ => False

/-- The empty class escapes the named field (discharged). -/
theorem sharpP_empty : SharpPHardCircuitCountP PEmpty :=
  fun h => h

/-- … and it is also adequate (vacuously). -/
theorem adequate_empty : TierC4.BinaryRuntimeAdequate PEmpty :=
  fun _ hP => hP.elim

/-- Tied hardness of any `adm` under the empty class: discharge via
    `SharpP` (generalizes: with `PEmpty` the runtime is `bitLen + 2^n`
    for every estimator, so the `2^n` branch kills every poly bound). -/
theorem tiedHardness_empty (adm : Nat → ℝ) (K : Nat) :
    TierC3.TiedExactHardness adm K (TierC4.runtimeOfClass PEmpty) := by
  intro h
  obtain ⟨est, c, hcost, hexact⟩ := h
  have hest : est = adm := funext hexact
  rw [hest] at hcost
  obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
  have hnotP : ¬ PEmpty adm := fun hP => hP
  exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
    (TierC4.runtimeOfClass_ge_two_pow_of_notP PEmpty adm hnotP n)))

/-- The singleton class contains the exhibit, so it FAILS the field:
    `SharpP` is a genuine restriction on the space of classes, not a
    contradiction and not a tautology. -/
theorem not_sharpP_singleton :
    ¬ SharpPHardCircuitCountP (fun est => est = TierC4.admCircuit) :=
  fun h => h rfl

/-- Verdict record for TierC5: the exhibit's tied hardness is inhabited
    at the pinned binary runtime model modulo the named field (forward),
    and the field is calibration-sharp (reflection + empty-class
    inhabitation + singleton failure). -/
theorem tierc5_verdict (K : Nat) (P : (Nat → ℝ) → Prop)
    (hSharp : SharpPHardCircuitCountP P) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass P) :=
  ⟨circuitCountTiedHardness_of_sharpP K P hSharp, sharpP_imp_tiedHardness K P hSharp⟩

#print axioms sharpP_iff_tierc4
#print axioms sharpP_imp_tiedHardness
#print axioms circuitCountTiedHardness_of_sharpP
#print axioms consume_chain_of_sharpP
#print axioms trichotomy_of_sharpP
#print axioms admCircuit_bitLen_le
#print axioms tiedHardness_imp_sharpP
#print axioms sharpP_iff_tiedHardness
#print axioms exactField_false
#print axioms exactField_imp_sharpP
#print axioms mint56_trichotomy_of_exactField
#print axioms sharpP_empty
#print axioms adequate_empty
#print axioms tiedHardness_empty
#print axioms not_sharpP_singleton
#print axioms tierc5_verdict

end TierC5

end FrontierTierC
