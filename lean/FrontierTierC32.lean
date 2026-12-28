/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC32 — attempt MH11ID G / MH12ID G:
  the faithful-class identification step: is the exhibited Goedel class
  `G` of genuine poly-time programs EQUAL to `BitProgClass` as a class
  of functions, with `admCircuit` and `2^(n-1)` BOTH inside, and
  `satCircuit` OUTSIDE?

  VERDICT (kernel-checked here): REFUTED modulo one minimal named
  G-field `TierC32Adm G := G admCircuit` — the genuine-FP containment of
  majority counting (binomial DP; external). Reading (c) is proved:
  the joint reduces to identification alone modulo the sharp conjunct
  (`joint32_iff_id_of_sharp`), exactly as TierC11 reduced to
  `TierC11ID`. Reading (b)-style absence is proved: no class
  containing `admCircuit` can be `BitProgClass`
  (`adm32_refutes_id`). Reading (a) is discharged as calibration:
  the identification shape is inhabited at `BitProgClass` itself
  (`id32_self`), so the refutation is not a shape vacuity.

  WHY THIS REFUTES WHERE TIERC12 COMPATIBLY DID NOT: TierC12 refuted
  `ProgClass`-identification modulo `G (n ↦ 2^(n-1))` (poly-valuedness
  obstruction). `BitProgClass` (TierC13) escapes that obstruction —
  it *contains* `expEst` by construction (`pow2 (pred id)`) — but it
  *excludes* `admCircuit` by the TierC14 parity invariant
  (`not_bitProgClass_admCircuit`): the `BitProg` language has
  eventually-constant parity at even inputs, while the majority count
  has unstable parity there. Genuine FP contains `admCircuit`
  (poly-time binomial DP), so genuine `G` satisfies `TierC32Adm G`
  and the identification `∀ est, G est ↔ BitProgClass est` is false
  for it. The `expEst` leg is compatible, not refuting: ID forces
  `G expEst` (`id32_imp_exp`), the opposite of TierC12 forcing. The
  `satCircuit`-outside leg is the separate named sharp field: under
  ID, `G sat ↔ BitProgClass sat`; hence ID + sharp yields
  `¬ BitProgClass sat` (`joint32_imp_not_bitProgClass_sat`) — left
  as the conditional residue, never discharged here.

  Three readings named: (a) self-identification inhabited
  (`id32_self`); (b) absence proved modulo `TierC32Adm`
  (`adm32_refutes_id`, `joint32_refutes_adm`); (c) reduction to
  identification alone proved (`joint32_iff_id_of_sharp`).

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is edited.
  The external TM class `G` and the Mint56 cited fields are named,
  never inhabited.
-/
import FrontierTierC15

namespace FrontierTierC

namespace TierC32

open FrontierTierC.TierC15
open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC12
open FrontierTierC.TierC11
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## The identification -/

/-- THE MINIMAL NAMED G-FIELD (never inhabited here; `G` external):
    genuine FP contains majority counting (binomial DP). -/
def TierC32Adm (G : (Nat → ℝ) → Prop) : Prop :=
  G TierC4.admCircuit

/-- Genuine FP contains `2^(n-1)` (poly bit-length; TierC12Exp
    replayed — proved iff). -/
def TierC32Exp (G : (Nat → ℝ) → Prop) : Prop :=
  G TierC12.expEst

/-- Genuine #P-hardness of the candidate relative to `G` (TierC15Sharp
    replayed — proved iff). -/
def TierC32Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- THE IDENTIFICATION STEP (MH11ID/MH12ID at `BitProgClass`): `G` is
    exactly the exhibited value-faithful class, as a class of
    functions. Named, never inhabited for external `G`. -/
def TierC32ID (G : (Nat → ℝ) → Prop) : Prop :=
  ∀ est, G est ↔ BitProgClass est

/-- The joint: identification + genuine #P-hardness at the candidate.
    Never inhabited here. -/
def TierC32Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC32ID G ∧ TierC32Sharp G

/-- Relabels are exact (by definition). -/
theorem exp32_iff_exp12 (G : (Nat → ℝ) → Prop) :
    TierC32Exp G ↔ TierC12.TierC12Exp G :=
  ⟨fun h => h, fun h => h⟩

theorem sharp32_iff_sharp15 (G : (Nat → ℝ) → Prop) :
    TierC32Sharp G ↔ TierC15Sharp G :=
  ⟨fun h => h, fun h => h⟩

/-- Reading (c): the joint residue, exactly: `TierC32Joint G ↔
    TierC32ID G` modulo the named sharp conjunct (TierC11's
    `joint_iff_id` shape, TierC13's `joint_iff_id_of_sharp` shape). -/
theorem joint32_iff_id_of_sharp (G : (Nat → ℝ) → Prop)
    (hSharp : TierC32Sharp G) :
    TierC32Joint G ↔ TierC32ID G :=
  ⟨fun h => h.1, fun h => ⟨h, hSharp⟩⟩

theorem id32_sharp_imp_joint (G : (Nat → ℝ) → Prop)
    (hID : TierC32ID G) (hSharp : TierC32Sharp G) :
    TierC32Joint G :=
  ⟨hID, hSharp⟩

/-! ## Reading (a) calibration: the shape is inhabited -/

/-- CALIBRATION: the identification shape is inhabited at the exhibited
    class itself (the class is not self-refuting, unlike `ProgClass`
    under TierC12Exp). -/
theorem id32_self : TierC32ID BitProgClass :=
  fun _ => Iff.rfl

/-! ## Necessary conditions of the identification (discharged) -/

/-- The identification forces the *positive* `expEst` compatibility:
    it contains the witness — the opposite of TierC12 forcing. -/
theorem id32_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    G TierC12.expEst :=
  (hID _).mpr TierC13.bitProgClass_expEst

/-- … and the sanity members. -/
theorem id32_imp_zero (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    G (fun _ => (0 : ℝ)) := (hID _).mpr TierC13.bitProgClass_zero

theorem id32_imp_id_prog (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    G (fun n => (n : ℝ)) := (hID _).mpr TierC13.bitProgClass_id

theorem id32_imp_square (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    G (fun n => ((n * n : Nat) : ℝ)) := (hID _).mpr TierC13.bitProgClass_square

/-- … and it forces the *exclusion* of the majority count: `G` must
    miss `admCircuit`, because `BitProgClass` provably misses it
    (TierC14 parity). This is the refutation leg: genuine FP
    contains `admCircuit`, so it cannot satisfy this. -/
theorem id32_imp_not_adm (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    ¬ G TierC4.admCircuit :=
  fun hG => TierC14.not_bitProgClass_admCircuit ((hID _).mp hG)

/-- Under the identification, the candidate's membership transfers:
    `G sat ↔ BitProgClass sat`. -/
theorem id32_sat_iff (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    G satCircuit ↔ BitProgClass satCircuit :=
  hID satCircuit

/-! ## The refutation modulo genuine containment (reading (b)) -/

/-- ABSENCE: no class containing the majority count can be
    `BitProgClass`. For the genuine `G` (binomial DP), the
    identification is false. -/
theorem adm32_refutes_id (G : (Nat → ℝ) → Prop)
    (hAdm : TierC32Adm G) : ¬ TierC32ID G :=
  fun hID => id32_imp_not_adm G hID hAdm

/-- … and hence the joint is false for genuine `G` too. -/
theorem joint32_refutes_adm (G : (Nat → ℝ) → Prop)
    (hAdm : TierC32Adm G) : ¬ TierC32Joint G :=
  fun hJoint => adm32_refutes_id G hAdm hJoint.1

/-- The TierC15 joint already carries genuine containment
    (`G admCircuit`), so it refutes the TierC32 identification too:
    the TierC15 genuine-FP package and the TierC32 exhibited-class
    identification are incompatible. -/
theorem joint15_refutes_id32 (G : (Nat → ℝ) → Prop)
    (hJoint : TierC15Joint G) : ¬ TierC32ID G :=
  adm32_refutes_id G (TierC15.id_imp_adm G hJoint.1)

/-- The exp leg does NOT refute (compatibility): `TierC32Exp` is
    forced by the identification, not excluded by it. -/
theorem exp32_compatible_id (G : (Nat → ℝ) → Prop) (hID : TierC32ID G) :
    TierC32Exp G :=
  id32_imp_exp G hID

/-- The poly-valuedness obstruction of TierC12 is dead for
    `BitProgClass`: the class contains the exponential witness, so
    value-growth alone cannot refute the identification. -/
theorem not_polyValued_witness : ¬ ∃ K c, ∀ n, ⌊TierC12.expEst n⌋₊ ≤ c * (n + 1) ^ K :=
  TierC13.bitProgClass_exp_not_polyValued

/-! ## The satCircuit-outside leg (conditional residue) -/

/-- ID + sharp yields non-membership of the candidate in the exhibited
    class (conditional residue, never discharged here). -/
theorem joint32_imp_not_bitProgClass_sat (G : (Nat → ℝ) → Prop)
    (hJoint : TierC32Joint G) : ¬ BitProgClass satCircuit :=
  fun hB => hJoint.2 ((hJoint.1 satCircuit).mpr hB)

/-- Separate-Id route to the same consequence. -/
theorem id32_sharp_imp_not_bitProgClass_sat (G : (Nat → ℝ) → Prop)
    (hID : TierC32ID G) (hSharp : TierC32Sharp G) :
    ¬ BitProgClass satCircuit :=
  fun hB => hSharp ((hID satCircuit).mpr hB)

/-- The `ProgClass` identification is likewise refuted modulo
    `TierC32Adm` — the majority count is outside `ProgClass` by
    growth (TierC11), not just by parity. The faithful-class failure
    is shared by both exhibited classes. -/
theorem adm32_refutes_progClass_id (G : (Nat → ℝ) → Prop)
    (hAdm : TierC32Adm G) : ¬ TierC11.TierC11ID G :=
  fun hID => TierC11.not_progClass_admCircuit ((hID _).mp hAdm)

/-- … and `ProgClass` also misses `expEst` (TierC11 calibration):
    under the old identification the pair (adm, exp) cannot both be
    inside either. -/
theorem expEst_not_progClass : ¬ TierC10.ProgClass TierC12.expEst :=
  TierC12.not_progClass_expEst

/-! ## Consumption -/

/-- With the named sharp conjunct, the joint gives tied hardness at the
    candidate under the runtime model of `G` (TierC15 wiring,
    replayed — the SharpP-at-admCircuit chain of TierC5 is a
    different exhibit and is not reused here). -/
theorem joint32_consumption_tied (K : Nat) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC32Joint G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC15.sharp_imp_tiedHardness_sat K G hJoint.2

/-- The trichotomy composition at the candidate (randomized and
    DET-ADD arms still named hypotheses; TierC15 wiring replayed). -/
theorem trichotomy_of_joint32 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC32Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC15.trichotomy_sat K ε G hJoint.2 hRand hDet

/-- Calibration: the sharp conjunct alone is meaningless (empty class). -/
theorem sharp32_empty : TierC32Sharp TierC5.PEmpty :=
  fun h => h

/-- … but the empty class fails the identification (it misses
    `expEst`), so the joint — not sharp alone — is the residue. -/
theorem not_id32_empty : ¬ TierC32ID TierC5.PEmpty := by
  intro h
  exact (h TierC12.expEst).mpr TierC13.bitProgClass_expEst

theorem not_joint32_empty : ¬ TierC32Joint TierC5.PEmpty :=
  fun h => not_id32_empty h.1

/-- Verdict record for TierC32. -/
theorem tierc32_verdict (K : Nat) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC32Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    BitProgClass TierC12.expEst ∧
      G TierC12.expEst ∧
      ¬ BitProgClass TierC4.admCircuit ∧
      ¬ BitProgClass satCircuit ∧
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  ⟨TierC13.bitProgClass_expEst, id32_imp_exp G hJoint.1,
   TierC14.not_bitProgClass_admCircuit,
   joint32_imp_not_bitProgClass_sat G hJoint,
   joint32_consumption_tied K G hJoint,
   trichotomy_of_joint32 K ε G hJoint hRand hDet⟩

#print axioms exp32_iff_exp12
#print axioms sharp32_iff_sharp15
#print axioms joint32_iff_id_of_sharp
#print axioms id32_sharp_imp_joint
#print axioms id32_self
#print axioms id32_imp_exp
#print axioms id32_imp_zero
#print axioms id32_imp_id_prog
#print axioms id32_imp_square
#print axioms id32_imp_not_adm
#print axioms id32_sat_iff
#print axioms adm32_refutes_id
#print axioms joint32_refutes_adm
#print axioms joint15_refutes_id32
#print axioms exp32_compatible_id
#print axioms not_polyValued_witness
#print axioms joint32_imp_not_bitProgClass_sat
#print axioms id32_sharp_imp_not_bitProgClass_sat
#print axioms adm32_refutes_progClass_id
#print axioms expEst_not_progClass
#print axioms joint32_consumption_tied
#print axioms trichotomy_of_joint32
#print axioms sharp32_empty
#print axioms not_id32_empty
#print axioms not_joint32_empty
#print axioms tierc32_verdict

end TierC32

end FrontierTierC
