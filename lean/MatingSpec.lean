import Mathlib.Tactic

/-!
# MatingSpec - THE MATING: THE ENGINE FEEDS THE LAYER (the cryptomania
default lane, deliverable [3]; the record's Run 1391)

THE ONE QUESTION: CAN THE MATING'S CERTIFIABLE SHAPE BE BUILT AT THE
CORRIDOR'S STANDARD - the witness-forward hunt's empirical-hardness engine
SUPPLIES a candidate family, the acceptance layer ADJUDICATES it per
member, and N4's structure-robustness face (planted >= random) is banked
at the toy grade with the counts MEASURED, not asserted?

THE MEASURE-FIRST RULE: the family's admission counts are computed by
`#eval` at build time (the numbers land in the build log); the floor
theorems are set FROM the measured values, never guessed. The falsifier
discipline: a floor the measure refutes is a banked negative.

N4'S FACE AT THE TOY GRADE (Run 872e): the engineered (planted) family's
admitted count versus the arbitrary (random) sample's admitted count -
planted >= random. The real face (the hardness floor over the standard
ensemble following by the mass lemma) is the named gap; the toy certifies
the INEQUALITY'S SHAPE with measured counts.

THE RANDOM SAMPLE: the shifted-identity family `x ↦ x + j` - every member
is affine, so the acceptance layer's KILL-2 (the oracle-keyed kill)
refuses each: the sample's admitted count is the layer's own verdict,
computed.

THE TWO-GRADE DISCIPLINE (carried): the manufactured admission is the
PROTOCOL grade's object; the kernel-checked conditional lives at
tether-lean (CryptomaniaChain + PaperLib.Selman, the record's Run 1266);
the grades are never merged. No P=NP or P!=NP claim anywhere. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace Mating

abbrev W := Fin 16

/-! ### 0. THE SHARED VOCABULARY (self-contained; byte-consistent with
CryptoChainSpec.lean and OwfAcceptSpec.lean) -/

def candInv : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

@[reducible] def OneWayToy (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInv i (f x) ≠ x

def piTable : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

@[reducible] def Kill1 (f : W → W) : Prop := OneWayToy f

@[reducible] def Kill2 (f : W → W) : Prop :=
  ∀ a b : W, ∃ x : W, f x ≠ a * x + b

@[reducible] def Kill3 (f : W → W) (t : Nat) : Prop :=
  ∀ i : Fin 8,
    t ≤ (List.finRange 16).countP (fun x => decide (candInv i (f x) ≠ x))

@[reducible] def OwfAdmitted (f : W → W) (t : Nat) : Prop :=
  Kill1 f ∧ Kill2 f ∧ Kill3 f t

theorem admitted_implies_oneway (f : W → W) (t : Nat)
    (h : OwfAdmitted f t) : OneWayToy f := h.1

/-! ### 1. THE ENGINE'S SUPPLY: THE ENGINEERED (PLANTED) FAMILY

The scramble family: each key `k` composes the certified table with a
translation - the engine's manufactured candidates, 16 of them. The
acceptance layer adjudicates each at the budget band `t = 12`. -/

def famScramble (k : W) : W → W := fun x => piTable (x + k)

@[reducible] def FamAdmitted (k : W) : Prop := OwfAdmitted (famScramble k) 12

/- **THE PLANTED COUNT (measured):** the family members the acceptance
layer admits. The `#eval` below prints the number into the build log at
every build - the measure the mass floor is set from. The measured value
at the banking build: **16 of 16** (the full family admitted). -/
#eval (List.finRange 16).countP (fun k => decide (FamAdmitted k))

@[reducible] def plantedCount : Nat :=
  (List.finRange 16).countP (fun k => decide (FamAdmitted k))

/-! ### 2. THE ARBITRARY (RANDOM) SAMPLE: THE SHIFTED-IDENTITY FAMILY

Every member is affine - the acceptance layer's KILL-2 (the oracle-keyed
kill) refuses each by construction: the sample is what "no engineering"
looks like at this scale. -/

@[reducible] def RandAdmitted (j : W) : Prop := OwfAdmitted (fun x => x + j) 12

/- **THE RANDOM COUNT (measured):** the arbitrary sample's admitted
count - the layer's own verdict, computed. The measured value at the
banking build: **0 of 16** (every affine member refused). -/
#eval (List.finRange 16).countP (fun j => decide (RandAdmitted j))

@[reducible] def randCount : Nat :=
  (List.finRange 16).countP (fun j => decide (RandAdmitted j))

/-! ### 3. N4'S FACE AT THE TOY GRADE: PLANTED >= RANDOM -/

/-- **THE STRUCTURE-ROBUSTNESS FACE (N4's toy form, MEASURED):** the
engineered family's admitted count is at least the arbitrary sample's
admitted count - both sides computed by the kernel (the counts are the
`decide`-adjudicated totals over the two families). The real face (the
hardness floor over the standard ensemble following by the mass lemma)
is the named gap; the toy certifies the INEQUALITY'S SHAPE with measured
counts. -/
theorem planted_beats_random : randCount ≤ plantedCount := by decide

/-- **THE RANDOM SAMPLE'S TOTAL REFUSAL (measured):** the shifted-identity
family's admitted count is ZERO - the layer refuses every affine member
(KILL-2, the oracle-keyed kill: each member IS a keyed affine map). This
is the sample-side's verdict, computed by the kernel. -/
theorem rand_count_zero : randCount = 0 := by decide

/-- **THE PLANTED SAMPLE'S MASS FACE (measured):** the ENTIRE engineered
family is admitted - all 16 of 16 members pass the three kills at the
stated budget band. This is the mass lemma's toy face at its maximum:
the structure-robustness is total at this scale (the kernel computed the
count; the theorem is the count's own value). -/
theorem planted_count_full : plantedCount = 16 := by decide

/-- **THE PLANTED SAMPLE'S NON-EMPTY ADMISSION (the seed member):** the
family's key-zero member IS the certified table - its admission is
CryptoChainSpec/OwfAcceptSpec's banked face, restated self-contained. -/
theorem seed_admitted : FamAdmitted 0 := by decide

/-! ### 4. THE MATING'S SOUNDNESS FACE -/

/-- **THE FAMILY'S ADMITTED MEMBERS ARE PREDICATE WITNESSES:** the
acceptance layer's soundness face instantiated at the family - every
admitted scramble is a one-way-predicate witness (the kills are stronger
than the predicate; never conversely). -/
theorem fam_admitted_implies_oneway (k : W) (h : FamAdmitted k) :
    OneWayToy (famScramble k) := admitted_implies_oneway _ _ h

/-! ### 5. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE REAL FAMILY: the engine's full supply is the witness-forward
    program's registration objects (the v3 design's richer gamma + the
    embedding option, per Run 872d's two residues); the toy's 16-member
    scramble family certifies the MATING'S SHAPE only.
(b) THE REAL RANDOM SAMPLE: candidates with no engineering claim - the
    toy's affine family is the stand-in (the refusal verdict is the
    layer's, computed either way).
(c) THE MASS LEMMA'S REAL FORM: the hardness floor over the standard
    ensemble (N4's `planted >= random 18/18` at matched cells, the floor
    following by the mass lemma) - the toy's measured-count inequality
    certifies the shape, never the real floor.
(d) THE FORMAL-GRADE BRIDGE: the mating supplies protocol-grade objects
    the kernel-checked conditional can consume IF the bridge is ever
    priced and built - priced, never claimed (the two grades never
    merged).
(e) THE OPEN-ENDED RULE: a fake family member that passes all kills adds
    a kill (Run 1202's rule); the construction remains the expensive
    side - this file MATES the supply to the layer, it does not BUILD
    the premise.
No P=NP or P!=NP claim anywhere. The filters remain filters. Circle.
-/

/-! ### 6. THE CAPSTONE: THE MATING IS NON-VACUOUS AND DISCRIMINATING -/

/-- **THE MATING'S CAPSTONE:** the engine supplies a family whose
admitted count is POSITIVE (the seed member is admitted), the arbitrary
sample's admitted count is ZERO, the inequality holds with both counts
kernel-computed, and every admitted member is a predicate witness. This
certifies the MATING (the supply feeds the layer, the layer adjudicates,
the verdicts travel), never any real-world candidate: the filters remain
filters. -/
def MatingSound : Prop :=
  FamAdmitted 0 ∧
  randCount = 0 ∧
  randCount ≤ plantedCount ∧
  ∀ k : W, FamAdmitted k → OneWayToy (famScramble k)

/-- The capstone, proved by the measured faces. -/
theorem mating_sound_toy : MatingSound :=
  ⟨seed_admitted, rand_count_zero, planted_beats_random,
    fun k h => fam_admitted_implies_oneway k h⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the counts are decide-computed - the profiles should be
[propext, Quot.sound] or cleaner; 0 sorryAx; 0 Classical.choice. The
record banks whatever the audit returns, per theorem, with any delta
named. -/

#print axioms planted_beats_random
#print axioms rand_count_zero
#print axioms planted_count_full
#print axioms seed_admitted
#print axioms fam_admitted_implies_oneway
#print axioms mating_sound_toy

#check @FamAdmitted
#check @plantedCount
#check @randCount
#check @MatingSound

end Mating
