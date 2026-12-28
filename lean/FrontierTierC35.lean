/-
  Tier C (SETTLEMENT / GENERATIVE), TierC35 — identify or extend the NEW
  `AdmBitProgClass` atom from tierc-34: is its identification with genuine
  polynomial-time counting faithful (does it contain `satCircuit`, or can it be
  extended by a poly-cost counting primitive with honest runtime and value
  faithfulness), or is the only honest remaining step the exact external receipt
  for `TierC34SharpCount`?

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]): `closure(Γ)` = in-repo TierC files
  up to `FrontierTierC34`: TierC13 `BitProgClass` (parity monodromy excludes
  `admCircuit`), TierC14 parity invariant, TierC15 `satCircuit` exhibit,
  TierC32/33 identification REFUTED modulo `TierC33Adm G := G admCircuit`,
  TierC34 NEW atom `AdmBitProg` (nine combinators + `.adm` = `bruteAccept
  (majPred n)` at structural cost `n+1`) and `AdmBitProgClass` (poly-cost part)
  containing BOTH `admCircuit` and `expEst` with honest runtime, breaking parity
  monodromy (`parity_monodromy_breaks34`), `BinomialDPFrame G`,
  `absence_in_closure34`, and named `TierC34SharpCount := ¬ AdmBitProgClass
  satCircuit` / `TierC34FaithfulSharp`. The universe is unclosed: new atoms and
  formal conditions are introduced here per room; no absolute nonexistence is
  claimed outside `closure(Γ)`.

  VERDICT (kernel-checked here): UNBUNDLED + PARTIAL, with one new counting-bond
  atom and one named refusal; no new sharp field is issued. The compound residue
  splits into two independent moves ([C]):

    (1) UNBUNDLE — THE COUNTING BOND OF `AdmBitProgClass`. The bond carried by
        `.adm` is the count-measurable (weight-symmetric) majority predicate:
        `majPred_countMeasurable35` vs `satPred_not_countMeasurable35` (explicit
        weight-1 witness pair at n=4). This is the named falsifier of the claim
        that `.adm`'s symmetric bond is a universal counting bond.
        The GENERATIVE extension `CountBitProg P` = `AdmBitProg` + one
        predicate-indexed atom `.cnt P`, with uniform structural action price
        `n+1`. `CountBitProg.eval_payment` discharges bit-length honesty for
        EVERY predicate family P from `TierC4.bruteAccept_le_two_pow`; the bond
        changes with P while the action price does not
        (`count_atom_changes_bond_not_operands35`, Fig 14 :153-155). At
        P = `majPred` the extension collapses back onto `AdmBitProgClass`
        (`countBitProgClass_iff_adm35`), so `.adm` IS exactly the majority bond.
        At P = `satPred`, `countBitProgClass_cnt_sat35` buys `satCircuit`
        membership unconditionally at action price `n+1` by pushing the whole
        description price into the atom. That is booked as the named refusal
        `refusal_free_count_atom35` (Fig 9 :60: the payment filter is not a
        verdict). Syntax is therefore NOT the honest remaining step.

    (2) IMPORT-OR-ABSENCE — THE EXTERNAL VALIANT/#P FRAME AND EXACT RECEIPT.
        `ValiantCountFrame G` is named in the in-repo effect terms (adequacy +
        admCircuit + expEst + `¬ G satCircuit`, proved iff to `TierC15Joint G`),
        never inhabited. `EffectiveCountClosure G := ∀ est, AdmBitProgClass est
        → G est` is the exact missing transfer link: given
        `ValiantCountFrame G` and `EffectiveCountClosure G`,
        `valiant_receipt_imp_sharpCount` yields `TierC34SharpCount`.
        `shadow_test35` discharges the five predicted effects on the
        majPred shadow; `sharpCount_does_not_refute_oracle_extension35` records
        that the oracle shadow is orthogonal to the sharp field.

  NO re-issue of `TierCSharp` under a new subscript, NO runtime rebanding, NO
  small-level `satCircuit` discharge as traction, NO P=NP / P!=NP claim. No
  existing `FrontierTierC*.lean` or `FrontierB3bMint*.lean` file is edited.
-/
import FrontierTierC34

namespace FrontierTierC

namespace TierC35

open FrontierTierC.TierC34
open FrontierTierC.TierC33
open FrontierTierC.TierC32
open FrontierTierC.TierC15
open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC12
open FrontierTierC.TierC10
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section CountingBond

/-- THE COUNTING BOND OF `.adm`: `majPred n` is count-measurable (its value
    depends only on the total Hamming weight, the n+1 weight classes of the
    T-shape derivation in Mint45 `CountMeasurable`). -/
theorem majPred_countMeasurable35 (n : Nat) : CountMeasurable (TierC4.majPred n) := by
  refine ⟨fun w => decide (w * 2 > n), fun x => ?_⟩
  simp [TierC4.majPred]

/-- THE NAMED FALSIFIER of the claim that `.adm`'s symmetric bond is universal:
    two cube points of equal weight at n=4 with different `satPred` values.
    (x has its single true coordinate at 0; y at 2; the only clause with
    i+j+k=4 is {0,1,3}, so x satisfies and y falsifies it.) -/
def xBad4 : Cube 4 := fun i => decide (i.val = 0)
def yBad4 : Cube 4 := fun i => decide (i.val = 2)

theorem satPred_weight_witness35 :
    (∑ i : Fin 4, (if xBad4 i then 1 else 0)) =
      (∑ i : Fin 4, (if yBad4 i then 1 else 0)) ∧
    satPred 4 xBad4 ≠ satPred 4 yBad4 := by
  decide

/-- `satPred 4` is NOT count-measurable: the exact bond falsifier. -/
theorem satPred_not_countMeasurable35 : ¬ CountMeasurable (satPred 4) := by
  rintro ⟨G, hG⟩
  obtain ⟨hsum, hne⟩ := satPred_weight_witness35
  have hx := hG xBad4
  have hy := hG yBad4
  apply hne
  calc satPred 4 xBad4 = G (∑ i : Fin 4, (if xBad4 i then 1 else 0)) := hx
    _ = G (∑ i : Fin 4, (if yBad4 i then 1 else 0)) := by rw [hsum]
    _ = satPred 4 yBad4 := hy.symm

/-- The falsifier in uniform-in-n form: no count-measurable (weight-symmetric)
    predicate family can agree with `satPred` at every level. -/
theorem count_bond_falsifier35 :
    ¬ (∀ n : Nat, ∃ G : Nat → Bool, ∀ x : Cube n,
      satPred n x = G (∑ i : Fin n, (if x i then 1 else 0))) := by
  intro h
  obtain ⟨G, hG⟩ := h 4
  exact satPred_not_countMeasurable35 ⟨G, hG⟩

/-- Weight-invariance of the majority predicate (the structural content of
    `majPred_countMeasurable35`, in the TierC14 weight currency). -/
theorem majPred_weight_invariant35 (n : Nat) (x y : Cube n)
    (h : TierC14.wt n x = TierC14.wt n y) :
    TierC4.majPred n x = TierC4.majPred n y := by
  show decide (TierC14.wt n x * 2 > n) = decide (TierC14.wt n y * 2 > n)
  rw [h]

end CountingBond

section GenericCountAtom

/-- THE GENERATIVE EXTENSION: the nine `AdmBitProg` combinators plus a single
    predicate-indexed counting atom `.cnt`, whose semantics is the brute
    acceptance count of `P n` and whose structural action price is `n+1`
    (the bit-length of a count ≤ 2^n). `P` is a TYPE-LEVEL parameter: changing
    P changes the bond (description price), never the action price. -/
inductive CountBitProg (P : (n : Nat) → Cube n → Bool) : Type where
  | ofAdm : AdmBitProg → CountBitProg P
  | cnt : CountBitProg P

def CountBitProg.eval {P : (n : Nat) → Cube n → Bool} : CountBitProg P → Nat → Nat
  | .ofAdm p, n => p.eval n
  | .cnt, n => bruteAccept (P n)

def CountBitProg.cost {P : (n : Nat) → Cube n → Bool} : CountBitProg P → Nat → Nat
  | .ofAdm p, n => p.cost n
  | .cnt, _n => _n + 1

/-- UNIFORM PAYMENT (discharged for EVERY P, with no external hypothesis):
    `TierC4.bruteAccept_le_two_pow` alone pays the binary output bit-length
    of any counting atom at action price `n+1`. -/
theorem CountBitProg.eval_payment {P : (n : Nat) → Cube n → Bool}
    (q : CountBitProg P) (n : Nat) :
    Nat.log 2 (q.eval n) ≤ q.cost n := by
  cases q with
  | ofAdm p => exact p.eval_payment n
  | cnt =>
      show Nat.log 2 (bruteAccept (P n)) ≤ n + 1
      have hle : bruteAccept (P n) ≤ 2 ^ n := TierC4.bruteAccept_le_two_pow n (P n)
      have hlog : Nat.log 2 (bruteAccept (P n)) ≤ n := by
        have h1 := Nat.log_mono_right (b := 2) hle
        rwa [Nat.log_pow (by norm_num) n] at h1
      omega

/-- THE EXTENDED POLY-COST CLASS, for a predicate family P. -/
def CountBitProgClass (P : (n : Nat) → Cube n → Bool) (est : Nat → ℝ) : Prop :=
  ∃ q : CountBitProg P, (∀ n, est n = (q.eval n : ℝ)) ∧
    ∃ K c, ∀ n, q.cost n ≤ c * (n + 1) ^ K

theorem CountBitProgClass.bitLenPoly {P : (n : Nat) → Cube n → Bool}
    {est : Nat → ℝ} (h : CountBitProgClass P est) : TierC4.BitLenPoly est := by
  obtain ⟨q, hq, K, c, hc⟩ := h
  refine ⟨c + 1, K, fun n => ?_⟩
  have hfloor : ⌊est n⌋₊ = q.eval n := by
    rw [hq n]; exact Nat.floor_natCast _
  have hone : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
  have heq : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
  have hpay := q.eval_payment n
  have hcost := hc n
  show TierC4.bitLenOf est n ≤ (c + 1) * (n + 1) ^ K
  rw [TierC4.bitLenOf, hfloor, heq]
  omega

/-- Binary-runtime adequacy of every counting extension. -/
theorem countBitProgClass_adequate (P : (n : Nat) → Cube n → Bool) :
    TierC4.BinaryRuntimeAdequate (CountBitProgClass P) :=
  fun _ h => h.bitLenPoly

/-- Honesty of the runtime of every counting extension. -/
theorem countBitProgClass_honest (P : (n : Nat) → Cube n → Bool) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass (CountBitProgClass P)) :=
  TierC4.runtimeOfClass_honest (CountBitProgClass P)

/-- The inherited `AdmBitProg` sublanguage embeds with identical eval/cost. -/
theorem countBitProgClass_of_adm (P : (n : Nat) → Cube n → Bool)
    {est : Nat → ℝ} (h : AdmBitProgClass est) : CountBitProgClass P est := by
  obtain ⟨p, hp, K, c, hc⟩ := h
  refine ⟨.ofAdm p, fun n => ?_, K, c, fun n => ?_⟩
  · rw [hp n]; rfl
  · exact hc n

/-- The counting atom of P is a member of the extended class at action price
    `n+1` (linear cost, K=1, c=1). -/
theorem countBitProgClass_cnt (P : (n : Nat) → Cube n → Bool) :
    CountBitProgClass P (fun n => ((bruteAccept (P n) : Nat) : ℝ)) := by
  refine ⟨.cnt, fun _ => rfl, 1, 1, fun n => ?_⟩
  show n + 1 ≤ 1 * (n + 1) ^ 1
  simp

/-- The counting bond of `AdmBitProgClass` is exactly P = `majPred`:
    erase `.cnt` back to `.adm`, preserving evaluation and cost. -/
def eraseMaj : CountBitProg TierC4.majPred → AdmBitProg
  | .ofAdm p => p
  | .cnt => .adm

theorem eraseMaj_eval (q : CountBitProg TierC4.majPred) (n : Nat) :
    (eraseMaj q).eval n = q.eval n := by
  cases q with
  | ofAdm p => rfl
  | cnt => show bruteAccept (TierC4.majPred n) = bruteAccept (TierC4.majPred n); rfl

theorem eraseMaj_cost (q : CountBitProg TierC4.majPred) (n : Nat) :
    (eraseMaj q).cost n = q.cost n := by
  cases q with
  | ofAdm p => rfl
  | cnt => rfl

theorem countBitProgClass_iff_adm35 (est : Nat → ℝ) :
    CountBitProgClass TierC4.majPred est ↔ AdmBitProgClass est := by
  constructor
  · rintro ⟨q, hq, K, c, hc⟩
    refine ⟨eraseMaj q, fun n => ?_, K, c, fun n => ?_⟩
    · rw [hq n, eraseMaj_eval]
    · rw [eraseMaj_cost]; exact hc n
  · exact countBitProgClass_of_adm TierC4.majPred

/-- The majority count in the extension (via `.cnt`, or equivalently via
    `.ofAdm .adm`). -/
theorem countBitProgClass_admCircuit35 :
    CountBitProgClass TierC4.majPred TierC4.admCircuit := by
  rw [countBitProgClass_iff_adm35]
  exact admBitProgClass_admCircuit

/-- The value-faithful exponential witness survives the extension. -/
theorem countBitProgClass_expEst35 :
    CountBitProgClass TierC4.majPred TierC12.expEst := by
  rw [countBitProgClass_iff_adm35]
  exact admBitProgClass_expEst

/-- DESCRIPTION PRICE vs ACTION PRICE (Fig 14 :153-155): changing the
    predicate family changes the bond, not the operands; the structural action
    price of the new atom is invariant at `n+1` across ALL predicate families. -/
theorem count_atom_changes_bond_not_operands35
    (P Q : (n : Nat) → Cube n → Bool) (n : Nat) :
    (CountBitProg.cnt : CountBitProg P).cost n =
      (CountBitProg.cnt : CountBitProg Q).cost n := rfl

/-- DESCRIPTION PRICE AT `satPred` (the free-atom trivialization): the
    `satCircuit` count IS a member of `CountBitProgClass satPred` at the same
    uniform action price `n+1`, with the entire description price hidden in the
    type-level parameter P. -/
theorem countBitProgClass_cnt_sat35 :
    CountBitProgClass satPred satCircuit := by
  refine ⟨.cnt, fun n => ?_, 1, 1, fun n => ?_⟩
  · show satCircuit n = ((bruteAccept (satPred n) : Nat) : ℝ)
    rw [satCircuit]
  · show n + 1 ≤ 1 * (n + 1) ^ 1
    simp

/-- THE NAMED REFUSAL (not a verdict, not a faithful computation):
    `refusal_free_count_atom35`. Admitting `.cnt satPred` as a "poly-cost
    counting primitive" is free structurally, so it cannot be the honest step.
    A filter (the payment bound) is not a witness for the verdict (Fig 9 :60).
    Formally: if `TierC34SharpCount` holds, the satPred extension cannot
    collapse onto `AdmBitProgClass`. -/
theorem sharpCount_refutes_free_count_collapse35
    (hSharp : TierC34.TierC34SharpCount) :
    CountBitProgClass satPred ≠ AdmBitProgClass := by
  intro hEq
  apply hSharp
  rw [← hEq]
  exact countBitProgClass_cnt_sat35

theorem refusal_free_count_atom35 (hSharp : TierC34.TierC34SharpCount) :
    CountBitProgClass satPred satCircuit ∧
      CountBitProgClass satPred ≠ AdmBitProgClass :=
  ⟨countBitProgClass_cnt_sat35, sharpCount_refutes_free_count_collapse35 hSharp⟩

/-- STRICT EXTENSION OF `BitProgClass` survives the majPred re-encoding. -/
theorem countBitProgClass_ne_bitProgClass35 :
    CountBitProgClass TierC4.majPred ≠ BitProgClass := by
  intro h
  have hb : BitProgClass TierC4.admCircuit := by
    rw [← h]
    exact countBitProgClass_admCircuit35
  exact TierC14.not_bitProgClass_admCircuit hb

end GenericCountAtom

section ImportOrAbsence

/-- THE EXTERNAL VALIANT/#P FRAME (named, never inhabited here) in the
    already-fixed in-repo effect terms: binary-runtime adequacy, FP-easy
    majority count and exponential witness, and exclusion of the sharp count.
    It is exactly TierC15's genuine-FP joint package (identity, not a relabel). -/
def ValiantCountFrame (G : (Nat → ℝ) → Prop) : Prop :=
  TierC4.BinaryRuntimeAdequate G ∧ G TierC4.admCircuit ∧
    G TierC12.expEst ∧ ¬ G satCircuit

theorem valiantCountFrame_iff_tierc15Joint (G : (Nat → ℝ) → Prop) :
    ValiantCountFrame G ↔ TierC15Joint G := by
  constructor
  · rintro ⟨hAd, hAm, hEx, hSh⟩
    exact ⟨⟨hAd, hAm, hEx⟩, hSh⟩
  · rintro ⟨⟨hAd, hAm, hEx⟩, hSh⟩
    exact ⟨hAd, hAm, hEx, hSh⟩

/-- THE EXACT MISSING TRANSFER LINK (formal condition per rule [D]): the
    external frame `G` ranges over the whole exhibited `AdmBitProgClass`
    (Fig 2 :45 "Frames range against the ground"). Without this closure,
    `¬ G satCircuit` says nothing about `AdmBitProgClass satCircuit`. -/
def EffectiveCountClosure (G : (Nat → ℝ) → Prop) : Prop :=
  ∀ est : Nat → ℝ, AdmBitProgClass est → G est

/-- The effective-count receipt for a predicate family P: some
    binary-runtime-adequate class contains the brute count of P (the in-repo
    effect-term shadow of "P's counting problem is effectively computable"). -/
def EffectiveCountBond (P : (n : Nat) → Cube n → Bool) : Prop :=
  ∃ G : (Nat → ℝ) → Prop, TierC4.BinaryRuntimeAdequate G ∧
    G (fun n => ((bruteAccept (P n) : Nat) : ℝ))

/-- DISCHARGED: `.adm`'s majority bond is effective in-repo (witnessed by the
    tierc-34 class itself), with no external hypothesis. -/
theorem admCountBond_effective35 : EffectiveCountBond TierC4.majPred :=
  ⟨AdmBitProgClass, admBitProgClass_adequate, admBitProgClass_admCircuit⟩

/-- IMPORT-OR-ABSENCE DECISION for the Valiant frame (not a relabel of
    `import_or_absence33`, which was about `G admCircuit`). -/
theorem import_or_absence35 (G : (Nat → ℝ) → Prop) :
    ValiantCountFrame G ∨ ¬ ValiantCountFrame G := by
  by_cases h : ValiantCountFrame G
  · exact Or.inl h
  · exact Or.inr h

/-- THE EXACT EXTERNAL RECEIPT for `TierC34SharpCount`: the Valiant/#P frame
    plus its closure over the exhibited class excludes `satCircuit` from
    `AdmBitProgClass`. This is the only honest remaining step after the
    counting-bond unbundle; it is conditional, never inhabited here. -/
theorem valiant_receipt_imp_sharpCount (G : (Nat → ℝ) → Prop)
    (hFrame : ValiantCountFrame G) (hClosure : EffectiveCountClosure G) :
    TierC34.TierC34SharpCount := by
  intro hSat
  exact hFrame.2.2.2 (hClosure satCircuit hSat)

/-- The same receipt in falsifier form. -/
def SharpCountFalsifier35 : Prop :=
  ∃ p : AdmBitProg, (∀ n, satCircuit n = (p.eval n : ℝ)) ∧
    ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K

theorem sharpCountFalsifier_iff35 :
    SharpCountFalsifier35 ↔ ¬ TierC34.TierC34SharpCount := by
  constructor
  · rintro ⟨p, hp, K, c, hc⟩ hSharp
    exact hSharp ⟨p, hp, K, c, hc⟩
  · intro h
    unfold TierC34.TierC34SharpCount at h
    exact not_not.mp h

theorem valiant_receipt_refutes_falsifier (G : (Nat → ℝ) → Prop)
    (hFrame : ValiantCountFrame G) (hClosure : EffectiveCountClosure G) :
    ¬ SharpCountFalsifier35 := by
  rintro ⟨p, hp, K, c, hc⟩
  exact valiant_receipt_imp_sharpCount G hFrame hClosure ⟨p, hp, K, c, hc⟩

/-- SHADOW TEST for the imported Valiant frame on the majPred shadow: the
    five discharged predicted effects (adm, exp, honesty, parity breakage,
    strict extension of `BitProgClass`) plus the discharged effective bond. -/
theorem shadow_test35 :
    CountBitProgClass TierC4.majPred TierC4.admCircuit ∧
      CountBitProgClass TierC4.majPred TierC12.expEst ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass (CountBitProgClass TierC4.majPred)) ∧
      ¬ (∀ p : AdmBitProg, ∃ N c, c ≤ 1 ∧
        ∀ m ≥ N, p.eval (2 * m) % 2 = c) ∧
      CountBitProgClass TierC4.majPred ≠ BitProgClass ∧
      EffectiveCountBond TierC4.majPred :=
  ⟨countBitProgClass_admCircuit35, countBitProgClass_expEst35,
   countBitProgClass_honest TierC4.majPred, parity_monodromy_breaks34,
   countBitProgClass_ne_bitProgClass35, admCountBond_effective35⟩

/-- FRAME-TO-SHADOW: the Valiant frame's discharged effects are reproduced by
    the majPred shadow, without inhabiting the frame or the sharp field. -/
theorem valiantFrame_imp_shadow (G : (Nat → ℝ) → Prop)
    (_hFrame : ValiantCountFrame G) :
    CountBitProgClass TierC4.majPred TierC4.admCircuit ∧
      CountBitProgClass TierC4.majPred TierC12.expEst ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass (CountBitProgClass TierC4.majPred)) :=
  ⟨countBitProgClass_admCircuit35, countBitProgClass_expEst35,
   countBitProgClass_honest TierC4.majPred⟩

/-- VACUITY OF THE ORACLE SHADOW: `CountBitProgClass satPred satCircuit` holds
    unconditionally, even if `TierC34SharpCount` is true. The oracle extension
    is orthogonal to the sharp field and cannot certify or refute it. -/
theorem sharpCount_does_not_refute_oracle_extension35
    (_hSharp : TierC34.TierC34SharpCount) :
    CountBitProgClass satPred satCircuit :=
  countBitProgClass_cnt_sat35

/-- VERDICT RECORD for TierC35: counting-bond falsifier, uniform extension
    payment, majPred collapse, free-atom refusal, Valiant frame + exact
    receipt implication, shadow test. -/
theorem tierc35_verdict (G : (Nat → ℝ) → Prop)
    (hFrame : ValiantCountFrame G) (hClosure : EffectiveCountClosure G) :
    CountMeasurable (TierC4.majPred 4) ∧
      ¬ CountMeasurable (satPred 4) ∧
      (∀ q : CountBitProg satPred, ∀ n,
        Nat.log 2 (q.eval n) ≤ q.cost n) ∧
      (CountBitProgClass TierC4.majPred TierC4.admCircuit ∧
        CountBitProgClass TierC4.majPred TierC12.expEst ∧
        TierC3.TiedCostHonest (TierC4.runtimeOfClass (CountBitProgClass TierC4.majPred))) ∧
      CountBitProgClass satPred satCircuit ∧
      TierC34.TierC34SharpCount ∧
      ¬ SharpCountFalsifier35 ∧
      CountBitProgClass satPred ≠ AdmBitProgClass :=
  ⟨majPred_countMeasurable35 4, satPred_not_countMeasurable35,
   fun q n => q.eval_payment n,
   ⟨countBitProgClass_admCircuit35, countBitProgClass_expEst35,
    countBitProgClass_honest TierC4.majPred⟩,
   countBitProgClass_cnt_sat35,
   valiant_receipt_imp_sharpCount G hFrame hClosure,
   valiant_receipt_refutes_falsifier G hFrame hClosure,
   sharpCount_refutes_free_count_collapse35
     (valiant_receipt_imp_sharpCount G hFrame hClosure)⟩

end ImportOrAbsence

section Calibration

#print axioms majPred_countMeasurable35
#print axioms satPred_weight_witness35
#print axioms satPred_not_countMeasurable35
#print axioms count_bond_falsifier35
#print axioms majPred_weight_invariant35
#print axioms CountBitProg.eval_payment
#print axioms CountBitProgClass.bitLenPoly
#print axioms countBitProgClass_adequate
#print axioms countBitProgClass_honest
#print axioms countBitProgClass_of_adm
#print axioms countBitProgClass_cnt
#print axioms eraseMaj_eval
#print axioms eraseMaj_cost
#print axioms countBitProgClass_iff_adm35
#print axioms countBitProgClass_admCircuit35
#print axioms countBitProgClass_expEst35
#print axioms count_atom_changes_bond_not_operands35
#print axioms countBitProgClass_cnt_sat35
#print axioms sharpCount_refutes_free_count_collapse35
#print axioms refusal_free_count_atom35
#print axioms countBitProgClass_ne_bitProgClass35
#print axioms valiantCountFrame_iff_tierc15Joint
#print axioms admCountBond_effective35
#print axioms import_or_absence35
#print axioms valiant_receipt_imp_sharpCount
#print axioms sharpCountFalsifier_iff35
#print axioms valiant_receipt_refutes_falsifier
#print axioms shadow_test35
#print axioms valiantFrame_imp_shadow
#print axioms sharpCount_does_not_refute_oracle_extension35
#print axioms tierc35_verdict

end Calibration

end TierC35

end FrontierTierC
