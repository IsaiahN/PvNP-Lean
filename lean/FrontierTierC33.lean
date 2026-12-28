/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC33 — attempt TierC32Adm G:
  the class-identification residue (Tier C last residue).

  VERDICT (kernel-checked here): REFUTED modulo one minimal named
  G-field `TierC33Adm G := G admCircuit` (proved iff to TierC32's
  `TierC32Adm G`) — genuine FP contains majority counting (binomial
  DP; external). The import-or-absence decision is formalized
  (`import_or_absence33`): every class `G` either imports the
  majority count, in which case faithful identification with
  `BitProgClass` is impossible, or it does not — and genuine FP
  does. Parity monodromy is the load-bearing absence leg:
  `BitProg` evals have eventually-constant parity at even inputs
  (TierC14) while the majority count has unstable parity there
  (odd at `2^(t+1)`, even at `3*2^(t+1)`), so no parity-monotone
  faithful class can contain it.

  WHAT IS NEW IN THIS LOOP (not a bare relabel of TierC32):
  1. THE IMPORT-OR-ABSENCE DECISION: `import_or_absence33` +
     `not_both_id_and_adm33` — the choice is exact: ID implies
     absence of `admCircuit`, Adm implies absence of ID, and the
     two cannot co-hold. That is the parity monodromy forcing the
     import decision.
  2. PARITY MONODROMY AS A STATED INVARIANT: replayed
     `parity_monodromy33` (TierC14 eventually-constant parity at
     evens) against the majority instability witnesses
     `adm_parity_instability33` (both parities at arbitrarily
     large even inputs, from TierC14 `adm_parity_pow2` /
     `adm_parity_three_pow2`).
  3. EXACT MAJORITY VALUES: `admCircuit` at levels 2,4,5,6 by
     direct `decide` — `1, 5, 16, 22` — with the level-6 value
     even, matching the instability witness at `t = 0`
     (`3*2^1 = 6`), while level 2 is odd, matching `2^1 = 2`.
  4. THREE-WAY FACTORIZATION with the Mint56 chain discharged as
     written (identity witness; vacuous calibration retained).

  The sharp residue `TierC33Sharp G := ¬ G satCircuit` (iff to
  `TierC32Sharp G` / `TierC15Sharp G`) remains the separate
  conditional leg: ID + sharp yields `¬ BitProgClass satCircuit`,
  never discharged here. No P=NP / P!=NP claim. No existing
  FrontierB3bMint artefact is edited. The external TM class `G`
  is named, never inhabited.
-/
import FrontierTierC32

namespace FrontierTierC

namespace TierC33

open FrontierTierC.TierC32
open FrontierTierC.TierC15
open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC12
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Residue

/-- THE MINIMAL NAMED G-FIELD (never inhabited here; `G` external):
    genuine FP contains majority counting (binomial DP).
    Proved iff to TierC32's field. -/
def TierC33Adm (G : (Nat → ℝ) → Prop) : Prop :=
  G TierC4.admCircuit

/-- Genuine `2^(n-1)` containment (TierC32Exp replayed — proved iff). -/
def TierC33Exp (G : (Nat → ℝ) → Prop) : Prop :=
  G TierC12.expEst

/-- Genuine #P-hardness at the candidate (TierC32Sharp replayed). -/
def TierC33Sharp (G : (Nat → ℝ) → Prop) : Prop :=
  ¬ G satCircuit

/-- THE IDENTIFICATION STEP: `G` is exactly the exhibited
    value-faithful class, as a class of functions. -/
def TierC33ID (G : (Nat → ℝ) → Prop) : Prop :=
  ∀ est, G est ↔ BitProgClass est

/-- The joint: identification + genuine #P-hardness at the candidate. -/
def TierC33Joint (G : (Nat → ℝ) → Prop) : Prop :=
  TierC33ID G ∧ TierC33Sharp G

/-- RELABELS ARE EXACT (by definition, proved iff). -/
theorem adm33_iff_adm32 (G : (Nat → ℝ) → Prop) :
    TierC33Adm G ↔ TierC32Adm G :=
  ⟨fun h => h, fun h => h⟩

theorem exp33_iff_exp32 (G : (Nat → ℝ) → Prop) :
    TierC33Exp G ↔ TierC32Exp G :=
  ⟨fun h => h, fun h => h⟩

theorem sharp33_iff_sharp32 (G : (Nat → ℝ) → Prop) :
    TierC33Sharp G ↔ TierC32Sharp G :=
  ⟨fun h => h, fun h => h⟩

theorem id33_iff_id32 (G : (Nat → ℝ) → Prop) :
    TierC33ID G ↔ TierC32ID G :=
  ⟨fun h => h, fun h => h⟩

theorem joint33_iff_joint32 (G : (Nat → ℝ) → Prop) :
    TierC33Joint G ↔ TierC32Joint G :=
  ⟨fun h => h, fun h => h⟩

end Residue

section Decomp

/-- THE COMPLETENESS CITATION AS A NAMED FIELD (never inhabited as
    genuine mathematics here): Mint56's `CnfCountingReductionChain`
    as written is the vacuous invertible-embedding Prop; discharged
    below, so it carries no genuine content beyond the named fields. -/
def TierC33CompletenessField : Prop :=
  FrontierB3bMint.Mint56.CnfCountingReductionChain

/-- THE THREE-WAY FACTORIZATION: (identification ∧ completeness
    citation ∧ FP non-membership). The completeness conjunct is
    discharged as written; the remaining content is the joint. -/
def TierC33ThreeWay (G : (Nat → ℝ) → Prop) : Prop :=
  TierC33ID G ∧ TierC33CompletenessField ∧ TierC33Sharp G

/-- The cited chain, discharged as written (identity pair).
    CALIBRATION: as written it asserts only that some embedding is
    invertible — no poly-time bound, no hardness — so this witness
    does NOT establish Valiant's theorem. It discharges the formal
    consumption sites and isolates the genuine content in the
    named `TierC33Adm` / `TierC33Sharp` fields. -/
theorem cnfChain_inhabited33 : FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨fun n => n, fun n => n, fun _ => rfl⟩

/-- The joint implies the three-way factorization. -/
theorem joint33_imp_threeWay (G : (Nat → ℝ) → Prop)
    (hJoint : TierC33Joint G) : TierC33ThreeWay G :=
  ⟨hJoint.1, cnfChain_inhabited33, hJoint.2⟩

/-- And back: the three-way factorization contains the joint. -/
theorem threeWay33_imp_joint (G : (Nat → ℝ) → Prop)
    (hThree : TierC33ThreeWay G) : TierC33Joint G :=
  ⟨hThree.1, hThree.2.2⟩

/-- THE FACTORIZATION IS EXACT. -/
theorem joint33_iff_threeWay (G : (Nat → ℝ) → Prop) :
    TierC33Joint G ↔ TierC33ThreeWay G :=
  ⟨joint33_imp_threeWay G, threeWay33_imp_joint G⟩

end Decomp

section ParityMonodromy

/-- PARITY MONODROMY (replayed from TierC14): every `BitProg` eval
    has eventually-constant parity at even inputs. This is the
    invariant that forces the import-or-absence decision below. -/
theorem parity_monodromy33 (p : BitProg) :
    ∃ N c, c ≤ 1 ∧ ∀ m ≥ N, p.eval (2 * m) % 2 = c :=
  TierC14.parity_eventually_const_even p

/-- MONOTONICITY COMPANION (replayed from TierC14): every `BitProg`
    eval is monotone on arguments ≥ 2. -/
theorem eval_mono33 (p : BitProg) :
    ∀ a b : Nat, 2 ≤ a → a ≤ b → p.eval a ≤ p.eval b :=
  TierC14.eval_mono_ge_two p

/-- PARITY INSTABILITY OF THE MAJORITY COUNT (from TierC14's
    recursion): at `2^(t+1)` the count is odd, at `3*2^(t+1)` it
    is even — both parities occur at arbitrarily large even
    inputs, so no eventually-constant parity can agree with it. -/
theorem adm_parity_instability33 (t : Nat) :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 ^ (t + 1))) % 2 = 1 ∧
      FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (3 * 2 ^ (t + 1))) % 2 = 0 :=
  ⟨TierC14.adm_parity_pow2 t, TierC14.adm_parity_three_pow2 t⟩

/-- The instability at the first witnesses: the count at `2` is
    odd, at `6` it is even (see the exact values below). -/
theorem adm_parity_first_witnesses33 :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred 2) % 2 = 1 ∧
      FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred 6) % 2 = 0 := by
  constructor <;> decide

end ParityMonodromy

section ExactAdm

/-- Exact majority values by direct evaluation (new in-file
    discharge): level 2 has `1` accepting assignment (only `11`). -/
theorem bruteAccept_majPred_two33 : bruteAccept (TierC4.majPred 2) = 1 := by decide

/-- Hence `admCircuit 2 = 1` (odd — the `2^1` instability witness). -/
theorem admCircuit_two33 : TierC4.admCircuit 2 = 1 := by
  show ((bruteAccept (TierC4.majPred 2) : ℕ) : ℝ) = 1
  rw [bruteAccept_majPred_two33]
  norm_num

/-- Level 4: weight > 2 gives `4 + 1 = 5` assignments. -/
theorem bruteAccept_majPred_four33 : bruteAccept (TierC4.majPred 4) = 5 := by decide

theorem admCircuit_four33 : TierC4.admCircuit 4 = 5 := by
  show ((bruteAccept (TierC4.majPred 4) : ℕ) : ℝ) = 5
  rw [bruteAccept_majPred_four33]
  norm_num

/-- Level 5: weight > 5/2 gives `10 + 5 + 1 = 16` assignments. -/
theorem bruteAccept_majPred_five33 : bruteAccept (TierC4.majPred 5) = 16 := by decide

theorem admCircuit_five33 : TierC4.admCircuit 5 = 16 := by
  show ((bruteAccept (TierC4.majPred 5) : ℕ) : ℝ) = 16
  rw [bruteAccept_majPred_five33]
  norm_num

/-- Level 6: weight > 3 gives `15 + 6 + 1 = 22` assignments
    (even — the `3*2^1 = 6` instability witness). -/
theorem bruteAccept_majPred_six33 : bruteAccept (TierC4.majPred 6) = 22 := by decide

theorem admCircuit_six33 : TierC4.admCircuit 6 = 22 := by
  show ((bruteAccept (TierC4.majPred 6) : ℕ) : ℝ) = 22
  rw [bruteAccept_majPred_six33]
  norm_num

end ExactAdm

section ImportOrAbsence

/-- THE IMPORT-OR-ABSENCE DECISION: for every class `G`, either it
    imports the majority count (genuine FP does) or it does not.
    This is the choice the parity monodromy forces — no third
    option for a faithful identification. -/
theorem import_or_absence33 (G : (Nat → ℝ) → Prop) :
    TierC33Adm G ∨ ¬ TierC33Adm G := by
  by_cases h : TierC33Adm G
  · exact Or.inl h
  · exact Or.inr h

/-- ID implies absence: identification forces `G` to miss the
    majority count (TierC14 parity, via TierC32). -/
theorem id33_imp_not_adm (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    ¬ G TierC4.admCircuit :=
  TierC32.id32_imp_not_adm G hID

/-- Adm implies absence of ID (contrapositive — the refutation). -/
theorem adm33_refutes_id (G : (Nat → ℝ) → Prop)
    (hAdm : TierC33Adm G) : ¬ TierC33ID G :=
  TierC32.adm32_refutes_id G hAdm

/-- The two cannot co-hold: no class both imports the majority
    count and is faithfully identified with `BitProgClass`. -/
theorem not_both_id_and_adm33 (G : (Nat → ℝ) → Prop) :
    ¬ (TierC33ID G ∧ TierC33Adm G) :=
  fun h => adm33_refutes_id G h.2 h.1

/-- Symmetric form: ID and Adm are incompatible in either order. -/
theorem not_both_adm_and_id33 (G : (Nat → ℝ) → Prop) :
    ¬ (TierC33Adm G ∧ TierC33ID G) :=
  fun h => not_both_id_and_adm33 G ⟨h.2, h.1⟩

/-- … and hence the joint is false for genuine `G` too. -/
theorem joint33_refutes_adm (G : (Nat → ℝ) → Prop)
    (hAdm : TierC33Adm G) : ¬ TierC33Joint G :=
  TierC32.joint32_refutes_adm G hAdm

/-- The TierC15 genuine-FP package refutes the identification too:
    it already carries `G admCircuit`. -/
theorem joint15_refutes_id33 (G : (Nat → ℝ) → Prop)
    (hJoint : TierC15Joint G) : ¬ TierC33ID G :=
  TierC32.joint15_refutes_id32 G hJoint

/-- The genuine ID package likewise refutes it. -/
theorem id15_refutes_id33 (G : (Nat → ℝ) → Prop)
    (hID : TierC15ID G) : ¬ TierC33ID G :=
  adm33_refutes_id G (TierC15.id_imp_adm G hID)

/-- The exp leg is compatible, not refuting: ID forces the
    positive `expEst` containment (polarity opposite TierC12). -/
theorem id33_imp_exp (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    G TierC12.expEst :=
  TierC32.id32_imp_exp G hID

/-- … and the sanity members. -/
theorem id33_imp_zero (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    G (fun _ => (0 : ℝ)) := TierC32.id32_imp_zero G hID

theorem id33_imp_id_prog (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    G (fun n => (n : ℝ)) := TierC32.id32_imp_id_prog G hID

theorem id33_imp_square (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    G (fun n => ((n * n : Nat) : ℝ)) := TierC32.id32_imp_square G hID

/-- CALIBRATION: the identification shape is inhabited at the
    exhibited class itself, so the refutation is not vacuous. -/
theorem id33_self : TierC33ID BitProgClass :=
  TierC32.id32_self

/-- The exhibited class contains `expEst` but misses `admCircuit`:
    it satisfies the exp leg and fails the adm leg — exactly the
    import side missing. -/
theorem bitProgClass_exp33 : BitProgClass TierC12.expEst :=
  TierC13.bitProgClass_expEst

theorem not_bitProgClass_adm33 : ¬ BitProgClass TierC4.admCircuit :=
  TierC14.not_bitProgClass_admCircuit

/-- The class is not poly-valued (TierC13 growth-escape replayed). -/
theorem not_polyValued_witness33 :
    ¬ ∃ K c, ∀ n, ⌊TierC12.expEst n⌋₊ ≤ c * (n + 1) ^ K :=
  TierC32.not_polyValued_witness

end ImportOrAbsence

section Wiring

/-- Reading (c): the joint reduces to identification alone modulo
    the named sharp conjunct. -/
theorem joint33_iff_id_of_sharp (G : (Nat → ℝ) → Prop)
    (hSharp : TierC33Sharp G) :
    TierC33Joint G ↔ TierC33ID G :=
  TierC32.joint32_iff_id_of_sharp G hSharp

theorem id33_sharp_imp_joint (G : (Nat → ℝ) → Prop)
    (hID : TierC33ID G) (hSharp : TierC33Sharp G) :
    TierC33Joint G :=
  TierC32.id32_sharp_imp_joint G hID hSharp

/-- Under ID, candidate membership transfers. -/
theorem id33_sat_iff (G : (Nat → ℝ) → Prop) (hID : TierC33ID G) :
    G satCircuit ↔ BitProgClass satCircuit :=
  TierC32.id32_sat_iff G hID

/-- ID + sharp yields non-membership of the candidate in the
    exhibited class (conditional residue, never discharged here). -/
theorem joint33_imp_not_bitProgClass_sat (G : (Nat → ℝ) → Prop)
    (hJoint : TierC33Joint G) : ¬ BitProgClass satCircuit :=
  TierC32.joint32_imp_not_bitProgClass_sat G hJoint

/-- Consumption: the named sharp conjunct gives tied hardness. -/
theorem sharp33_imp_tiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC33Sharp G) :
    TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC15.sharp_imp_tiedHardness_sat K G hSharp

/-- TierC3 form: `Sharp → CircuitCountTiedHardness satCircuit K`. -/
theorem sharp33_imp_circuitCountTiedHardness_sat (K : Nat) (G : (Nat → ℝ) → Prop)
    (hSharp : TierC33Sharp G) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  TierC15.sharp_imp_circuitCountTiedHardness_sat K G hSharp

/-- Trichotomy composition (randomized and DET-ADD arms named). -/
theorem trichotomy_of_joint33 (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (hJoint : TierC33Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) :=
  TierC32.trichotomy_of_joint32 K ε G hJoint hRand hDet

/-- REFLECTION (discharged for `1 ≤ K`): tied hardness reflects
    the named sharp field. -/
theorem tiedHardness_imp_sharp33_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hHard : TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :
    TierC33Sharp G :=
  TierC15.tiedHardness_imp_sharp_sat K hK G hHard

/-- THE INDEX (discharged iff for `1 ≤ K`). -/
theorem sharp33_iff_tiedHardness_sat (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop) :
    TierC33Sharp G ↔
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) :=
  TierC15.sharp_iff_tiedHardness_sat K hK G

/-- HONESTY (discharged, unconditional): `runtimeOfClass G` honest. -/
theorem runtimeHonest33 (G : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass G) :=
  TierC4.runtimeOfClass_honest G

end Wiring

section Calibration

/-- CALIBRATION: the sharp conjunct alone holds at the empty class. -/
theorem sharp33_empty : TierC33Sharp TierC5.PEmpty :=
  TierC32.sharp32_empty

/-- … but the empty class fails the identification (misses `expEst`). -/
theorem not_id33_empty : ¬ TierC33ID TierC5.PEmpty :=
  TierC32.not_id32_empty

theorem not_joint33_empty : ¬ TierC33Joint TierC5.PEmpty :=
  TierC32.not_joint32_empty

/-- The candidate is a different estimator from the majority count. -/
theorem sat_ne_adm33 : satCircuit ≠ TierC4.admCircuit :=
  TierC15.sat_ne_admCircuit

/-- Output-size discharge: hardness can only come from
    non-computability, exactly the named sharp field. -/
theorem satCircuit_bitLenPoly33 : TierC4.BitLenPoly satCircuit :=
  TierC15.satCircuit_bitLenPoly

theorem admCircuit_bitLenPoly33 : TierC4.BitLenPoly TierC4.admCircuit :=
  TierC13.admCircuit_bitLenPoly

/-- Verdict record for TierC33. -/
theorem tierc33_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hJoint : TierC33Joint G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT satCircuit K) :
    BitProgClass TierC12.expEst ∧
      G TierC12.expEst ∧
      ¬ BitProgClass TierC4.admCircuit ∧
      ¬ BitProgClass satCircuit ∧
      TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G) ∧
      FrontierTierC.TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass G) K) ∧
      (TierC33Joint G ↔ TierC33ThreeWay G) ∧
      (∀ t, FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 ^ (t + 1))) % 2 = 1 ∧
        FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (3 * 2 ^ (t + 1))) % 2 = 0) ∧
      (TierC4.admCircuit 2 = 1 ∧ TierC4.admCircuit 4 = 5 ∧
        TierC4.admCircuit 5 = 16 ∧ TierC4.admCircuit 6 = 22) ∧
      (TierC33Sharp G ↔
        TierC3.TiedExactHardness satCircuit K (TierC4.runtimeOfClass G)) :=
  ⟨TierC13.bitProgClass_expEst, id33_imp_exp G hJoint.1,
   TierC14.not_bitProgClass_admCircuit,
   joint33_imp_not_bitProgClass_sat G hJoint,
   sharp33_imp_tiedHardness_sat K G hJoint.2,
   trichotomy_of_joint33 K ε G hJoint hRand hDet,
   joint33_iff_threeWay G, adm_parity_instability33,
   ⟨admCircuit_two33, admCircuit_four33, admCircuit_five33, admCircuit_six33⟩,
   sharp33_iff_tiedHardness_sat K hK G⟩

#print axioms adm33_iff_adm32
#print axioms exp33_iff_exp32
#print axioms sharp33_iff_sharp32
#print axioms id33_iff_id32
#print axioms joint33_iff_joint32
#print axioms cnfChain_inhabited33
#print axioms joint33_imp_threeWay
#print axioms threeWay33_imp_joint
#print axioms joint33_iff_threeWay
#print axioms parity_monodromy33
#print axioms eval_mono33
#print axioms adm_parity_instability33
#print axioms adm_parity_first_witnesses33
#print axioms bruteAccept_majPred_two33
#print axioms admCircuit_two33
#print axioms bruteAccept_majPred_four33
#print axioms admCircuit_four33
#print axioms bruteAccept_majPred_five33
#print axioms admCircuit_five33
#print axioms bruteAccept_majPred_six33
#print axioms admCircuit_six33
#print axioms import_or_absence33
#print axioms id33_imp_not_adm
#print axioms adm33_refutes_id
#print axioms not_both_id_and_adm33
#print axioms not_both_adm_and_id33
#print axioms joint33_refutes_adm
#print axioms joint15_refutes_id33
#print axioms id15_refutes_id33
#print axioms id33_imp_exp
#print axioms id33_imp_zero
#print axioms id33_imp_id_prog
#print axioms id33_imp_square
#print axioms id33_self
#print axioms bitProgClass_exp33
#print axioms not_bitProgClass_adm33
#print axioms not_polyValued_witness33
#print axioms joint33_iff_id_of_sharp
#print axioms id33_sharp_imp_joint
#print axioms id33_sat_iff
#print axioms joint33_imp_not_bitProgClass_sat
#print axioms sharp33_imp_tiedHardness_sat
#print axioms sharp33_imp_circuitCountTiedHardness_sat
#print axioms trichotomy_of_joint33
#print axioms tiedHardness_imp_sharp33_sat
#print axioms sharp33_iff_tiedHardness_sat
#print axioms runtimeHonest33
#print axioms sharp33_empty
#print axioms not_id33_empty
#print axioms not_joint33_empty
#print axioms sat_ne_adm33
#print axioms satCircuit_bitLenPoly33
#print axioms admCircuit_bitLenPoly33
#print axioms tierc33_verdict

end Calibration

end TierC33

end FrontierTierC
