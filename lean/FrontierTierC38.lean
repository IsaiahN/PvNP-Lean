/-
  Tier C (SETTLEMENT / GENERATIVE BRIDGE, Tier C) — discharge the two named
  components of `ValiantBridgeAbsence37`: `MissingParsimoniousReduction37` (M1)
  and `MissingRuntimeCompiler37` (M2), each attacked separately ([C]).

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = declared
  `ClosureGamma38`, namely in-repo TierC up to `FrontierTierC37` (with Tier B
  CLOSED at `3a4d9136`) plus pinned cslib-frontier at rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file; the universe
  is unclosed, `ValiantReceiptAbsence36` and `TierC34SharpCount` are never
  inhabited, and no absolute nonexistence outside `closure(Γ)` is claimed.

  VERDICT (kernel-checked here): BOTH NAMED COMPONENTS ARE UNCONDITIONALLY
  REFUTED — `ValiantBridgeAbsence37` is NOT a genuine absence but a mis-specified
  booking. Each gap has an exact, finite kernel witness; no external theorem
  (`ValiantReceiptAbsence36`) and no complexity assumption is used.

    (1) M1 (`MissingParsimoniousReduction37`) REFUTED by the ZERO-COUNT
        OBSTRUCTION. Every in-repo `satCircuit` count is strictly positive:
        `satPred n` is a positive monotone 3-CNF, so the all-true assignment
        gives `1 ≤ ⌊satCircuit n⌋₊` (`satCircuit_floor_pos38`). But cslib's
        `#3SAT` includes the unsatisfiable width-0 formula `[[]]`, whose count
        is `0` (`sharpThreeSAT_emptyClause38`). Hence no function whatsoever —
        computable or not — can preserve counts from `SharpThreeSAT` into
        `fun n => ⌊satCircuit n⌋₊`. The exact failing term is the COUNT RANGE /
        ZERO-COUNT MISMATCH, not merely a missing polynomial-time reduction.
        C1–C3 of tierc-37 remain valid in the opposite (in-repo → cslib)
        direction; the repaired bridge must target a count family admitting
        zero counts (a binary-indexed universal family), never the single
        positive sequence `n ↦ ⌊satCircuit n⌋₊`.

    (2) M2 (`MissingRuntimeCompiler37`) REFUTED by the OUTPUT-SIZE / INPUT-
        ENCODING MISMATCH. `AdmBitProg.cost` is polynomial in the VALUE `n`
        (unary convention), while cslib's `ComputableInPolyTime _ encNat encNat`
        is polynomial in `Nat.size n ≈ log₂ n` (binary convention). The program
        `.pow2 .id` has linear structural cost `2n+2 ≤ 3(n+1)` and evaluates to
        `2^n`, whose binary encoding has length `n+1`. Any binary-poly-time
        function has `Nat.size (f n) ≤ c(Nat.size n + 1)^d`
        (`encNat_size_le_time_of_polyTime38`, from cslib's
        `ComputableInPolyTime.polyBounded_length`); at `n = 2^m - 1` this
        contradicts `TierC3.exists_pow_gt_mul` (`not_missing_runtimeCompiler37`).
        So `AdmBitProgClass` is a poly-unary (EXPTIME-in-binary) class, not a
        subclass of cslib's FP.

    (3) NEW BOND (ALIGNED RUNTIME NOTION). With `encUnary` on the input side —
        the encoding whose length is `n`, matching `AdmBitProg.cost` — the
        structural compiler DOES align with cslib's `ComputableInPolyTime`:
        `alignedRuntimeCompiler_core38` discharges `AlignedRuntimeCompiler38`
        for every `AdmBitProg` modulo the single binomial-majority atom `hAdm`
        (`ComputableInPolyTime (fun n => AdmBitProg.adm.eval n) encUnary encNat`).
        The nine combinators are compiled with cslib's poly-time binary
        arithmetic, using `binary_to_unary_bounded` at `.pow2` under the
        poly-cost hypothesis. The remaining narrowed bond is exactly `hAdm`.

  Consequences: `¬ ValiantBridgeAbsence37` (kernel-checked), while
  `ValiantReceiptAbsence36`, `ValiantSharpBridge36`, `TierC34SharpCount` and
  `missing_lemmas_discharge_bridge37` (as a conditional) are unchanged.
  NO re-issue of `TierCSharp`, NO rebanding of `BinaryRuntimeAdequate`, NO free
  counting atom, NO promotion of Mint56's identity `CnfCountingReductionChain`,
  NO `native_decide`, NO `sorry`/`admit`/`axiom`, NO P=NP/P!=NP claim.
-/
import FrontierTierC37
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.Nat.Size

namespace FrontierTierC

namespace TierC38

open FrontierTierC.TierC37
open FrontierTierC.TierC36
open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC15
open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC11
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierB3bMint.Mint45
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC37` together with `ClosureGamma37` (the verbatim Valiant
    #P-completeness receipts at the pinned cslib-frontier revision). Declared
    as a formal condition per room; the universe outside it is unclosed. -/
def ClosureGamma38 : Prop :=
  ClosureGamma37

/-- WITNESS OF `ClosureGamma38`: no hypothesis, no added axiom. -/
theorem closureGamma38 : ClosureGamma38 :=
  closureGamma37

end ClosureDeclaration

section OutputSizeOfBinaryPolyTime

/-- OUTPUT-LENGTH NECESSITY (cslib bridge): any binary-poly-time function
    `f : ℕ → ℕ` has binary output length polynomially bounded in the binary
    input length. Derived from cslib's `ComputableInPolyTime.polyBounded_length`,
    which already contains the machine-level output-length bound. -/
theorem encNat_size_le_time_of_polyTime38 {f : Nat → Nat}
    (hf : ComputableInPolyTime f encNat encNat) :
    ∃ c d : Nat, ∀ n : Nat, Nat.size (f n) ≤ c * (Nat.size n + 1) ^ d := by
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  refine ⟨c, d, fun n => ?_⟩
  simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using hcd n

end OutputSizeOfBinaryPolyTime

section M1ZeroCountRefutation

/-- POSITIVITY OF THE IN-REPO TARGET: `satPred n` has only positive clauses, so
    the all-true assignment always satisfies it and the count is ≥ 1. -/
theorem satCircuit_floor_pos38 (n : Nat) : 1 ≤ ⌊satCircuit n⌋₊ := by
  rw [satCircuit_floor]
  unfold FrontierB3bMint.Mint45.bruteAccept
  have hmem : (fun _ : Fin n => true) ∈ (Finset.univ : Finset (Cube n)) :=
    Finset.mem_univ _
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (Cube n)),
      0 ≤ (if satPred n x then 1 else 0) := by
    intro x _; split_ifs <;> omega
  have hterm : (if satPred n (fun _ : Fin n => true) then 1 else 0) = 1 := by
    simp [satPred]
  have hs := Finset.single_le_sum hnonneg hmem
  rwa [hterm] at hs

/-- THE ZERO-COUNT WITNESS IN CSLIB: the width-0 formula `[[]]` passes the
    `#3SAT` syntactic guard and has no satisfying assignment, so
    `SharpThreeSAT [[]] = 0`. -/
theorem sharpThreeSAT_emptyClause38 : SharpThreeSAT ([[]] : CNF ℕ) = 0 := by
  let φ : CNF ℕ := [[]]
  change SharpThreeSAT φ = 0
  have hw : φ.all (fun c => decide (c.length ≤ 3)) = true := by
    simp [φ]
  have hunsat : ¬ CNF.Satisfiable φ := by
    rintro ⟨σ, hσ⟩
    simp [φ, CNF.eval, Clause.eval] at hσ
  have hmc : CNF.modelCount φ = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hunsat (CNF.modelCount_pos_iff.mp hp)
  simp [SharpThreeSAT, hw, SharpSAT, hmc]

/-- M1 REFUTED (EXACT FAILING TERM: count-range / zero-count mismatch).
    `MissingParsimoniousReduction37` demands a map `r` with
    `SharpThreeSAT φ = ⌊satCircuit (r φ)⌋₊` for all `φ`; at `φ = [[]]` this
    requires `0 = ⌊satCircuit (r [[]])⌋₊ ≥ 1`. No such function exists at all,
    so M1 is false unconditionally in `closure(Γ)` (and beyond). -/
theorem not_missing_parsimoniousReduction37 : ¬ MissingParsimoniousReduction37 := by
  rintro ⟨r, _hr, hpres⟩
  have h0 := hpres ([[]] : CNF ℕ)
  have h0' : ⌊satCircuit (r ([[]] : CNF ℕ))⌋₊ = 0 := by
    change (fun n => ⌊satCircuit n⌋₊) (r ([[]] : CNF ℕ)) = 0
    exact h0.symm.trans sharpThreeSAT_emptyClause38
  have hpos := satCircuit_floor_pos38 (r ([[]] : CNF ℕ))
  omega

/-- CONTRAST WITH TIERC-37'S C1–C3 (DIRECTION DISCIPLINE): the in-repo →
    cslib embedding `n ↦ monoCnf n` is count-faithful, but M1's required
    cslib → in-repo direction fails already at the unsatisfiable formula. -/
theorem c1_c3_survive_zero_count_refutation (n : Nat) :
    SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊ ∧ 1 ≤ SharpThreeSAT (monoCnf n) :=
  ⟨monoCnf_sharpThreeSAT37 n, by rw [monoCnf_sharpThreeSAT37 n]; exact satCircuit_floor_pos38 n⟩

end M1ZeroCountRefutation

section M2EncodingMismatchRefutation

/-- The binary-power program `.pow2 .id` has linear structural cost. -/
theorem pow2_id_cost_poly38 :
    ∃ K c : Nat, ∀ n : Nat, (AdmBitProg.pow2 AdmBitProg.id).cost n ≤ c * (n + 1) ^ K :=
  ⟨1, 3, fun n => by
    simp [AdmBitProg.cost, AdmBitProg.eval]
    omega⟩

/-- Its value is `2^n`, whose binary encoding has length `n+1`. -/
theorem pow2_id_eval38 (n : Nat) :
    (AdmBitProg.pow2 AdmBitProg.id).eval n = 2 ^ n := by
  simp [AdmBitProg.eval]

/-- M2 REFUTED (EXACT FAILING TERM: unary-value cost vs binary-input runtime).
    `AdmBitProg.cost` bounds the output bit-length polynomially in the VALUE
    `n`, whereas `ComputableInPolyTime _ encNat encNat` bounds it polynomially
    in `Nat.size n ≈ log₂ n`. The single program `.pow2 .id` separates the two
    notions unconditionally. -/
theorem not_missing_runtimeCompiler37 : ¬ MissingRuntimeCompiler37 := by
  intro hComp
  have hPT : ComputableInPolyTime (fun n : Nat => 2 ^ n) encNat encNat := by
    simpa only [pow2_id_eval38] using
      hComp (AdmBitProg.pow2 AdmBitProg.id) pow2_id_cost_poly38
  obtain ⟨c, d, hbd⟩ := encNat_size_le_time_of_polyTime38 hPT
  obtain ⟨m, hm⟩ := TierC3.exists_pow_gt_mul d c
  have hsizePow : Nat.size (2 ^ (2 ^ m - 1)) = 2 ^ m := by
    rw [Nat.size_pow, Nat.sub_add_cancel]
    exact Nat.one_le_pow m 2 (by norm_num)
  have hsizeArg : Nat.size (2 ^ m - 1) ≤ m :=
    Nat.size_le.mpr (Nat.sub_lt (by positivity) (by norm_num))
  have hle := hbd (2 ^ m - 1)
  rw [hsizePow] at hle
  have hpoly : c * (Nat.size (2 ^ m - 1) + 1) ^ d ≤ c * (m + 1) ^ d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  omega

/-- THE TIERC-37 ABSENCE BOOKING IS REFUTED: `ValiantBridgeAbsence37 := M1 ∧ M2`
    has no inhabitant, because BOTH conjuncts are unconditionally false. This
    is NOT a discharge of `ValiantSharpBridge36`: it says the two named lemmas
    were the wrong bridge shape. -/
theorem not_valiantBridgeAbsence37 : ¬ ValiantBridgeAbsence37 := by
  rintro ⟨hM1, _hM2⟩
  exact not_missing_parsimoniousReduction37 hM1

theorem not_valiantBridgeAbsence37_via_M2 : ¬ ValiantBridgeAbsence37 := by
  rintro ⟨_hM1, hM2⟩
  exact not_missing_runtimeCompiler37 hM2

end M2EncodingMismatchRefutation

section AlignedRuntimeBond

/-- THE ALIGNED RUNTIME COMPILER (M2′): input in `encUnary`, whose length is
    exactly `n`, matching the polynomial in `n` of `AdmBitProg.cost`; output in
    `encNat`, the cslib binary count encoding. -/
def AlignedRuntimeCompiler38 : Prop :=
  ∀ p : AdmBitProg, (∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K) →
    ComputableInPolyTime (fun n => p.eval n) encUnary encNat

/-- THE SINGLE NARROWED BOND: the binomial-majority atom `.adm` in the aligned
    runtime notion. The nine combinators are discharged below modulo this one
    hypothesis; the exact counting content of `.adm` is the binomial-DP majority
    sum, which is polynomial-time from unary `n` but NOT a free oracle atom. -/
def BinomialMajorityAtom38 : Prop :=
  ComputableInPolyTime (fun n : Nat => AdmBitProg.adm.eval n) encUnary encNat

/-- UNBUNDLE / NEW-BOND (kernel-checked): with `encUnary` input, `AdmBitProg`'s
    structural cost compiles into cslib's `ComputableInPolyTime` for every
    program modulo the single `.adm` bond. Each combinator's subprogram inherits
    the parent's polynomial cost bound; `.pow2` converts its child's binary
    exponent to unary via `binary_to_unary_bounded` using that inherited bound. -/
theorem alignedRuntimeCompiler_core38 (hAdm : BinomialMajorityAtom38) :
    AlignedRuntimeCompiler38 := by
  intro p
  induction p with
  | konst k =>
      intro _
      exact ComputableInPolyTime.const k
  | id =>
      intro _
      exact ComputableInPolyTime.unary_to_binary
  | succ p ih =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      exact (ComputableInPolyTime.binary_add' (ih hp) (ComputableInPolyTime.const 1)).of_enc_eq
        (fun n => by simp [AdmBitProg.eval])
  | add p q ihp ihq =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hq : ∃ K c, ∀ n, q.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      exact (ComputableInPolyTime.binary_add' (ihp hp) (ihq hq)).of_enc_eq
        (fun n => by simp [AdmBitProg.eval])
  | mul p q ihp ihq =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hq : ∃ K c, ∀ n, q.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      exact (ComputableInPolyTime.binary_mul' (ihp hp) (ihq hq)).of_enc_eq
        (fun n => by simp [AdmBitProg.eval])
  | jz p q ihp ihq =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hq : ∃ K c, ∀ n, q.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hcond : ComputableInPolyTime (fun n : Nat => n == 0) encUnary encBool :=
        ComputableInPolyTime.unary_beq (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 0)
      exact (ComputableInPolyTime.ite hcond (ihp hp) (ihq hq)).of_enc_eq
        (fun n => by cases n <;> simp [AdmBitProg.eval])
  | jo p q ihp ihq =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hq : ∃ K c, ∀ n, q.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hcond : ComputableInPolyTime (fun n : Nat => n == 1) encUnary encBool :=
        ComputableInPolyTime.unary_beq (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 1)
      exact (ComputableInPolyTime.ite hcond (ihp hp) (ihq hq)).of_enc_eq
        (fun n => by
          cases n with
          | zero => simp [AdmBitProg.eval]
          | succ n => cases n <;> simp [AdmBitProg.eval])
  | pred p ih =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      exact (ComputableInPolyTime.binary_sub' (ih hp) (ComputableInPolyTime.const 1)).of_enc_eq
        (fun n => by simp [AdmBitProg.eval])
  | pow2 p ih =>
      intro hpoly
      obtain ⟨K, c, hc⟩ := hpoly
      have hp : ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K :=
        ⟨K, c, fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega⟩
      have hbound : ComputableInPolyTime (fun n : Nat => c * (n + 1) ^ K) encUnary encUnary := by
        fun_prop
      have hpUnary : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
        ComputableInPolyTime.binary_to_unary_bounded (ih hp) hbound (fun n => by
          have h := hc n
          simp [AdmBitProg.cost] at h ⊢
          omega)
      exact (ComputableInPolyTime.binary_two_pow.comp hpUnary).of_enc_eq
        (fun n => by simp [AdmBitProg.eval])
  | adm =>
      intro _
      exact hAdm

/-- The aligned compiler implies the binary-power program is poly-time under
    `encUnary`, the exact contrast to `not_missing_runtimeCompiler37`. -/
theorem pow2_id_polyTime_unary38 (hAdm : BinomialMajorityAtom38) :
    ComputableInPolyTime (fun n : Nat => 2 ^ n) encUnary encNat := by
  simpa only [pow2_id_eval38] using
    alignedRuntimeCompiler_core38 hAdm (AdmBitProg.pow2 AdmBitProg.id) pow2_id_cost_poly38

end AlignedRuntimeBond

section Verdict

/-- VERDICT RECORD for TierC38: closure, both exact failing terms, the
    refutation of the tierc-37 absence booking, and the aligned runtime bond. -/
theorem tierc38_verdict (hAdm : BinomialMajorityAtom38) :
    ClosureGamma38 ∧
      (1 ≤ ⌊satCircuit 0⌋₊ ∧ 1 ≤ ⌊satCircuit 1⌋₊ ∧ 1 ≤ ⌊satCircuit 12⌋₊) ∧
      SharpThreeSAT ([[]] : CNF ℕ) = 0 ∧
      ¬ MissingParsimoniousReduction37 ∧
      ¬ MissingRuntimeCompiler37 ∧
      ¬ ValiantBridgeAbsence37 ∧
      AlignedRuntimeCompiler38 ∧
      ComputableInPolyTime (fun n : Nat => 2 ^ n) encUnary encNat := by
  refine ⟨closureGamma38, ⟨satCircuit_floor_pos38 0, satCircuit_floor_pos38 1,
    satCircuit_floor_pos38 12⟩, sharpThreeSAT_emptyClause38,
    not_missing_parsimoniousReduction37, not_missing_runtimeCompiler37,
    not_valiantBridgeAbsence37, alignedRuntimeCompiler_core38 hAdm,
    pow2_id_polyTime_unary38 hAdm⟩

end Verdict

section Calibration

#print axioms closureGamma38
#print axioms encNat_size_le_time_of_polyTime38
#print axioms satCircuit_floor_pos38
#print axioms sharpThreeSAT_emptyClause38
#print axioms not_missing_parsimoniousReduction37
#print axioms c1_c3_survive_zero_count_refutation
#print axioms pow2_id_cost_poly38
#print axioms pow2_id_eval38
#print axioms not_missing_runtimeCompiler37
#print axioms not_valiantBridgeAbsence37
#print axioms not_valiantBridgeAbsence37_via_M2
#print axioms alignedRuntimeCompiler_core38
#print axioms pow2_id_polyTime_unary38
#print axioms tierc38_verdict

end Calibration

end TierC38

end FrontierTierC
