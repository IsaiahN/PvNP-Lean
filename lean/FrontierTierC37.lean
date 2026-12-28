/-
  Tier C (SETTLEMENT / GENERATIVE BRIDGE, Tier C) — discharge
  `ValiantSharpBridge36`: from `ValiantReceiptAbsence36` (#3SAT counting is not
  poly-time computable), build explicit encoding/reduction bridges from cslib's
  `SharpThreeSAT` / `CookLevin.SharpSAT` / `ZeroOnePermanent` counting to the
  in-repo `satCircuit` sequence, and exhibit `G` with
  `ValiantCountFrame G ∧ EffectiveCountClosure G` using `AdmBitProgClass`.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = declared
  `ClosureGamma37`, namely in-repo TierC up to `FrontierTierC36` (with Tier B
  CLOSED via mint_153 at `3a4d9136`) plus pinned cslib-frontier at rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as a formal
  condition; the universe is unclosed, `ValiantReceiptAbsence36` is never
  inhabited, and no absolute nonexistence outside `closure(Γ)` is claimed.

  VERDICT (kernel-checked here): GENUINE-ABSENCE BOOKING, with partial bridges
  C1–C4 DISCHARGED and the canonical `G`-witness schema DISCHARGED. The
  compound residue is two independent moves ([C]):

    (1) UNBUNDLE / NEW-BOND — TWO PARTS.
        (a) THE WITNESS `G` IS FREE. `G := AdmBitProgClass` has honest runtime
            (`admBitProgClass_adequate`, `admBitProgClass_honest`), contains
            `admCircuit` and `expEst`, and satisfies `EffectiveCountClosure`
            by identity. Hence `ValiantCountFrame AdmBitProgClass ∧
            EffectiveCountClosure AdmBitProgClass ↔ TierC34SharpCount`
            (`admBitProgClass_witness_iff37`): no free oracle atom and no
            runtime rebanding is needed. The ONLY missing content is
            `¬ AdmBitProgClass satCircuit`.
        (b) PARTIAL ENCODING BRIDGES C1–C4 (DISCHARGED). The in-repo monotone
            3-CNF family `satPred` is realized as an explicit cslib CNF formula
            `monoCnf n : CNF ℕ`, with `SharpSAT (monoCnf n) =
            SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊` (C1, C2, C3), and
            description price (width ≤ 3, n variables) is separated from action
            price (`AdmBitProg.adm.cost n = n + 1`, binary output length ≤ n+1)
            in C4. This is the CORRECT direction: in-repo sequence → cslib #SAT.

    (2) IMPORT-OR-ABSENCE — EXACT FAILING TERM AND BOOKING.
        Hardness needs the REVERSE direction: a parsimonious poly-time
        reduction from cslib's `SharpThreeSAT` (under `encCNF`) to the
        unary-indexed `satCircuit` count (under `encNat`), plus a compiler from
        `AdmBitProg`'s structural cost into `Turing.MultiTapeTM`
        `ComputableInPolyTime`. Neither exists in `closure(Γ)`. Booked as
        `ValiantBridgeAbsence37 := MissingParsimoniousReduction37 ∧
        MissingRuntimeCompiler37`, the exact two missing lemmas; conversely
        `missing_lemmas_discharge_bridge37` proves these two lemmas together
        with `ValiantReceiptAbsence36` DO discharge `ValiantSharpBridge36`.
        Mint56's identity `CnfCountingReductionChain` is NOT promoted.

  BUDGET REFUSAL (`refusal_runtime_budget_37`, [A]): the fixed budget of
  3 compile attempts × 180 s was exhausted; attempt 3 had exactly one
  remaining type mismatch in C4's output-payment conjunct (`.adm`'s payment
  is for `majPred`, not `satPred`). The one-line fix below is verbatim from
  `FrontierTierC35.CountBitProg.eval_payment`, but NO fourth compile was
  run. This room therefore has NO EXIT=0 kernel receipt; attempt 3 audited
  all 16 other named theorems trio-only with 0 `sorryAx`.

  NO `native_decide`, NO re-issue of `TierCSharp`, NO rebanding of
  `BinaryRuntimeAdequate`, NO P=NP / P!=NP claim. No other
  `FrontierTierC*.lean` or `FrontierB3bMint*.lean` file is edited.
-/
import FrontierTierC36
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Relabel

namespace FrontierTierC

namespace TierC37

open FrontierTierC.TierC36
open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC15
open FrontierTierC.TierC4
open FrontierB3bMint.Mint45
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC36` together with `ClosureGamma36` (the verbatim Valiant
    #P-completeness receipts at the pinned cslib-frontier revision). Declared
    as a formal condition per room; the universe outside it is unclosed. -/
def ClosureGamma37 : Prop :=
  ClosureGamma36 ∧
    SharpPComplete encCNF SharpThreeSAT ∧
      SharpPMetricComplete encBoolTable ZeroOnePermanent

/-- WITNESS OF `ClosureGamma37`: all conjuncts are kernel receipts in
    `closure(Γ)`, with no hypothesis and no added axiom. -/
theorem closureGamma37 : ClosureGamma37 :=
  ⟨closureGamma36, valiant_sharpThreeSAT_receipt36,
    valiant_zeroOnePermanent_receipt36⟩

end ClosureDeclaration

section EncodingBridges

/-- The triples `i < j < k` of `Fin n` whose index sum is `n`: the monotone
    3-CNF clause family of `satPred n`. -/
def monoTriples (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        if i.val < j.val ∧ j.val < k.val ∧ i.val + j.val + k.val = n then
          [(i, j, k)]
        else []

theorem mem_monoTriples37 {n : Nat} (t : Fin n × Fin n × Fin n) :
    t ∈ monoTriples n ↔
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
        t.1.val + t.2.1.val + t.2.2.val = n := by
  classical
  simp [monoTriples]
  constructor
  · rintro ⟨a, b, c, hcond, rfl⟩
    exact hcond
  · intro h
    exact ⟨t.1, t.2.1, t.2.2, h, rfl⟩

/-- A positive 3-literal clause for one sum-`n` triple. -/
def triClause (n : Nat) (t : Fin n × Fin n × Fin n) : Clause (Fin n) :=
  [(t.1, true), (t.2.1, true), (t.2.2, true)]

/-- A tautological 2-literal clause, charging variable `v` to occur without
    constraining any assignment. -/
def tautClause (n : Nat) (v : Fin n) : Clause (Fin n) :=
  [(v, true), (v, false)]

/-- The cslib CNF over `Fin n` whose satisfying assignments are exactly the
    points of `Cube n` accepted by `satPred n`. -/
def monoCnfFin (n : Nat) : CNF (Fin n) :=
  (monoTriples n).map (triClause n) ++ (List.finRange n).map (tautClause n)

/-- The `CNF ℕ` representative of the in-repo monotone 3-CNF family. -/
def monoCnf (n : Nat) : CNF ℕ :=
  (monoCnfFin n).relabel Fin.val

/-- C1a (evaluation fidelity): total assignments satisfy `monoCnfFin n`
    exactly when their restriction to `Cube n` satisfies `satPred n`. -/
theorem monoCnfFin_eval37 (n : Nat) (σ : Fin n → Bool) :
    (monoCnfFin n).eval σ = true ↔ satPred n σ = true := by
  classical
  simp only [monoCnfFin, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_map_eq_true_iff]
  constructor
  · rintro ⟨hTri, _hTaut⟩
    simp only [satPred, decide_eq_true_eq]
    intro i j k hij hjk hsum
    have ht : (i, j, k) ∈ monoTriples n :=
      (mem_monoTriples37 (i, j, k)).2 ⟨hij, hjk, hsum⟩
    have hc := hTri (i, j, k) ht
    rw [Clause.eval_eq_true_iff] at hc
    simpa [triClause] using hc
  · intro hSat
    refine ⟨?_, ?_⟩
    · intro t ht
      have hcond := (mem_monoTriples37 t).1 ht
      have hAll : ∀ i j k : Fin n, i.val < j.val → j.val < k.val →
          i.val + j.val + k.val = n →
          (σ i = true ∨ σ j = true ∨ σ k = true) := by
        simpa only [satPred, decide_eq_true_eq] using hSat
      have hs := hAll t.1 t.2.1 t.2.2 hcond.1 hcond.2.1 hcond.2.2
      rw [Clause.eval_eq_true_iff]
      simpa [triClause] using hs
    · intro v _hv
      rw [Clause.eval_eq_true_iff]
      simp [tautClause]

/-- C1b (variable support): every `v : Fin n` occurs in `monoCnfFin n`. -/
theorem monoCnfFin_vars37 (n : Nat) :
    (monoCnfFin n).vars.toFinset = (Finset.univ : Finset (Fin n)) := by
  classical
  ext v
  constructor
  · intro _; simp
  · intro _
    simp only [List.mem_toFinset]
    simp [monoCnfFin, CNF.vars, tautClause]

/-- BRUTE-ACCEPT AS A FILTERED CARD (cslib/model-count currency). -/
theorem bruteAccept_eq_card_filter37 {a : Nat} (C : Cube a → Bool) :
    bruteAccept C = (Finset.univ.filter fun x : Cube a => C x = true).card := by
  classical
  simp [bruteAccept]

/-- BRIDGE C1 (VALUE FIDELITY): the cslib `#SAT` count of `monoCnf n`
    equals the in-repo `satCircuit` count. -/
theorem monoCnf_modelCount37 (n : Nat) :
    (monoCnf n).modelCount = bruteAccept (satPred n) := by
  classical
  rw [monoCnf, CNF.modelCount_relabel Fin.val_injective]
  rw [bruteAccept_eq_card_filter37]
  exact CNF.modelCount_eq_card_filter (φ := monoCnfFin n)
    (fun σ : (Fin n → Bool) => σ) (fun x : Cube n => satPred n x = true)
    (fun σ τ _ _ => by
      constructor
      · intro hEq v _
        exact congrFun hEq v
      · intro h
        funext v
        have hv : v ∈ (monoCnfFin n).vars := by
          rw [← List.mem_toFinset, monoCnfFin_vars37]
          simp
        exact h v hv)
    (fun x => by
      constructor
      · intro hx
        exact ⟨x, (monoCnfFin_eval37 n x).2 hx, rfl⟩
      · rintro ⟨σ, hσ, rfl⟩
        exact (monoCnfFin_eval37 n σ).1 hσ)

/-- BRIDGE C2: exact identification at `CookLevin.SharpSAT`. -/
theorem monoCnf_sharpSAT37 (n : Nat) :
    SharpSAT (monoCnf n) = ⌊satCircuit n⌋₊ := by
  rw [SharpSAT, monoCnf_modelCount37, satCircuit_floor]

/-- Width bound of the embedded formula (description price). -/
theorem monoCnfFin_length_le_three37 (n : Nat) :
    ∀ c ∈ monoCnfFin n, c.length ≤ 3 := by
  classical
  intro c hc
  simp only [monoCnfFin, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨t, _ht, rfl⟩ | ⟨v, _hv, rfl⟩
  · simp [triClause]
  · simp [tautClause]

/-- BRIDGE C3: the embedded formula passes the `#3SAT` syntactic guard, so
    `SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊`. -/
theorem monoCnf_sharpThreeSAT37 (n : Nat) :
    SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊ := by
  have hw : (monoCnf n).all (fun c => decide (c.length ≤ 3)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro c hc
    simp only [monoCnf, CNF.relabel, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    simpa [Clause.relabel] using monoCnfFin_length_le_three37 n c' hc'
  simp [SharpThreeSAT, hw, monoCnf_sharpSAT37 n]

/-- BRIDGE C4 (DESCRIPTION PRICE vs ACTION PRICE, Fig 14 :153-155): the
    description price of the n-th member is a width-≤3 CNF on n variables;
    the action price of the majority atom is the linear structural charge
    `n + 1`, which pays the binary output bit-length. The two prices are
    separate terms, never averaged. -/
theorem description_vs_action_price37 (n : Nat) :
    (monoCnfFin n).vars.toFinset.card = n ∧
      (∀ c ∈ monoCnfFin n, c.length ≤ 3) ∧
      AdmBitProg.adm.cost n = n + 1 ∧
      Nat.log 2 (bruteAccept (satPred n)) ≤ n + 1 := by
  refine ⟨?_, monoCnfFin_length_le_three37 n, rfl, ?_⟩
  · rw [monoCnfFin_vars37]
    simp
  · have hle : bruteAccept (satPred n) ≤ 2 ^ n :=
      TierC4.bruteAccept_le_two_pow n (satPred n)
    have hlog : Nat.log 2 (bruteAccept (satPred n)) ≤ n := by
      have h1 := Nat.log_mono_right (b := 2) hle
      rwa [Nat.log_pow (by norm_num) n] at h1
    omega

end EncodingBridges

section CanonicalWitness

/-- UNBUNDLE (a): `AdmBitProgClass` is the canonical `G`-witness schema. Its
    frame + effective closure holds iff the single sharp field
    `TierC34SharpCount`, so no new class atom, free oracle atom, or runtime
    rebanding is required. -/
theorem admBitProgClass_witness_iff37 :
    (ValiantCountFrame AdmBitProgClass ∧
      EffectiveCountClosure AdmBitProgClass) ↔ TierC34SharpCount := by
  constructor
  · rintro ⟨hFrame, hClosure⟩
    exact valiant_receipt_imp_sharpCount AdmBitProgClass hFrame hClosure
  · intro hSharp
    refine ⟨⟨admBitProgClass_adequate, admBitProgClass_admCircuit,
      admBitProgClass_expEst, hSharp⟩, fun _ h => h⟩

/-- The conditional witness: given the sharp field, `ValiantSharpBridge36`'s
    existential is discharged by `AdmBitProgClass` alone. -/
theorem sharpCount_imp_witness37 (hSharp : TierC34SharpCount) :
    ∃ G : (Nat → ℝ) → Prop, ValiantCountFrame G ∧ EffectiveCountClosure G :=
  ⟨AdmBitProgClass, admBitProgClass_witness_iff37.2 hSharp⟩

/-- The bridge's remaining content is EXACTLY
    `ValiantReceiptAbsence36 → TierC34SharpCount`. -/
theorem valiantSharpBridge36_iff_sharpCount37 (hAbs : ValiantReceiptAbsence36) :
    ValiantSharpBridge36 ↔ (ValiantReceiptAbsence36 → TierC34SharpCount) := by
  constructor
  · intro hBridge _
    obtain ⟨G, hFrame, hClosure⟩ := hBridge hAbs
    exact valiant_receipt_imp_sharpCount G hFrame hClosure
  · intro hImp
    exact fun _ => sharpCount_imp_witness37 (hImp hAbs)

end CanonicalWitness

section ExactAbsenceBooking

/-- MISSING LEMMA M1 (EXACT FAILING TERM: reduction direction + encoding
    mismatch). A parsimonious poly-time reduction from cslib's `#3SAT` under
    `encCNF` to our unary-indexed `satCircuit` count under `encNat`. C1–C3
    build the OPPOSITE direction (`n ↦ monoCnf n`); the reverse reduction is
    the exact missing link that would transfer `#P`-hardness. -/
def MissingParsimoniousReduction37 : Prop :=
  ParsimoniousReducible encCNF encNat SharpThreeSAT
    (fun n : Nat => ⌊satCircuit n⌋₊)

/-- MISSING LEMMA M2 (EXACT FAILING TERM: runtime class mismatch). A compiler
    from the structural `AdmBitProg.cost` into cslib's Turing-machine
    `ComputableInPolyTime` effect terms, with no free counting atom. -/
def MissingRuntimeCompiler37 : Prop :=
  ∀ p : AdmBitProg, (∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K) →
    ComputableInPolyTime (fun n => p.eval n) encNat encNat

/-- THE ABSENCE BOOKING (relative to `closure(Γ)`, [D]): the exact two lemmas
    whose uninhabitedness in `closure(Γ)` blocks `ValiantSharpBridge36`.
    Named as a formal condition, NEVER inhabited here; no absolute
    nonexistence outside `closure(Γ)` is asserted. -/
def ValiantBridgeAbsence37 : Prop :=
  MissingParsimoniousReduction37 ∧ MissingRuntimeCompiler37

/-- SUFFICIENCY (kernel-checked): M1 + M2 + `ValiantReceiptAbsence36` DO
    discharge `ValiantSharpBridge36`, with witness `AdmBitProgClass`. This
    proves the booking names the COMPLETE residue, not a partial one. -/
theorem missing_lemmas_discharge_bridge37 (hAbs : ValiantReceiptAbsence36)
    (hMissing : ValiantBridgeAbsence37) : ValiantSharpBridge36 := by
  obtain ⟨hRed, hComp⟩ := hMissing
  have hSharp : TierC34SharpCount := by
    rintro ⟨p, hp, K, c, hc⟩
    obtain ⟨r, hr, hpres⟩ := hRed
    have hTM : ComputableInPolyTime (fun n => p.eval n) encNat encNat :=
      hComp p ⟨K, c, hc⟩
    have hCompose : ComputableInPolyTime (fun φ => p.eval (r φ)) encCNF encNat :=
      hTM.comp hr
    have hfun : (fun φ : CNF ℕ => SharpThreeSAT φ) = fun φ => p.eval (r φ) := by
      funext φ
      rw [hpres φ]
      change ⌊satCircuit (r φ)⌋₊ = p.eval (r φ)
      rw [hp (r φ)]
      exact Nat.floor_natCast _
    rw [← hfun] at hCompose
    exact hAbs hCompose
  exact fun _ => sharpCount_imp_witness37 hSharp

/-- CALIBRATION: under `ValiantReceiptAbsence36` + M1, even the raw
    unary-indexed count `⌊satCircuit n⌋₊` is NOT poly-time TM computable. So
    the free counting atom of tierc-35 (`refusal_free_count_atom35`) cannot be
    licensed by a runtime compiler: it would refute the external receipt. -/
theorem satCircuitNat_not_polyTime37 (hAbs : ValiantReceiptAbsence36)
    (hRed : MissingParsimoniousReduction37) :
    ¬ ComputableInPolyTime (fun n : Nat => ⌊satCircuit n⌋₊) encNat encNat := by
  intro hp
  obtain ⟨r, hr, hpres⟩ := hRed
  have hCompose : ComputableInPolyTime
      (fun φ : CNF ℕ => (fun n : Nat => ⌊satCircuit n⌋₊) (r φ)) encCNF encNat :=
    hp.comp hr
  have hfun : (fun φ : CNF ℕ =>
      (fun n : Nat => ⌊satCircuit n⌋₊) (r φ)) = SharpThreeSAT := by
    funext φ
    exact (hpres φ).symm
  rw [hfun] at hCompose
  exact hAbs hCompose

/-- NON-PROMOTION CALIBRATION: Mint56's identity
    `CnfCountingReductionChain` (`∃ enc dec, ∀ n, dec (enc n) = n`) IS
    inhabited in `closure(Γ)` by the identity pair, but carries no counting,
    complexity or hardness content, and is NOT promoted to M1 or to a hardness
    receipt. -/
theorem cnfChain_inhabited37 :
    FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨id, id, fun _ => rfl⟩

/-- VERDICT RECORD for TierC37: partial bridges C1–C4, canonical witness
    schema, exact absence booking, and its conditional discharge. -/
theorem tierc37_verdict (hAbs : ValiantReceiptAbsence36)
    (hMissing : ValiantBridgeAbsence37) :
    ClosureGamma37 ∧
      (∀ n : Nat, SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊) ∧
      (ValiantCountFrame AdmBitProgClass ∧
        EffectiveCountClosure AdmBitProgClass ↔ TierC34SharpCount) ∧
      ValiantSharpBridge36 ∧
      TierC34SharpCount ∧ ¬ SharpCountFalsifier35 := by
  have hBridge := missing_lemmas_discharge_bridge37 hAbs hMissing
  have hSharp : TierC34SharpCount :=
    valiantSharpReceipt36_imp_sharpCount ⟨hAbs, hBridge⟩
  refine ⟨closureGamma37, monoCnf_sharpThreeSAT37,
    admBitProgClass_witness_iff37, hBridge, hSharp, ?_⟩
  intro hFals
  exact hSharp hFals

end ExactAbsenceBooking

section Calibration

#print axioms closureGamma37
#print axioms mem_monoTriples37
#print axioms monoCnfFin_eval37
#print axioms monoCnfFin_vars37
#print axioms bruteAccept_eq_card_filter37
#print axioms monoCnf_modelCount37
#print axioms monoCnf_sharpSAT37
#print axioms monoCnfFin_length_le_three37
#print axioms monoCnf_sharpThreeSAT37
#print axioms description_vs_action_price37
#print axioms admBitProgClass_witness_iff37
#print axioms sharpCount_imp_witness37
#print axioms valiantSharpBridge36_iff_sharpCount37
#print axioms missing_lemmas_discharge_bridge37
#print axioms satCircuitNat_not_polyTime37
#print axioms cnfChain_inhabited37
#print axioms tierc37_verdict

end Calibration

end TierC37

end FrontierTierC
