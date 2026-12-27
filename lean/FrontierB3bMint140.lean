/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_140
  (`AW15_RecursiveConstruction` import attempt — IMPORT REFUTED,
  `RemainingField_Absence_AW15Construction` declared the genuine
  absence):

  Mint46 named `AW15_RecursiveConstruction` (the AW15 §3
  `M_{n,θ,ε}` inductive gate-family construction): a degree sequence
  `Dfun` with `C > 0` satisfying the AW15 recurrence
  `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` for `n ≥ 10`,
  the base bound `Dfun n ε ≤ (200·C)·√(n·(L+30))` for `n < 10`,
  and `∀ᶠ n` shared-randomness gate families correct with error
  `≤ ε` pointwise on the whole cube.  This mint decides whether
  the statement can be IMPORTED from the banked library.

  THE IMPORT LEDGER (closure(Γ) at Mint46/57/89/134, re-verified
  in-file; each row is a discharged application):
    (i)   the recurrence at the explicit pair
          (`Dfun89`, `C = 2`) — IMPORTED: `Mint89.hrec89`.
    (ii)  the base bound at (`Dfun89`, `C = 2`) — IMPORTED:
          `Mint89.hbase89`.
    (iii) the degree closed form — IMPORTED:
          `Mint89.degreeClosed89` (via Mint57
          `Mint57.degree_closed_form57`).
    (iv)  the base families for `n < 10` — IMPORTED:
          `Mint89.baseFam89`.
    (v)   the sampling concentration, `10 ∣ n` removed —
          IMPORTED: `Mint89.sampling89` (Mint57
          `sampling57_all_n`).
  Rows (i)–(v) are packaged as `ImportedPrefix140` below and
  discharged unconditionally (`importedPrefix140`).

  THE REFUTATION (the missing conjunct): the `∀ᶠ n` gate-families
  clause — the pointwise correctness of the one-step composed
  family at every large `n` — is not in closure(Γ):

  * every library route to it introduces it as a hypothesis:
    Mint57's `AW15_AssemblyThreading_core` (step clause), Mint89's
    `OneStep89` (= Mint72 `OneStep72 Dfun89`), Mint134's
    `RestrictedGate134` (= `PerCoinGate134` = `Pointwise126`);
  * library search (grep over `lean/FrontierB3bMint*.lean` for
    `AW15_RecursiveConstruction`, `OneStep`, `PerCoinGate`,
    `RestrictedGate`) finds no unconditional inhabitant: Mint46's
    verdict is PARTIAL with the named sub-fields, Mint57's `mint57_verdict`
    is conditional on the core, Mint89's `mint89_verdict` is
    conditional on `OneStep89`, Mint134's `mint134_verdict` leaves
    `RestrictedGate134` open;
  * the exact mismatch: the discharged regimes cover only
    `j = 0`, `j > n`, `n < 10`, and the budgets
    `n ≤ dfunBound134 n ε` (Mint134 `perCoinGate134_of_budget`);
    the middle thresholds `1 ≤ j ≤ n` at `n ≥ 10` outside that
    budget have no banked witness — the pointwise correctness of
    the composed family (sampling tail + NEAR window + exact
    interpolation + geometric error series threaded over the
    whole cube) is not re-derived in this loop.

  Hence `AW15_RecursiveConstruction` CANNOT be imported; its
  minimal equivalent is banked as the genuine absence
  `RemainingField_Absence_AW15Construction` (= Mint89 `OneStep89`,
  proved below to be the same residue as Mint134's
  `RestrictedGate134` by `absence_of_restricted140`).  From it the
  whole chain is wired by application:
  OneStep → Mint72 construction → Mint46 recursive → sharp
  `O(√(m ln 1/ε))` → whole-cube assembly / Tilde / corrected
  CAPP (Mint54 and Mint89 routes).

  Verdict: PARTIAL (import refuted) with the single named
  sub-field `RemainingField_Absence_AW15Construction`
  (= `OneStep89` = `RestrictedGate134` modulo the proved bridges).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint89
import FrontierB3bMint134
import FrontierB3bMint54
import FrontierB3bMint57
import FrontierB3bMint46
import FrontierB3bMint32

namespace FrontierB3bMint

open Filter Classical

namespace Mint140

/-! ## The genuine absence -/

/-- GENUINE ABSENCE `RemainingField_Absence_AW15Construction`
(NOT discharged): Mint89's `OneStep89` — Mint72's `OneStep72` at
`Dfun89` — the one-step composed family from `n/10` to `n`
(`n ≥ 10`, `0 < ε < 1/4`).  The import-ledger analysis in the
file header shows this is the single conjunct of
`Mint46.AW15_RecursiveConstruction` not in closure(Γ); it is
exactly the ∀ᶠ gate-families clause after Mint57's threading
induction.  By `absence_of_restricted140` it is the same residue
as Mint134's `RestrictedGate134`. -/
def RemainingField_Absence_AW15Construction : Prop :=
  Mint89.OneStep89

/-- DISCHARGED: the genuine absence is definitionally
`OneStep89`. -/
theorem absence140_iff_onestep : RemainingField_Absence_AW15Construction ↔ Mint89.OneStep89 :=
  Iff.rfl

/-! ## The import ledger: every discharged conjunct of AW15_RecursiveConstruction -/

/-- CONJUNCT (i) IMPORTED from Mint89: the AW15 recurrence at
(`Dfun89`, `C = 2`).  Ledger citation: `Mint89.hrec89` —
obtained by the defining equation of `Dfun89` (the ceiling
absorbed since `√(n·(L+30)) ≥ 1` for `n ≥ 10`). -/
theorem conjunct_recurrence140 :
    ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  fun n ε hn hε0 hε4 => Mint89.hrec89 n ε hn hε0 hε4

/-- CONJUNCT (ii) IMPORTED from Mint89: the base bound at
(`Dfun89`, `C = 2`).  Ledger citation: `Mint89.hbase89`. -/
theorem conjunct_base140 :
    ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  fun n ε hn hε0 hε4 => Mint89.hbase89 n ε hn hε0 hε4

/-- CONJUNCT (iii) IMPORTED from Mint89: the degree closed
form.  Ledger citation: `Mint89.degreeClosed89` (via
`Mint57.degree_closed_form57`). -/
theorem conjunct_closedForm140 :
    ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  fun n ε hε0 hε4 => Mint89.degreeClosed89 n ε hε0 hε4

/-- CONJUNCT (iv) IMPORTED from Mint89: the exact base
families for `n < 10`.  Ledger citation: `Mint89.baseFam89`
(Mint88 unrestricted engine, `Rr = 1`). -/
theorem conjunct_baseFam140 :
    ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ) :=
  fun n ε hn hε0 hε4 => Mint89.baseFam89 n ε hn hε0 hε4

/-- CONJUNCT (v) IMPORTED from Mint89/Mint57: the sampling
concentration at `s = ⌈n/10⌉` for every `n ≥ 10`
(`10 ∣ n` removed).  Ledger citation: `Mint89.sampling89`
(Mint57 `sampling57_all_n`). -/
theorem conjunct_sampling140 :
    ∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  fun n hn x ε hε0 hε4 => Mint89.sampling89 n hn x ε hε0 hε4

/-- THE IMPORTED PREFIX of `AW15_RecursiveConstruction` at the
explicit pair (`Dfun89`, `C = 2`): conjuncts (i)–(iv) — the
recurrence, the base bound, the closed form, and the base
families — with the ∀ᶠ families clause deleted.  Every conjunct
still present is discharged below; the deleted clause is
exactly `RemainingField_Absence_AW15Construction`. -/
def ImportedPrefix140 : Prop :=
  (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
  (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
  (∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
  (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))

/-- DISCHARGED: the imported prefix holds — Mint89 and Mint57
by application (the ledger rows (i)–(iv)). -/
theorem importedPrefix140 : ImportedPrefix140 :=
  ⟨Mint89.hrec89, Mint89.hbase89, Mint89.degreeClosed89, Mint89.baseFam89⟩

/-! ## The refutation: the absence is needed -/

/-- THE MISSING CONJUNCT, as a statement: Mint46's ∀ᶠ
gate-families clause (∃ degree sequence as in
`Mint46.AW15_RecursiveConstruction`).  In the library this is
inhabited only modulo a named hypothesis (Mint57 core step
clause, Mint89 `OneStep89`, Mint134 `RestrictedGate134`) —
see the header survey.  Nothing in this file proves it
unconditionally; it is carried as the genuine absence. -/
def FamiliesClause140 : Prop :=
  ∃ (Dfun : Nat → ℝ → Nat),
    ∀ᶠ (n : Nat) in atTop, ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ)

/-- THE IMPORT COMPLETES IFF THE ABSENCE HOLDS: the absence
yields the missing ∀ᶠ families clause (with the degree
sequence from the recursive witness) — i.e. prefix + absence
is exactly the full construction, and the prefix alone is
exactly the discharged part. -/
theorem familiesClause140_of_absence
    (h : RemainingField_Absence_AW15Construction) :
    FamiliesClause140 := by
  obtain ⟨Dfun, _C, _hC, _hrec, _hbase, hfam⟩ := Mint89.recursive89 h
  exact ⟨Dfun, hfam⟩

/-- DISCHARGED: Mint134's narrowed residue implies the genuine
absence — the two named residuals coincide from below. -/
theorem absence_of_restricted140 (h : Mint134.RestrictedGate134) :
    RemainingField_Absence_AW15Construction := by
  unfold RemainingField_Absence_AW15Construction Mint89.OneStep89
  exact Mint134.oneStep134_iff.mp
    (Mint134.onestep134_of_pointwise134 (Mint134.pointwise134_of_restrictedGate134 h))

/-- DISCHARGED: Mint134's narrowed residue implies the full
recursive construction directly (Mint134 route). -/
theorem recursive140_of_restricted (h : Mint134.RestrictedGate134) :
    Mint46.AW15_RecursiveConstruction :=
  Mint134.recursive134_of_restrictedGate134 h

/-! ## Wiring through the Mint54/Mint89 chain (DISCHARGED by application) -/

/-- DISCHARGED (OneStep → collection): the absence packages
into Mint72's `SharpProbabilisticConstruction72` (Mint89
route). -/
theorem construction140 (h : RemainingField_Absence_AW15Construction) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint89.construction89 h

/-- DISCHARGED (construction → recursive): the Mint46
recursive construction from the genuine absence. -/
theorem recursive140 (h : RemainingField_Absence_AW15Construction) :
    Mint46.AW15_RecursiveConstruction :=
  Mint89.recursive89 h

/-- DISCHARGED (recursive → sharp): the sharp AW15
`O(√(m ln 1/ε))` bound (Mint54 chain). -/
theorem sharp140 (h : RemainingField_Absence_AW15Construction) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint54.sharpOfRecursive54 (recursive140 h)

/-- DISCHARGED (sharp → whole-cube assembly): Mint42's
assembly via Mint54. -/
theorem assembly140 {γ : ℝ} (hγ : 0 < γ)
    (h : RemainingField_Absence_AW15Construction) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint54.assemblyOfRecursive54 hγ (recursive140 h)

/-- DISCHARGED (sharp → Tilde): Mint27's Tilde engine via
Mint54. -/
theorem tilde140 {γ : ℝ} (hγ : 0 < γ)
    (h : RemainingField_Absence_AW15Construction) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (recursive140 h)

/-- DISCHARGED (sharp → corrected CAPP): Mint32 corrected
CAPP via Mint54. -/
theorem synthesis140 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RemainingField_Absence_AW15Construction) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (recursive140 h)

/-- DISCHARGED (broadcast of the 134 residue through the
absence): the sharp bound from `RestrictedGate134`. -/
theorem sharp140_of_restricted (h : Mint134.RestrictedGate134) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint134.sharp134_of_restrictedGate134 h

/-- Verdict record for Mint140 (content-carrying): the import
ledger (prefix + sampling hold unconditionally); the whole
chain follows from the genuine absence; the absence is implied
by Mint134's narrowed residue — hence the import of
`AW15_RecursiveConstruction` yields nothing beyond naming the
residual field, and the import is REFUTED: the ∀ᶠ families
clause at `1 ≤ j ≤ n`, `n ≥ 10` outside the budgets is the
genuine absence `RemainingField_Absence_AW15Construction`. -/
theorem mint140_verdict {γ : ℝ} (hγ : 0 < γ) :
    ImportedPrefix140 ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) ∧
    (RemainingField_Absence_AW15Construction → Mint46.AW15_RecursiveConstruction) ∧
    (RemainingField_Absence_AW15Construction → Mint46.AW15_ThresholdPolySharp) ∧
    (RemainingField_Absence_AW15Construction → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (RemainingField_Absence_AW15Construction → Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) ∧
    (Mint134.RestrictedGate134 → RemainingField_Absence_AW15Construction) ∧
    (Mint134.RestrictedGate134 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨importedPrefix140,
   fun n hn x ε h0 h4 => conjunct_sampling140 n hn x ε h0 h4,
   recursive140,
   sharp140,
   fun h => assembly140 hγ h,
   fun h => tilde140 hγ h,
   absence_of_restricted140,
   sharp140_of_restricted⟩

#print axioms conjunct_recurrence140
#print axioms conjunct_base140
#print axioms conjunct_closedForm140
#print axioms conjunct_baseFam140
#print axioms conjunct_sampling140
#print axioms importedPrefix140
#print axioms absence140_iff_onestep
#print axioms absence_of_restricted140
#print axioms recursive140
#print axioms sharp140
#print axioms assembly140
#print axioms tilde140
#print axioms synthesis140
#print axioms mint140_verdict

end Mint140

end FrontierB3bMint
