/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_148
  (MINT_148 — generalize the parity-exact pullback gate and Mint146's
  diagonal-band interpolation from the concrete `(600, 1/8)` instance to
  symbolic `(n, ε)`): for `10 ≤ n`, `0 < ε < 1/4`,
  `dfunBound141 n ε < n`, under the explicit cost condition
  `ceilDiv10 n + 2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`, EVERY sample map
  `σ : Fin (ceilDiv10 n) → Fin n` and EVERY `j ≤ n` admits a gate of
  degree `≤ Dfun89 n ε` reading `thrBit j` on its `ε/2` window.  No
  `2^(ceilDiv10 n)` Fintype enumeration (pullback147 is already polymorphic
  in its index types and is reused verbatim); no 8th `Dfun89` level;
  no sliderule / tolerance re-widening.

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` = declared
  `ClosureGamma147` plus mint_147's all-coins gate at `(600, 1/8)`,
  Mint140 AW15 import REFUTED, Mint139 numeric REFUTED, Mint141
  seven-level `dfunBound141` fixed sliderule.  Declared in-file as
  `ClosureGamma148` and discharged as `closureGamma148` by application.
  The universe is unclosed: every atom below is declared with this closure
  condition, and no absolute nonexistence outside `closure(Γ)` is claimed.
  In particular the global missing field `ExactHalfGateAbsence144` (=
  `CanonicalPanel143` ≡ `Pointwise143` ≡ `RestrictedGate141`) remains
  booked in `closure(Γ)` for other `(n, ε)` instances.

  ROOM QUESTION.  Prove the parametric theorem above.  VERDICT:
  DEFINITIVE CONDITIONAL IN-BUDGET GATE (YES) — `ParametricWindowGate148`
  is discharged under the explicit cost condition, with the canonical-coin
  specialization `canonicalWindowGate148` and the refutation
  `not_epsilonWindowDegreeObstruction_instance148` of Mint145's exact
  finite dual certificate at every canonical coin satisfying the cost
  condition.  Outside the cost condition this form yields no gate and NO
  nonexistence claim is made (`ParametricCostAbsence148` booked).  The
  Python-sweep frontier arithmetic (`ε = 1/8` fits `100 ≤ n ≤ 14150`,
  first fails at `n = 14151`; small uncovered window `65 ≤ n ≤ 99`) is
  SEARCH ONLY ([B]), not a kernel-verified universal inequality on
  `Dfun89`, and no P=NP / P!=NP claim is made.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `ParametricWindowGate148` (DISCHARGED).
  With `s = ceilDiv10 n`, `d = windowDev n (ε/2)`, `B = ⌈n·d⌉`, the
  `ε/2` two-sided window is `|w/n − sw/s| < d`, hence in integer form
  `w − B < (n/s)·sw < w + B`.  Put `c_sw = (n·sw/s)` (real), `C_sw =
  ⌈c_sw⌉`, `k_sw = C_sw − B`.  Since `c_sw ≤ C_sw < c_sw + 1`, every
  window-good `x` with `sw = sampleWeight x σ` satisfies
  `k_sw ≤ w < k_sw + (2B + 1)`, uniformly in `x`.  The exact selector
  `H_sw = [sampleWeight x σ = sw]` is Mint47/Mint48's degree-`≤ s`
  interpolation on the `s` DISTINCT sample slots pulled back along
  `(i, b) ↦ (σ i, b)` by `Mint147.pullback147` (exact `ZMod 2` fibre
  parity, multiplicities counted); `G_sw` is Mint146's unrestricted
  width-`(2B+1)` interpolation gate on `[k_sw, k_sw + 2B + 1)` of degree
  `≤ 2B`.  Then `P = Σ_{sw<s+1} H_sw·G_sw` has degree `≤ s + 2B ≤
  Dfun89 n ε` by the explicit cost condition and reads `thrBit j` on
  the whole window.  Not a relabel of Mint146/147's `(600,1/8)` band
  (where `s = 60`, `n/s = 10`, `B = 132`): the band centre here is the
  rational `⌈n·sw/s⌉`, so non-divisible `n` and arbitrary `ε` are covered.

  (2) IMPORT-OR-ABSENCE.  Mint140's AW15 import stays REFUTED
  (`importedPrefix148`; `FamiliesClause140` still requires the missing
  field).  No different external frame with effect-terms
  characterisation + shadow test is admitted this loop.  We therefore
  BOOK `ParametricCostAbsence148` and carry `GlobalPanelAbsence147`
  (≡ `ExactHalfGateAbsence144`) relative to `closure(Γ)` only: outside
  the explicit cost condition, no uniform gate is claimed here.

  Fixed sliderule ([A]): at most 3 compile attempts, each ≤ 180 s
  wall-clock, `refusal_runtime_budget_148` booked on drift; no `Dfun89`
  level added, no tolerance re-widened.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` remains a Monty-Hall search note only ([B]).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint147
import FrontierB3bMint146
import FrontierB3bMint145
import FrontierB3bMint144
import FrontierB3bMint141
import FrontierB3bMint140
import FrontierB3bMint112
import FrontierB3bMint89
import FrontierB3bMint78
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint57
import FrontierB3bMint48
import FrontierB3bMint47
import FrontierB3bMint27

namespace FrontierB3bMint

open Filter Classical

namespace Mint148

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-- The declared closure `closure(Γ)` (rule [D], DISCHARGED). -/
def ClosureGamma148 : Prop :=
  Mint147.ClosureGamma147 ∧ Mint147.NonInjectiveWindowGate147

/-- DISCHARGED: the declared closure holds by application. -/
theorem closureGamma148 : ClosureGamma148 :=
  ⟨Mint147.closureGamma147, Mint147.nonInjectiveWindowGate147⟩

/-! ## Parametric parity-exact multiplicity-aware sample selector -/

/-- Mint48 binomial interpolation coefficients for the exact
sample-weight indicator `[sw' = sw]` on `sw' ∈ [0, s+1)` (arbitrary
sample size `s`). -/
noncomputable def sampleInterpCoeffs148 (s sw : Nat) : Fin (s + 1) → ZMod 2 :=
  Classical.choose (Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved (s + 1) 0
    (fun i : Fin (s + 1) => if i.val = sw then (1 : ZMod 2) else 0))

/-- DISCHARGED: the parametric interpolation coefficients solve the
binomial system. -/
theorem sampleInterpCoeffs148_spec (s sw : Nat) :
    ∀ i : Fin (s + 1), ∑ t : Fin (s + 1), Mint47.binomMat (s + 1) 0 i t *
      sampleInterpCoeffs148 s sw t = (if i.val = sw then (1 : ZMod 2) else 0) :=
  Classical.choose_spec (Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved (s + 1) 0
    (fun i : Fin (s + 1) => if i.val = sw then (1 : ZMod 2) else 0))

/-- The exact multiplicity-aware selector `H_sw = [sampleWeight x σ =
sw]` for arbitrary `(n, σ)`, obtained by pulling Mint47's degree-`≤ s`
window gate on the `s = ceilDiv10 n` DISTINCT sample slots back along
`(i, b) ↦ (σ i, b)` with `Mint147.pullback147`'s exact `ZMod 2` fibre
parity.  No injectivity of `σ` and no `2^s` Boolean enumeration. -/
noncomputable def sampleWeightSelector148 (n : Nat)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (sw : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint147.pullback147 (fun p : Fin (Mint57.ceilDiv10 n) × Fin 2 => (σ p.1, p.2))
    (Mint47.windowGate (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
      (sampleInterpCoeffs148 (Mint57.ceilDiv10 n) sw))

/-- DISCHARGED, NEW in this mint: `sampleWeightSelector148 n σ sw` has
degree `≤ ceilDiv10 n` for every `(n, σ, sw)`. -/
theorem deg_sampleWeightSelector148 (n : Nat)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (sw : Nat) :
    (sampleWeightSelector148 n σ sw).DegreeBound (Mint57.ceilDiv10 n) := by
  apply Mint147.deg_pullback147
  simpa using (Mint47.degreeBound_windowGate
    (n := Mint57.ceilDiv10 n) (r := Mint57.ceilDiv10 n + 1) (by omega)
    (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
    (sampleInterpCoeffs148 (Mint57.ceilDiv10 n) sw))

/-- DISCHARGED, NEW in this mint: `sampleWeightSelector148 n σ sw` reads
the exact indicator `[sampleWeight x σ = sw]` for ANY sample map `σ`
(injective or not), at arbitrary `n` with `0 < ceilDiv10 n`. -/
theorem eval_sampleWeightSelector148 (n : Nat)
    (_hs : 0 < Mint57.ceilDiv10 n)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (sw : Nat) (x : Fin n → Bool) :
    (sampleWeightSelector148 n σ sw).eval (oneHotVec x) =
      (if Mint46.sampleWeight x σ = sw then (1 : ZMod 2) else 0) := by
  unfold sampleWeightSelector148
  rw [Mint147.eval_pullback147]
  have hcomp : (oneHotVec x ∘
      fun p : Fin (Mint57.ceilDiv10 n) × Fin 2 => (σ p.1, p.2)) =
      oneHotVec (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)) := by
    funext p
    rcases p with ⟨i, b⟩
    fin_cases b <;> simp [oneHotVec]
  rw [hcomp]
  have hwt : Mint47.weightOn (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
      (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)) = Mint46.sampleWeight x σ := by
    simp [Mint47.weightOn, Mint46.sampleWeight]
  have hwle : Mint47.weightOn (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
      (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)) ≤ Mint57.ceilDiv10 n := by
    rw [hwt]
    exact Mint65.sampleWeight_le x σ
  let i : Fin (Mint57.ceilDiv10 n + 1) :=
    ⟨Mint47.weightOn (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
      (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)), by omega⟩
  have hwi : Mint47.weightOn (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n)))
      (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)) = 0 + i.val := by
    dsimp [i]
    omega
  have hev := Mint47.windowGate_interp
    (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n))) 0
    (sampleInterpCoeffs148 (Mint57.ceilDiv10 n) sw)
    (fun i : Fin (Mint57.ceilDiv10 n + 1) => if i.val = sw then (1 : ZMod 2) else 0)
    (sampleInterpCoeffs148_spec (Mint57.ceilDiv10 n) sw)
    (fun i : Fin (Mint57.ceilDiv10 n) => x (σ i)) i hwi
  rw [hev]
  simp [i, hwt]

/-! ## Parametric diagonal weight band of the `ε/2` window -/

/-- DISCHARGED, NEW in this mint: the parametric integer band.  Let
`s = ceilDiv10 n`, `d = windowDev n (ε/2)`, `B = ⌈n·d⌉`, and centre each
sample-weight slice `sw` at `k_sw = ⌈n·sw/s⌉ − B` (truncated
subtraction).  For EVERY `x` with `WindowGoodSigma146 n x (ε/2) σ`,
writing `w = weight x` and `sw = sampleWeight x σ`, one has
`k_sw ≤ w < k_sw + (2B + 1)`.  No divisibility `10 ∣ n`, no `n/s = 10`,
no injectivity of `σ`. -/
theorem windowGood_band148 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (hgood : Mint146.WindowGoodSigma146 n x (ε / 2) σ) :
    let s := Mint57.ceilDiv10 n
    let B := Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2))
    let kOf : Nat → Nat := fun sw =>
      Nat.ceil ((n : ℝ) * (sw : ℝ) / (s : ℝ)) - B
    kOf (Mint46.sampleWeight x σ) ≤ Mint43.weight x ∧
      Mint43.weight x < kOf (Mint46.sampleWeight x σ) + (2 * B + 1) := by
  let s := Mint57.ceilDiv10 n
  let d := Mint65.windowDev n (ε / 2)
  let B := Nat.ceil ((n : ℝ) * d)
  let kOf : Nat → Nat := fun sw =>
    Nat.ceil ((n : ℝ) * (sw : ℝ) / (s : ℝ)) - B
  let w := Mint43.weight x
  let sw := Mint46.sampleWeight x σ
  let c : ℝ := (n : ℝ) * (sw : ℝ) / (s : ℝ)
  let C := Nat.ceil c
  change kOf sw ≤ w ∧ w < kOf sw + (2 * B + 1)
  have hspos : 0 < s := Mint57.ceilDiv10_pos hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
  have hB_real : (n : ℝ) * d ≤ (B : ℝ) := Nat.le_ceil _
  have hc_real : c ≤ (C : ℝ) := Nat.le_ceil _
  have hc_lt : (C : ℝ) < c + 1 :=
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ c)
  have hdn : d * (n : ℝ) ≤ (B : ℝ) := by
    have : d * (n : ℝ) = (n : ℝ) * d := by ring
    rw [this]
    exact hB_real
  have hlo : (w : ℝ) / (n : ℝ) - d < (sw : ℝ) / (s : ℝ) := by
    have hnot := hgood.1
    change ¬ (sw : ℝ) / (s : ℝ) ≤ (w : ℝ) / (n : ℝ) - d at hnot
    exact not_le.mp hnot
  have hhi : (sw : ℝ) / (s : ℝ) < (w : ℝ) / (n : ℝ) + d := by
    have hnot := hgood.2
    change ¬ (w : ℝ) / (n : ℝ) + d ≤ (sw : ℝ) / (s : ℝ) at hnot
    exact not_le.mp hnot
  have hmul_lo := mul_lt_mul_of_pos_right hlo hnR
  have hmul_hi := mul_lt_mul_of_pos_right hhi hnR
  have hsw_mul : ((sw : ℝ) / (s : ℝ)) * (n : ℝ) = c := by
    dsimp [c]
    ring
  rw [sub_mul, div_mul_cancel₀ _ hnR.ne', hsw_mul] at hmul_lo
  rw [add_mul, div_mul_cancel₀ _ hnR.ne', hsw_mul] at hmul_hi
  have h1 : (w : ℝ) - (B : ℝ) < c := by linarith
  have h2 : c < (w : ℝ) + (B : ℝ) := by linarith
  by_cases hBC : B ≤ C
  · have hk_cast : ((C - B : Nat) : ℝ) = (C : ℝ) - (B : ℝ) := by
      rw [Nat.cast_sub hBC]
    have hk_def : kOf sw = C - B := rfl
    constructor
    · rw [hk_def]
      by_contra hnotle
      have hwlt : w + 1 ≤ C - B := by omega
      have hwr : (w : ℝ) + 1 ≤ ((C - B : Nat) : ℝ) := by exact_mod_cast hwlt
      rw [hk_cast] at hwr
      linarith
    · rw [hk_def]
      have hwr : (w : ℝ) < ((C - B : Nat) : ℝ) + ((2 * B + 1 : Nat) : ℝ) := by
        rw [hk_cast]
        push_cast
        linarith
      exact_mod_cast hwr
  · have hCB : C < B := Nat.lt_of_not_ge hBC
    have hkzero : kOf sw = 0 := by
      dsimp [kOf, C, c]
      exact Nat.sub_eq_zero_of_le (le_of_lt hCB)
    constructor
    · rw [hkzero]
      exact Nat.zero_le w
    · rw [hkzero]
      have hCcast : (C : ℝ) < (B : ℝ) := by exact_mod_cast hCB
      have hwr : (w : ℝ) < ((2 * B + 1 : Nat) : ℝ) := by
        push_cast
        linarith
      have hnat : w < 2 * B + 1 := by exact_mod_cast hwr
      omega

/-! ## NEW ATOM: the parametric in-budget gate under the explicit cost condition -/

/-- THE NEW ATOM `ParametricWindowGate148` (DISCHARGED): for `10 ≤ n`,
`0 < ε < 1/4`, `dfunBound141 n ε < n`, under the explicit cost condition
`ceilDiv10 n + 2⌈n·windowDev n (ε/2)⌉ ≤ Dfun89 n ε`, EVERY sample map
`σ : Fin (ceilDiv10 n) → Fin n` and EVERY `j ≤ n` admits a gate of
degree `≤ Dfun89 n ε` reading `thrBit j` on its `ε/2` window. -/
def ParametricWindowGate148 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    Mint141.dfunBound141 n ε < n →
    Mint57.ceilDiv10 n + 2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤
      Mint89.Dfun89 n ε →
    ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (j : Nat), j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool),
          Mint146.WindowGoodSigma146 n x (ε / 2) σ →
            P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the parametric gate holds.  `H_sw` has degree `≤ s`,
`G_sw` has degree `≤ 2B` on the width-`(2B+1)` slice
`[k_sw, k_sw + 2B + 1)`, so `P = Σ_{sw<s+1} H_sw·G_sw` has degree
`≤ s + 2B ≤ Dfun89 n ε` by the explicit cost condition. -/
theorem parametricWindowGate148 : ParametricWindowGate148 := by
  intro n ε hn hε0 hε4 hB141 hcost σ j hj
  let s := Mint57.ceilDiv10 n
  let B := Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2))
  let kOf : Nat → Nat := fun sw =>
    Nat.ceil ((n : ℝ) * (sw : ℝ) / (s : ℝ)) - B
  have hspos : 0 < s := Mint57.ceilDiv10_pos hn
  let H : Fin (s + 1) → PolyF2Gate (Fin n × Fin 2) :=
    fun i => sampleWeightSelector148 n σ i.val
  have hHdeg : ∀ i : Fin (s + 1), (H i).DegreeBound s := by
    intro i
    exact deg_sampleWeightSelector148 n σ i.val
  have hHval : ∀ (i : Fin (s + 1)) (x : Fin n → Bool),
      (H i).eval (oneHotVec x) =
        (if Mint46.sampleWeight x σ = i.val then (1 : ZMod 2) else 0) := by
    intro i x
    exact eval_sampleWeightSelector148 n hspos σ i.val x
  have hint : ∀ i : Fin (s + 1),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (2 * B) ∧
        ∀ (x : Fin n → Bool) (t : Fin (2 * B + 1)),
          Mint43.weight x = kOf i.val + t.val →
            G.eval (oneHotVec x) =
              (if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0) := by
    intro i
    obtain ⟨G, hGdeg, hGval⟩ := Mint146.interpOnSet146 (n := n)
      (r := 2 * B + 1) (k := kOf i.val) (by omega)
      (Finset.univ : Finset (Fin n))
      (fun t : Fin (2 * B + 1) =>
        if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0)
    refine ⟨G, ?_, ?_⟩
    · intro u hu
      have := hGdeg u hu
      omega
    · intro x t ht
      simpa [Mint47.weightOn_univ] using hGval x t ht
  choose G hGdeg hGval using hint
  let P : PolyF2Gate (Fin n × Fin 2) :=
    Mint27.gateFinSum (fun i : Fin (s + 1) => Mint27.gateMul (H i) (G i))
  refine ⟨P, ?_, ?_⟩
  · apply Mint27.deg_gateFinSum
    intro i
    have h := Mint27.deg_gateMul (hHdeg i) (hGdeg i)
    intro u hu
    exact (h u hu).trans hcost
  · intro x hgood
    have hbnd := windowGood_band148 n hn ε hε0 hε4 x σ hgood
    dsimp only at hbnd
    let sw : Fin (s + 1) := ⟨Mint46.sampleWeight x σ, by
      have h := Mint65.sampleWeight_le x σ
      dsimp [s]
      omega⟩
    have hinterval : kOf sw.val ≤ Mint43.weight x ∧
        Mint43.weight x < kOf sw.val + (2 * B + 1) := by
      dsimp [sw]
      exact hbnd
    let iw : Fin (2 * B + 1) := ⟨Mint43.weight x - kOf sw.val, by
      have := hinterval.2
      omega⟩
    have hiw : Mint43.weight x = kOf sw.val + iw.val := by
      dsimp [iw]
      omega
    have hGsw : (G sw).eval (oneHotVec x) = Mint43.thrBit j x := by
      rw [hGval sw x iw hiw]
      unfold Mint43.thrBit
      rw [hiw]
    have hHsw : (H sw).eval (oneHotVec x) = 1 := by
      have h := hHval sw x
      simpa [sw] using h
    have hsum : (∑ i : Fin (s + 1),
        (H i).eval (oneHotVec x) * (G i).eval (oneHotVec x)) =
        (H sw).eval (oneHotVec x) * (G sw).eval (oneHotVec x) := by
      apply Finset.sum_eq_single sw
      · intro i _ hne
        have hneq : Mint46.sampleWeight x σ ≠ i.val := by
          intro heq
          apply hne
          apply Fin.ext
          dsimp [sw] at heq ⊢
          exact heq.symm
        have hHi : (H i).eval (oneHotVec x) = 0 := by
          rw [hHval i x]
          simp [hneq]
        rw [hHi, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ sw) hnot
    dsimp [P]
    rw [Mint27.eval_gateFinSum]
    simp only [Mint27.eval_gateMul]
    rw [hsum, hHsw, one_mul, hGsw]

/-- DISCHARGED: canonical-coin specialization of the parametric gate;
`WindowGood112 n x (ε/2) r` is definitionally
`WindowGoodSigma146 n x (ε/2) (σOfCanon n r)`. -/
theorem canonicalWindowGate148 (n : Nat) (ε : ℝ) (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hB141 : Mint141.dfunBound141 n ε < n)
    (hcost : Mint57.ceilDiv10 n +
      2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤ Mint89.Dfun89 n ε)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) (hj : j ≤ n) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨P, hdeg, hread⟩ :=
    parametricWindowGate148 n ε hn hε0 hε4 hB141 hcost (Mint111.σOfCanon n r) j hj
  exact ⟨P, hdeg, fun x hx => hread x hx⟩

/-- DISCHARGED: under the cost condition, Mint145's exact finite
dual-certificate obstruction is absent at every canonical coin, for
every `j ≤ n`. -/
theorem not_epsilonWindowDegreeObstruction_instance148 (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hB141 : Mint141.dfunBound141 n ε < n)
    (hcost : Mint57.ceilDiv10 n +
      2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤ Mint89.Dfun89 n ε)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) (hj : j ≤ n) :
    ¬ Mint145.EpsilonWindowDegreeObstruction145 n (Mint89.Dfun89 n ε) j (ε / 2) r := by
  obtain ⟨P, hdeg, hread⟩ := canonicalWindowGate148 n ε hn hε0 hε4 hB141 hcost r j hj
  exact Mint145.no_epsilonWindowDegreeObstruction_of_gate P hdeg hread

/-- DISCHARGED: no canonical coin satisfying the cost condition admits a
threshold with no `Dfun89 n ε`-bounded gate on its `ε/2` window. -/
theorem no_gate_obstruction_at_instance148 (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hB141 : Mint141.dfunBound141 n ε < n)
    (hcost : Mint57.ceilDiv10 n +
      2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤ Mint89.Dfun89 n ε)
    {r : Fin (Mint111.RrCanon n)} {j : Nat} (hj : j ≤ n)
    (hno : ¬ ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x) : False :=
  hno (canonicalWindowGate148 n ε hn hε0 hε4 hB141 hcost r j hj)

/-! ## Consistency check at the previously settled instance `(600, 1/8)` -/

/-- DISCHARGED: the explicit cost condition holds at `(600, 1/8)`:
`60 + 2·⌈600·windowDev 600 (1/16)⌉ ≤ 324 ≤ 328`, using Mint146's
`600·windowDev 600 (1/16) < 132`.  (Mint147's sharper band gives `322`.) -/
theorem cost_condition_600_148 :
    Mint57.ceilDiv10 600 +
      2 * Nat.ceil ((600 : ℝ) * Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ≤ 328 := by
  have hceil : Nat.ceil ((600 : ℝ) * Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ≤ 132 :=
    Nat.ceil_le.mpr (le_of_lt Mint146.six_hundred_mul_windowDev_lt_146)
  have hc := Mint144.ceilDiv10_600_144
  omega

/-- DISCHARGED (fixed sliderule, no 8th level): `328 ≤ Dfun89 600 (1/8)`.
This is Mint146's three-level unrolling with `45 ≤ ⌈√(60·(log 32+30))⌉`
(where Mint146 used `43` for its `322` bound). -/
theorem dfunLower_328_600_148 : 328 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) := by
  have hlog8_gt_two : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith [Mint144.log_two_gt_two_thirds144]
  have hlog32_gt : (10 / 3 : ℝ) < Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
    nlinarith [Mint144.log_two_gt_two_thirds144]
  have hc0 : 139 ≤ Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) := by
    have hlt : (138 : ℝ) < Real.sqrt ((600 : Nat) * (Real.log 8 + 30)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
      nlinarith only [hlog8_gt_two]
    have hceil : Real.sqrt ((600 : Nat) * (Real.log 8 + 30)) ≤
        ((Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) : Nat) : ℝ) :=
      Nat.le_ceil _
    have hnat : 138 < Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) := by
      exact_mod_cast (lt_of_lt_of_le hlt hceil)
    omega
  have hc1 : 45 ≤ Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) := by
    have hlt : (44 : ℝ) < Real.sqrt ((60 : Nat) * (Real.log 32 + 30)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
      nlinarith only [hlog32_gt]
    have hceil : Real.sqrt ((60 : Nat) * (Real.log 32 + 30)) ≤
        ((Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) : Nat) : ℝ) :=
      Nat.le_ceil _
    have hnat : 44 < Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) := by
      exact_mod_cast (lt_of_lt_of_le hlt hceil)
    omega
  rw [Mint89.Dfun89_eq_ge 600 (1 / 8) (by norm_num)]
  rw [show 600 / 10 = 60 by norm_num,
    show 1 / (1 / 8 : ℝ) = 8 by norm_num]
  rw [Mint89.Dfun89_eq_ge 60 ((1 / 8 : ℝ) / 4) (by norm_num)]
  rw [show 60 / 10 = 6 by norm_num,
    show 1 / ((1 / 8 : ℝ) / 4) = 32 by norm_num]
  rw [Mint89.Dfun89_eq_lt 6 (((1 / 8 : ℝ) / 4) / 4) (by norm_num)]
  omega

/-- DISCHARGED: the parametric theorem specializes at `(600, 1/8)`,
consistent with Mint147's sharper degree-`≤ 322` all-coins gate. -/
theorem instance_cost_600_148 :
    Mint57.ceilDiv10 600 +
      2 * Nat.ceil ((600 : ℝ) * Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ≤
        Mint89.Dfun89 600 (1 / 8 : ℝ) :=
  (cost_condition_600_148).trans dfunLower_328_600_148

/-! ## Move 2: IMPORT-OR-ABSENCE and named refusal booking -/

/-- DISCHARGED: Mint140's import prefix still holds unconditionally;
the AW15 import itself remains REFUTED. -/
theorem importedPrefix148 : Mint140.ImportedPrefix140 :=
  Mint147.importedPrefix147

/-- NAMED ABSENCE `ParametricCostAbsence148` (BOOKED, relative to
`closure(Γ)` only, NOT discharged and NOT refuted): the explicit cost
condition is not proved uniformly in `(n, ε)`.  Search-only Python
sweeps locate the failure frontier at `ε = 1/8` (fits `100 ≤ n ≤ 14150`,
first fails at `n = 14151`; `65 ≤ n ≤ 99` is an uncovered small window);
these are Monty-Hall search observations ([B]), NOT kernel receipts
about `Dfun89`.  Outside the cost condition this form gives no gate, and
NO absolute nonexistence of a `Dfun89`-bounded gate is claimed. -/
def ParametricCostAbsence148 : Prop :=
  ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      Mint141.dfunBound141 n ε < n →
      Mint57.ceilDiv10 n +
        2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤
          Mint89.Dfun89 n ε

/-- NAMED ABSENCE carried (NOT discharged, NOT refuted): the global
missing canonical-panel field, relative to `closure(Γ)` only, now
narrowed to `(n, ε)` instances outside the explicit cost condition. -/
def GlobalPanelAbsence148 : Prop :=
  Mint147.GlobalPanelAbsence147

/-- DISCHARGED: the carried absence is Mint147's. -/
theorem globalPanelAbsence148_iff :
    GlobalPanelAbsence148 ↔ Mint147.GlobalPanelAbsence147 :=
  Iff.rfl

/-- DISCHARGED: the carried absence still wires Mint140's import-ledger
families clause. -/
theorem familiesClause148_of_absence (h : GlobalPanelAbsence148) :
    Mint140.FamiliesClause140 :=
  Mint147.familiesClause147_of_absence h

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound carried from Mint141/147. -/
theorem dfunLower148 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint147.dfunLower147 n ε hn

/-- DISCHARGED (Monty-Hall search note only, [B]): `ε/8 + ε/4 + ε/8 =
ε/2`; NOT a proof obligation. -/
theorem panelFractionSum148 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint147.panelFractionSum147 ε

/-- DISCHARGED (carried refutations, by application). -/
theorem carriedRefutations148 :
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) :=
  ⟨Mint147.not_perCoinSelector147, Mint147.not_fullRange147,
   Mint147.not_windowWidth147, Mint147.not_halfWindowMonotonicity147⟩

/-! ## Verdict record -/

/-- Verdict record for Mint148 (content-carrying): the declared closure
holds; `sampleWeightSelector148`, `windowGood_band148`, and
`ParametricWindowGate148` discharge the symbolic `(n, ε)` gate under the
explicit cost condition, with canonical-coin specialization and the
refutation of Mint145's finite dual certificate there; the prior
`(600, 1/8)` instance satisfies the cost condition; Mint140's import
ledger prefix and all carried refutations stand; `ParametricCostAbsence148`
and `GlobalPanelAbsence148` remain booked relative to `closure(Γ)`. -/
theorem mint148_verdict :
    ClosureGamma148 ∧
    (∀ (n : Nat) (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (sw : Nat),
      (sampleWeightSelector148 n σ sw).DegreeBound (Mint57.ceilDiv10 n)) ∧
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      Mint141.dfunBound141 n ε < n →
      Mint57.ceilDiv10 n +
        2 * Nat.ceil ((n : ℝ) * Mint65.windowDev n (ε / 2)) ≤
          Mint89.Dfun89 n ε →
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (j : Nat), j ≤ n →
        ∃ P : PolyF2Gate (Fin n × Fin 2),
          P.DegreeBound (Mint89.Dfun89 n ε) ∧
          ∀ (x : Fin n → Bool),
            Mint146.WindowGoodSigma146 n x (ε / 2) σ →
              P.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (Mint57.ceilDiv10 600 +
      2 * Nat.ceil ((600 : ℝ) * Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ≤
        Mint89.Dfun89 600 (1 / 8 : ℝ)) ∧
    Mint140.ImportedPrefix140 ∧
    (GlobalPanelAbsence148 → Mint140.FamiliesClause140) ∧
    (∀ (ε : ℝ), ε / 8 + ε / 4 + ε / 8 = ε / 2) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ Mint113.WindowWidth113) :=
  ⟨closureGamma148,
   fun n σ sw => deg_sampleWeightSelector148 n σ sw,
   parametricWindowGate148,
   instance_cost_600_148,
   importedPrefix148,
   familiesClause148_of_absence,
   panelFractionSum148,
   Mint147.not_perCoinSelector147,
   Mint147.not_windowWidth147⟩

#print axioms closureGamma148
#print axioms sampleInterpCoeffs148_spec
#print axioms deg_sampleWeightSelector148
#print axioms eval_sampleWeightSelector148
#print axioms windowGood_band148
#print axioms parametricWindowGate148
#print axioms canonicalWindowGate148
#print axioms not_epsilonWindowDegreeObstruction_instance148
#print axioms no_gate_obstruction_at_instance148
#print axioms cost_condition_600_148
#print axioms dfunLower_328_600_148
#print axioms instance_cost_600_148
#print axioms importedPrefix148
#print axioms globalPanelAbsence148_iff
#print axioms familiesClause148_of_absence
#print axioms dfunLower148
#print axioms panelFractionSum148
#print axioms carriedRefutations148
#print axioms mint148_verdict

end Mint148

end FrontierB3bMint
