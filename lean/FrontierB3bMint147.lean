/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_147
  (MINT_147 — the last remaining canonical coin class at `(600, 1/8)`:
  NON-INJECTIVE sample maps.  The multiplicity-aware sample selector
  `sampleWeightSelector147` (Mint47/Mint48's degree-`≤ 60`
  weight-interpolation gate on the 60 DISTINCT sample slots, pulled back
  along `(i, b) ↦ (σ i, b)` with exact `ZMod 2` fibre parity by
  `pullback147`, no injectivity, no `Mint47` image-set collapse)
  replaces Mint146's injective `weightOn (image σ)` selector.  Every
  sample map σ,
  injective OR non-injective, therefore admits a degree-`≤ 322 ≤
  Dfun89 600 (1/8)` gate reading `thrBit j` on its `ε/2 = 1/16`
  window; no finite dual-certificate obstruction exists at ANY
  canonical coin at `(600, 1/8)`):

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` = declared
  `ClosureGamma146` (Mint126 canonical cover, Mint139 numeric REFUTED,
  Mint140 AW15 import REFUTED, Mint141 seven-level `dfunBound141`
  fixed sliderule, Mint144 inflation atom, Mint145 constant-coin gate,
  Mint146 injective-coin gate).  Declared in-file as `ClosureGamma147`
  and discharged as `closureGamma147` by application.  The universe is
  unclosed: every atom below is declared with this closure condition,
  and no absolute nonexistence outside `closure(Γ)` is claimed.  In
  particular the global missing field `ExactHalfGateAbsence144` (=
  `CanonicalPanel143` ≡ `Pointwise143` ≡ `RestrictedGate141`) is NOT
  refuted here: the uniform `Dfun89`-bounded per-canonical-coin panel
  is a ∀ n ε field, and only the instance `(600, 1/8)` is settled.

  ROOM QUESTION.  At `(n, ε) = (600, 1/8)` and fixed budget
  `Dfun89 600 (1/8) ≤ 328`, does EVERY non-injective canonical sample
  map `σ : Fin 60 → Fin 600` admit a degree-`≤ D` gate matching
  `thrBit j` on `WindowGood112 600 x (1/16) σ` for all `j ≤ 600`, or
  does some repeated-position coin admit a finite dual-certificate
  obstruction?  VERDICT: DEFINITIVE IN-BUDGET GATE (YES) for EVERY
  sample map σ (injective or not), degree `≤ 322 ≤ 328 ≤
  Dfun89 600 (1/8)`; no finite dual certificate at any canonical coin
  at `(600, 1/8)`.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `NonInjectiveWindowGate147` (DISCHARGED).
  With multiplicities `c_i = #{t : σ t = i}`, `sampleWeight x σ =
  Σ_i c_i·x_i` is the sum of the 60 one-hot sample variables
  `(σ t, 1)` (counting repetitions), degree `≤ 60` as a polynomial in
  the one-hot vector, and Mint146's `windowGood_balanced_bounds146`
  (which never used injectivity) still gives the diagonal band
  `|weight − 10·sampleWeight| ≤ 131` from `600·windowDev 600 (1/16)
  < 132`.  The exact selector `H_sw = [sampleWeight x σ = sw]` is
  the Mint47/Mint48 degree-`≤ 60` window interpolation on the 60
  DISTINCT sample slots pulled back along `(i, b) ↦ (σ i, b)` by
  `pullback147` (which cancels duplicate monomials with exact `ZMod 2`
  fibre parity, mirroring `Mint27.gateMul`); unlike Mint146's
  `weightOn (image σ)`, this is exact on the MULTISET of sample
  positions (no collapse of repeated coordinates).  With
  `G_sw` the same width-263 interpolation gate on `[10·sw−131,
  10·sw+132)` (degree `≤ 262`), `P = Σ_{sw<61} H_sw·G_sw` has degree
  `≤ 322 ≤ Dfun89 600 (1/8)` and reads `thrBit j` on every
  window-good `x`, for every `j ≤ 600`.  Both named obstruction atoms
  (`NonInjectiveCoinDegreeObstructionRefusal147` and Mint145's exact
  finite dual certificate `EpsilonWindowDegreeObstruction145` at any
  canonical coin at `(600,1/8)`) are REFUTED.  This atom is not a
  relabel of `InflatedWindowInBudgetGate145` (degree 135, two constant
  weight intervals) or `BalancedInjectiveWindowGate146` (injective
  image-set selector), and adds no `Dfun89` level.

  (2) IMPORT-OR-ABSENCE.  Mint140's AW15 import stays REFUTED
  (`importedPrefix147`; `FamiliesClause140` still requires the missing
  field).  No different external frame with effect-terms
  characterisation + shadow test is admitted this loop.  We therefore
  BOOK the named absence `GlobalPanelAbsence147` (≡
  `ExactHalfGateAbsence144` ≡ `CanonicalPanel143`), relative to
  `closure(Γ)` only, now with the entire `(600,1/8)` instance
  discharged for every canonical coin: any remaining missing uniform
  field must live at another `(n, ε)` instance or in uniform
  `x`-dependence across the whole canonical family.

  Fixed sliderule ([A]): at most 3 compile attempts, each ≤ 180 s
  wall-clock, `refusal_runtime_budget_147` booked on drift; the
  main-session repair round likewise booked
  `refusal_runtime_budget_147b` on its 3-attempt drift (final
  `Finset.card` dependent-instance repair applied with no fourth
  compile, main-session kernel verification required); no `Dfun89`
  level added, no tolerance re-widened.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` remains a Monty-Hall search note only ([B]).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint146
import FrontierB3bMint145
import FrontierB3bMint144
import FrontierB3bMint141
import FrontierB3bMint140
import FrontierB3bMint139
import FrontierB3bMint89
import FrontierB3bMint48
import FrontierB3bMint47
import FrontierB3bMint27

namespace FrontierB3bMint

open Filter Classical

namespace Mint147

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-- The declared closure `closure(Γ)` (rule [D], DISCHARGED). -/
def ClosureGamma147 : Prop :=
  Mint146.ClosureGamma146 ∧ Mint146.BalancedInjectiveWindowGate146

/-- DISCHARGED: the declared closure holds by application. -/
theorem closureGamma147 : ClosureGamma147 :=
  ⟨Mint146.closureGamma146, Mint146.balancedInjectiveWindowGate146⟩

/-! ## Parity-exact gate pullback and multiplicity-aware selector -/

/-- Pullback of a `PolyF2Gate κ` along `φ : κ → ι`, cancelling duplicate
monomials with exact `ZMod 2` parity (the same fibre-parity shape as
`Mint27.gateMul`).  This is what lets a gate over the 60 DISTINCT sample
slots be evaluated on a possibly non-injective sample map `σ`, counting
multiplicities `c_i = #{t : σ t = i}` exactly. -/
def pullback147 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (φ : κ → ι) (H : PolyF2Gate κ) : PolyF2Gate ι :=
  ⟨(H.mons.image (fun s => s.image φ)).filter
    (fun u => ((H.mons.filter (fun s => s.image φ = u)).card % 2 = 1))⟩

/-- DISCHARGED: the pullback preserves the degree bound. -/
theorem deg_pullback147 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (φ : κ → ι) {D : Nat} {H : PolyF2Gate κ} (hH : H.DegreeBound D) :
    (pullback147 φ H).DegreeBound D := by
  intro u hu
  rw [pullback147] at hu
  rcases Finset.mem_filter.mp hu with ⟨hu_img, _⟩
  rcases Finset.mem_image.mp hu_img with ⟨s, hs, hsimg⟩
  rw [← hsimg]
  exact (Finset.card_image_le).trans (hH s hs)

/-- DISCHARGED: pullback commutes with evaluation (the idempotency
`a * a = a` of `Mint27.zmod2_mul_self` in `ZMod 2` makes repeated
images cancel exactly, so `Mint27.prod_union_zmod2` applies to any
`v : ι → ZMod 2`). -/
theorem eval_pullback147 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (φ : κ → ι) (H : PolyF2Gate κ) (v : ι → ZMod 2) :
    (pullback147 φ H).eval v = H.eval (v ∘ φ) := by
  classical
  have hprod_img : ∀ s : Finset κ,
      (∏ i ∈ s, v (φ i)) = ∏ j ∈ s.image φ, v j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.image_insert, ih]
        simpa using (Mint27.prod_union_zmod2 {φ a} (s.image φ) v)
  have hfiber : ∀ u ∈ H.mons.image (fun s => s.image φ),
      (∑ s ∈ H.mons.filter (fun s => s.image φ = u), ∏ i ∈ s.image φ, v i) =
        (if (H.mons.filter (fun s => s.image φ = u)).card % 2 = 1
          then ∏ i ∈ u, v i else 0) := by
    intro u hu
    have hcongr : (∑ s ∈ H.mons.filter (fun s => s.image φ = u),
        ∏ i ∈ s.image φ, v i) =
        ∑ _s ∈ H.mons.filter (fun s => s.image φ = u), ∏ i ∈ u, v i := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Mint27.zmod2_natCast_eq_ite]
    split_ifs <;> simp
  change (∑ u ∈ (H.mons.image (fun s => s.image φ)).filter
      (fun u => (H.mons.filter (fun s => s.image φ = u)).card % 2 = 1),
      ∏ i ∈ u, v i) = ∑ s ∈ H.mons, ∏ i ∈ s, v (φ i)
  rw [Finset.sum_filter]
  calc (∑ u ∈ H.mons.image (fun s => s.image φ),
        if (H.mons.filter (fun s => s.image φ = u)).card % 2 = 1
        then ∏ i ∈ u, v i else 0)
      = ∑ u ∈ H.mons.image (fun s => s.image φ),
          ∑ s ∈ H.mons.filter (fun s => s.image φ = u), ∏ i ∈ s.image φ, v i := by
            apply Finset.sum_congr rfl
            intro u hu
            exact (hfiber u hu).symm
    _ = ∑ s ∈ H.mons, ∏ i ∈ s.image φ, v i := by
            exact (Finset.sum_fiberwise_of_maps_to
              (g := fun s : Finset κ => s.image φ)
              (s := H.mons)
              (t := H.mons.image (fun s : Finset κ => s.image φ))
              (fun s hs => Finset.mem_image_of_mem (fun s : Finset κ => s.image φ) hs)
              (fun s : Finset κ => ∏ i ∈ s.image φ, v i))
    _ = ∑ s ∈ H.mons, ∏ i ∈ s, v (φ i) := by
            apply Finset.sum_congr rfl
            intro s hs
            exact (hprod_img s).symm

/-- The Mint48 binomial interpolation coefficients for the exact
sample-weight indicator `[sw' = sw]` on `sw' ∈ [0, 61)`. -/
noncomputable def sampleInterpCoeffs147 (sw : Nat) : Fin 61 → ZMod 2 :=
  Classical.choose (Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved 61 0
    (fun i : Fin 61 => if i.val = sw then (1 : ZMod 2) else 0))

/-- DISCHARGED: the interpolation coefficients solve the binomial system. -/
theorem sampleInterpCoeffs147_spec (sw : Nat) :
    ∀ i : Fin 61, ∑ t : Fin 61, Mint47.binomMat 61 0 i t *
      sampleInterpCoeffs147 sw t = (if i.val = sw then (1 : ZMod 2) else 0) :=
  Classical.choose_spec (Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved 61 0
    (fun i : Fin 61 => if i.val = sw then (1 : ZMod 2) else 0))

/-- The exact multiplicity-aware selector `H_sw = [sampleWeight x σ =
sw]`: the Mint47/Mint48 degree-`≤ 60` window-interpolation gate on the
60 DISTINCT sample slots, pulled back along `(i, b) ↦ (σ i, b)` with
exact `ZMod 2` fibre parity.  Repeated coordinates are therefore
counted with their multiplicities `c_i = #{t : σ t = i}`, unlike
Mint146's `weightOn (image σ)` which collapses the image to a Finset. -/
noncomputable def sampleWeightSelector147 (σ : Fin (Mint57.ceilDiv10 600) → Fin 600)
    (sw : Nat) : PolyF2Gate (Fin 600 × Fin 2) :=
  pullback147 (fun p : Fin 60 × Fin 2 => (σ p.1, p.2))
    (Mint47.windowGate (Finset.univ : Finset (Fin 60)) (sampleInterpCoeffs147 sw))

/-- DISCHARGED, NEW in this mint: `sampleWeightSelector147 σ sw` has
degree `≤ 60` (one variable of degree 1 per sample position). -/
theorem deg_sampleWeightSelector147 (σ : Fin (Mint57.ceilDiv10 600) → Fin 600)
    (sw : Nat) : (sampleWeightSelector147 σ sw).DegreeBound 60 := by
  apply deg_pullback147
  simpa using (Mint47.degreeBound_windowGate (n := 60) (r := 61) (by norm_num)
    (Finset.univ : Finset (Fin 60)) (sampleInterpCoeffs147 sw))

/-- DISCHARGED, NEW in this mint: `sampleWeightSelector147 σ sw` reads
the exact indicator `[sampleWeight x σ = sw]` for ANY sample map `σ`
(injective or not). -/
theorem eval_sampleWeightSelector147 (σ : Fin (Mint57.ceilDiv10 600) → Fin 600)
    (sw : Nat) (x : Fin 600 → Bool) :
    (sampleWeightSelector147 σ sw).eval (oneHotVec x) =
      (if Mint46.sampleWeight x σ = sw then (1 : ZMod 2) else 0) := by
  unfold sampleWeightSelector147
  rw [eval_pullback147]
  have hcomp : (oneHotVec x ∘ fun p : Fin 60 × Fin 2 => (σ p.1, p.2)) =
      oneHotVec (fun i : Fin 60 => x (σ i)) := by
    funext p
    rcases p with ⟨i, b⟩
    fin_cases b <;> simp [oneHotVec]
  rw [hcomp]
  have hwt : Mint47.weightOn (Finset.univ : Finset (Fin 60))
      (fun i : Fin 60 => x (σ i)) = Mint46.sampleWeight x σ := by
    unfold Mint47.weightOn Mint46.sampleWeight
    rw [← Finset.card_filter, ← Finset.card_filter]
    congr 1
    ext i
    simp
  have hwle : Mint47.weightOn (Finset.univ : Finset (Fin 60))
      (fun i : Fin 60 => x (σ i)) ≤ 60 := by
    unfold Mint47.weightOn
    calc (∑ i ∈ (Finset.univ : Finset (Fin 60)), if x (σ i) then 1 else 0)
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin 60)), 1 := by
            apply Finset.sum_le_sum
            intro i _
            split_ifs <;> omega
      _ = 60 := by simp
  let i : Fin 61 := ⟨Mint47.weightOn (Finset.univ : Finset (Fin 60))
      (fun i : Fin 60 => x (σ i)), by omega⟩
  have hwi : Mint47.weightOn (Finset.univ : Finset (Fin 60))
      (fun i : Fin 60 => x (σ i)) = 0 + i.val := by
    dsimp [i]
    omega
  have hev := Mint47.windowGate_interp (Finset.univ : Finset (Fin 60)) 0
    (sampleInterpCoeffs147 sw)
    (fun i : Fin 61 => if i.val = sw then (1 : ZMod 2) else 0)
    (sampleInterpCoeffs147_spec sw) (fun i : Fin 60 => x (σ i)) i hwi
  rw [hev]
  simp [i, hwt]

/-! ## NEW ATOM: uniform in-budget gate for all sample maps at `(600, 1/8)` -/

/-- THE NEW ATOM `NonInjectiveWindowGate147` (DISCHARGED): at
`(600, 1/8)`, EVERY sample map `σ : Fin 60 → Fin 600` (in particular
every non-injective, repeated-position map) admits a degree-`≤ 322`
gate reading `thrBit j` on its entire `ε/2 = 1/16` window, for every
`j ≤ 600`.  Genuinely new: Mint146's `BalancedInjectiveWindowGate146`
requires injectivity for its `weightOn (image σ)` selector, and
Mint145's `InflatedWindowInBudgetGate145` is a degree-135 gate on the
two constant-sample weight intervals. -/
def NonInjectiveWindowGate147 : Prop :=
  ∀ (σ : Fin (Mint57.ceilDiv10 600) → Fin 600) (j : Nat), j ≤ 600 →
    ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound 322 ∧
      ∀ (x : Fin 600 → Bool),
        Mint146.WindowGoodSigma146 600 x ((1 / 8 : ℝ) / 2) σ →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the uniform in-budget gate holds for EVERY sample map.
`H_sw = [sampleWeight x σ = sw]` has degree `≤ 60` with exact
multiplicity counting; `G_sw` is the degree-`≤ 262` width-263
interpolation gate on `[10·sw − 131, 10·sw + 132)`; `P = Σ_{sw<61}
H_sw·G_sw` has degree `≤ 322 ≤ Dfun89 600 (1/8)`. -/
theorem nonInjectiveWindowGate147 : NonInjectiveWindowGate147 := by
  intro σ j hj
  let kOf : Nat → Nat := fun sw => 10 * sw - 131
  let H : Fin 61 → PolyF2Gate (Fin 600 × Fin 2) :=
    fun i => sampleWeightSelector147 σ i.val
  have hHdeg : ∀ i : Fin 61, (H i).DegreeBound 60 := by
    intro i
    exact deg_sampleWeightSelector147 σ i.val
  have hHval : ∀ (i : Fin 61) (x : Fin 600 → Bool),
      (H i).eval (oneHotVec x) =
        (if Mint46.sampleWeight x σ = i.val then (1 : ZMod 2) else 0) := by
    intro i x
    exact eval_sampleWeightSelector147 σ i.val x
  have hint : ∀ i : Fin 61,
      ∃ G : PolyF2Gate (Fin 600 × Fin 2), G.DegreeBound 262 ∧
        ∀ (x : Fin 600 → Bool) (t : Fin 263),
          Mint43.weight x = kOf i.val + t.val →
            G.eval (oneHotVec x) =
              (if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0) := by
    intro i
    obtain ⟨G, hGdeg, hGval⟩ :=
      Mint146.interpOnSet146 (n := 600) (r := 263) (k := kOf i.val) (by norm_num)
        (Finset.univ : Finset (Fin 600))
        (fun t : Fin 263 => if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0)
    refine ⟨G, ?_, ?_⟩
    · intro s hs
      have := hGdeg s hs
      omega
    · intro x t ht
      simpa [Mint47.weightOn_univ] using hGval x t ht
  choose G hGdeg hGval using hint
  let P : PolyF2Gate (Fin 600 × Fin 2) :=
    Mint27.gateFinSum (fun i : Fin 61 => Mint27.gateMul (H i) (G i))
  refine ⟨P, ?_, ?_⟩
  · apply Mint27.deg_gateFinSum
    intro i
    have h := Mint27.deg_gateMul (hHdeg i) (hGdeg i)
    simpa using h
  · intro x hgood
    have hbnd := Mint146.windowGood_balanced_bounds146 x σ hgood
    have hsw_le : Mint46.sampleWeight x σ ≤ 60 := by
      have h := Mint65.sampleWeight_le x σ
      have hc := Mint144.ceilDiv10_600_144
      omega
    let sw : Fin 61 := ⟨Mint46.sampleWeight x σ, by omega⟩
    have hwle600 : Mint43.weight x ≤ 600 := Mint78.weight_le78 x
    have hinterval : kOf sw.val ≤ Mint43.weight x ∧
        Mint43.weight x < kOf sw.val + 263 := by
      constructor <;> dsimp [kOf, sw] <;> omega
    let iw : Fin 263 := ⟨Mint43.weight x - kOf sw.val, by
      have := hinterval.2
      dsimp [kOf, sw] at this ⊢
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
    have hsum : (∑ i : Fin 61,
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

/-- DISCHARGED: EVERY canonical coin at `(600, 1/8)` admits a
`Dfun89 600 (1/8)`-bounded gate for every `j ≤ 600` — constant,
injective, balanced, and non-injective alike. -/
def CanonicalInstanceGate147 : Prop :=
  ∀ (r : Fin (Mint111.RrCanon 600)) (j : Nat), j ≤ 600 →
    ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the canonical specialization of the uniform gate;
`322 ≤ 328 ≤ Dfun89 600 (1/8)` (`Mint146.dfunLower_322_600_146`). -/
theorem canonicalInstanceGate147 : CanonicalInstanceGate147 := by
  intro r j hj
  obtain ⟨P, hdeg, hread⟩ :=
    nonInjectiveWindowGate147 (Mint111.σOfCanon 600 r) j hj
  refine ⟨P, ?_, ?_⟩
  · intro s hs
    exact (hdeg s hs).trans Mint146.dfunLower_322_600_146
  · exact hread

/-! ## NEW NAMED REFUSALS: no non-injective obstruction, no finite dual -/

/-- NAMED REFUSAL `NonInjectiveCoinDegreeObstructionRefusal147`: some
non-injective canonical coin `r` at `(600, 1/8)` forces a threshold
`j ≤ 600` with NO `Dfun89 600 (1/8)`-bounded gate on its `ε/2` window
(or, equivalently, a finite dual-certificate obstruction
`Mint145.EpsilonWindowDegreeObstruction145`). -/
def NonInjectiveCoinDegreeObstructionRefusal147 : Prop :=
  ∃ (r : Fin (Mint111.RrCanon 600)) (j : Nat), j ≤ 600 ∧
    ¬ Function.Injective (Mint111.σOfCanon 600 r) ∧
    ¬ ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (REFUTATION, NEW in this mint): the named non-injective
degree-obstruction inference is REFUTED by the degree-322 gate. -/
theorem not_nonInjectiveCoinDegreeObstruction147 :
    ¬ NonInjectiveCoinDegreeObstructionRefusal147 := by
  rintro ⟨r, j, hj, _hnin, hno⟩
  exact hno (canonicalInstanceGate147 r j hj)

/-- DISCHARGED (REFUTATION, NEW in this mint): Mint145's exact finite
dual-certificate obstruction is absent at EVERY canonical coin at
`(600, 1/8)`, for every `j ≤ 600` — injective or non-injective. -/
theorem not_epsilonWindowDegreeObstruction_instance147
    (r : Fin (Mint111.RrCanon 600)) (j : Nat) (hj : j ≤ 600) :
    ¬ Mint145.EpsilonWindowDegreeObstruction145 600
        (Mint89.Dfun89 600 (1 / 8)) j ((1 / 8 : ℝ) / 2) r := by
  obtain ⟨P, hdeg, hread⟩ := canonicalInstanceGate147 r j hj
  exact Mint145.no_epsilonWindowDegreeObstruction_of_gate P hdeg hread

/-- DISCHARGED (residual closure of the `(600,1/8)` instance): there is
NO canonical coin at `(600,1/8)` with a threshold lacking an in-budget
gate; this strictly strengthens Mint146's `nonInjective_of_noGate146`. -/
theorem no_gate_obstruction_at_instance147 {r : Fin (Mint111.RrCanon 600)}
    (j : Nat) (hj : j ≤ 600)
    (hno : ¬ ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x) : False :=
  hno (canonicalInstanceGate147 r j hj)

/-! ## Move 2: IMPORT-OR-ABSENCE (Mint140 ledger stands, no new frame) -/

/-- DISCHARGED: the Mint140 import prefix still holds unconditionally;
the AW15 import itself remains REFUTED (no ∀ᶠ families clause). -/
theorem importedPrefix147 : Mint140.ImportedPrefix140 :=
  Mint146.importedPrefix146

/-- NAMED ABSENCE carried (NOT discharged, NOT refuted): the global
missing canonical-panel field, relative to `closure(Γ)` only.  Mint147
discharges the ENTIRE `(600, 1/8)` instance (every canonical coin), so
the remaining residue is another `(n, ε)` instance or uniform
`x`-dependence across the whole canonical family. -/
def GlobalPanelAbsence147 : Prop :=
  Mint144.ExactHalfGateAbsence144

/-- DISCHARGED: the carried absence is Mint144's. -/
theorem globalPanelAbsence147_iff :
    GlobalPanelAbsence147 ↔ Mint144.ExactHalfGateAbsence144 :=
  Iff.rfl

/-- DISCHARGED: the carried absence still wires Mint140's import-ledger
families clause. -/
theorem familiesClause147_of_absence (h : GlobalPanelAbsence147) :
    Mint140.FamiliesClause140 :=
  Mint146.familiesClause146_of_absence h

/-! ## Fixed sliderule, carried refutations, and composition (DISCHARGED) -/

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound (Mint141/144/145). -/
theorem dfunLower147 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint146.dfunLower146 n ε hn

/-- DISCHARGED (fixed sliderule): the seven-level budget regime closes
the per-coin gate wherever `n ≤ dfunBound141 n ε`. -/
theorem perCoinGate147_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint146.perCoinGate146_of_budget n hn ε hD

/-- DISCHARGED: canonical cover (Mint126/143/144/145), bad `≤ ε/4`. -/
theorem canonCover147 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint146.canonCover146 n hn x ε hε0 hε4

/-- DISCHARGED (Mint143 tolerance bookkeeping): `ε − ε/2 = ε/2`. -/
theorem tolGap147 (ε : ℝ) : ε - ε / 2 = ε / 2 :=
  Mint146.tolGap146 ε

/-- DISCHARGED (Monty-Hall search note only, [B]): `ε/8 + ε/4 + ε/8 =
ε/2`; NOT a proof obligation. -/
theorem panelFractionSum147 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint146.panelFractionSum146 ε

/-- DISCHARGED (Mint116 by application): the catalog-route per-coin
selector is FALSE. -/
theorem not_perCoinSelector147 : ¬ Mint126.PerCoinSelector126 :=
  Mint146.not_perCoinSelector146

/-- DISCHARGED (Mint123 by application): the full-range route
overshoots the `Dfun89` budget in general. -/
theorem not_fullRange147 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint146.not_fullRange146

/-- DISCHARGED (Mint139 by application): numeric width REFUTED at
`(10, 1/8)`. -/
theorem not_windowWidth147 : ¬ Mint113.WindowWidth113 :=
  Mint146.not_windowWidth146

/-- DISCHARGED (Mint144 by application): exact squared inflation,
strict anti-monotone inclusion, and `(600,1/8)` witness. -/
theorem toleranceInflationGap147 : Mint144.ToleranceInflationGap144 :=
  Mint146.toleranceInflationGap146

/-- DISCHARGED (Mint144 by application): monotone transfer REFUTED. -/
theorem not_halfWindowMonotonicity147 :
    ¬ Mint144.HalfWindowMonotonicityRefusal144 :=
  Mint146.not_halfWindowMonotonicity146

/-! ## Verdict record -/

/-- Verdict record for Mint147 (content-carrying): the declared closure
holds; the NEW ATOM `NonInjectiveWindowGate147` is discharged (a
multiplicity-aware degree-`≤ 322 ≤ Dfun89 600 (1/8)` gate on the
diagonal `ε/2 = 1/16` window for EVERY sample map, hence for every
canonical coin at `(600,1/8)`); `NonInjectiveCoinDegreeObstructionRefusal147`
and Mint145's exact finite dual certificate at every canonical coin at
`(600,1/8)` are REFUTED; Mint140's import ledger prefix and all
carried refutations stand; the global absence
`ExactHalfGateAbsence144` remains booked with only uniform
`x`-dependence / other `(n, ε)` instances left. -/
theorem mint147_verdict :
    ClosureGamma147 ∧
    Mint141.dfunBound141 600 (1 / 8 : ℝ) < 600 ∧
    322 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) ∧
    NonInjectiveWindowGate147 ∧
    CanonicalInstanceGate147 ∧
    (¬ NonInjectiveCoinDegreeObstructionRefusal147) ∧
    (∀ (r : Fin (Mint111.RrCanon 600)) (j : Nat), j ≤ 600 →
      ¬ Mint145.EpsilonWindowDegreeObstruction145 600
          (Mint89.Dfun89 600 (1 / 8)) j ((1 / 8 : ℝ) / 2) r) ∧
    Mint140.ImportedPrefix140 ∧
    (GlobalPanelAbsence147 → Mint140.FamiliesClause140) ∧
    (∀ (ε : ℝ), ε - ε / 2 = ε / 2) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) :=
  ⟨closureGamma147,
   Mint146.dfunBound141_open_600_146,
   Mint146.dfunLower_322_600_146,
   nonInjectiveWindowGate147,
   canonicalInstanceGate147,
   not_nonInjectiveCoinDegreeObstruction147,
   not_epsilonWindowDegreeObstruction_instance147,
   importedPrefix147,
   familiesClause147_of_absence,
   tolGap147,
   not_halfWindowMonotonicity147,
   not_perCoinSelector147,
   not_fullRange147,
   not_windowWidth147⟩

#print axioms closureGamma147
#print axioms deg_pullback147
#print axioms eval_pullback147
#print axioms sampleInterpCoeffs147_spec
#print axioms deg_sampleWeightSelector147
#print axioms eval_sampleWeightSelector147
#print axioms nonInjectiveWindowGate147
#print axioms canonicalInstanceGate147
#print axioms not_nonInjectiveCoinDegreeObstruction147
#print axioms not_epsilonWindowDegreeObstruction_instance147
#print axioms no_gate_obstruction_at_instance147
#print axioms importedPrefix147
#print axioms globalPanelAbsence147_iff
#print axioms familiesClause147_of_absence
#print axioms dfunLower147
#print axioms perCoinGate147_of_budget
#print axioms canonCover147
#print axioms tolGap147
#print axioms panelFractionSum147
#print axioms not_perCoinSelector147
#print axioms not_fullRange147
#print axioms not_windowWidth147
#print axioms toleranceInflationGap147
#print axioms not_halfWindowMonotonicity147
#print axioms mint147_verdict

end Mint147

end FrontierB3bMint
