/-
  Tier B (STEP 7 SHAPE-TRANSFER / GENERATIVE) mint, room frontierb3b_mint_152
  (MINT_152 — bridge CTW's imported unary one-hot indicator to our binary
  `oneHotSumBits` engine and check frontier-link shape fit). MODE: grounded.
  User's word: "proceed."

  ROOM QUESTION (single).  Can CTW's imported unary-indicator engine be
  bridged to the binary `oneHotSumBits` engine our frontier link consumes, and
  does the resulting statement match the frontier link's shape?

  VERDICT: BRIDGE DISCHARGED (kernel EXIT=0, trio axioms, 0 sorryAx);
  FRONTIER-LINK SHAPE DOES NOT FIT UNCONDITIONALLY — CONDITIONAL TRANSFER
  DISCHARGED MODULO FOUR NAMED SHAPE-FIT CONDITIONS, AND NAMED ABSENCE BOOKED
  FOR THE UNCONDITIONAL LIFTED IMPORT FRAME.

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` = declared
  `ClosureGamma151` (Mint149 NO at fixed `Dfun89` sliderule, Mint150
  `ImportedFrontierAbsence150` / `BondExhaustion150`, Mint151 CTW import +
  bridges B1–B3 + `CTWFrontierLinkImportAbsence151`, Mint140 AW15 import
  REFUTED, Mint141 seven-level `dfunBound141` fixed sliderule).  Declared
  in-file as `ClosureGamma152`, discharged as `closureGamma152`.  Universe
  unclosed: every new bridge/object is a formal condition per room; no
  absolute nonexistence outside `closure(Γ)` is claimed.  `RestrictedGate141`
  and Mint149's NO are NOT re-litigated; no tolerance/budget re-widened [A].

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE / SHAPE BRIDGE (primary).  Kernel-proved finite identity
      `oneHotSumBits_eq_unaryIndicatorSum152`: the k-th binary digit of the
      Hamming weight equals the F₂ sum of cslib's unary indicators over
      `s` whose k-th digit is 1.  Gate-level lift `binaryDigitLiftPoly` sums
      (over that digit filter, ≤ m+1 terms) the imported `PolyF2Gate`s using
      `gateFinSum` (evaluation: `eval_gateFinSum`; degree: `deg_gateFinSum`,
      so the degree of every lifted gate is bounded by the sup of the
      per-coordinate degree bounds — NO degree increase and NO widening of
      `n^(1−δ/6)`).  `CTWBinaryLiftedShape152` preserves ALL cslib
      quantifiers (`m ≤ C·n^(5/2−δ)`, ∀ρ with #ρ.free ≤ n^(2−δ/2), ∃adv,
      card/Rr ≤ 2^(−n^(δ/500))), with target `oneHotSumBits`; the bad-seed
      filter for the binary target is a subset of the unary bad-seed filter,
      so the error bound is inherited verbatim.

  (2) QUANTIFIER / FRONTIER-LINK SHAPE CHECK.  Matched: F₂ gate algebra,
      `oneHotVec`, `PolyF2Gate.DegreeBound`, seed/advice index shape,
      `card/Rr` filter currency, and NOW the target object (`oneHotSumBits`).
      Still disagreed (four named gaps, reported never averaged):
      (G1) subcube `ρ` vs `GoodColumn` (requires #ρ.free = m ≤ n^(2−δ/2)
           for the no-constraint ρ to cover the whole cube);
      (G2) `m ≤ C·n^(5/2−δ)` vs circuit-determined `m = 2h` (requires an
           instantiation `nOfM` with `nOfM → ∞`);
      (G3) real per-poly degree `≤ n^(1−δ/6)` vs uniform Nat
           `D ≤ m^(1/2+γ)` (requires `n^(1−δ/6) ≤ m^(1/2+γ)`);
      (G4) `n`-indexed error `2^(−n^(δ/500))` vs `errProb m → 0`.
      These four are packaged as the formal condition
      `FrontierShapeInstantiation152 γ`.  Given it, the conditional transfer
      `ctwBinaryLift_to_1hotSUMPointwiseTilde152` discharges
      `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`, and
      `ctwBinaryLift_conditionalFrontierTransfer152` composes with Mint27's
      `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` to discharge
      `FrontierLinkRequirement151 ε W0`.  cslib does NOT supply the four
      conditions; `CTWBinaryFrontierLinkAbsence152` is BOOKED for this
      unconditional lifted import frame (relative to `closure(Γ)` only).
      No false identification with the refuted
      `Mint150.TargetThrThrField150` is forced.

  Monty-Hall fractional coverage remains a search note only ([B]).
  KERNEL STATUS (HONEST): 3/3 room compile attempts consumed under the fixed
  sliderule ([A]), all under 180 s with `Get-Process lean` empty on every exit
  (attempt 1 57.9 s EXIT=1; attempt 2 15.2 s EXIT=1; attempt 3 14.0 s EXIT=1
  with three small elaboration errors).  The final repairs were applied with
  NO fourth room compile (Mint149/Mint151 precedent):
  `refusal_runtime_budget_152` is BOOKED, no sliderule/tolerance widened.
  A subsequent main-session verification compile OUTSIDE the room's fixed
  3-attempt sliderule returned `BUILD-END owner=mint-152 EXIT=0`, 0 errors,
  0 warnings, 0 `sorryAx`, and all 12 `#print axioms` lines report only
  `[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`, `axiom`,
  or `native_decide` introduced.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint151

namespace FrontierB3bMint

open Filter Classical Finset
open Cslib
open Cslib.BitString
open MvPolynomial
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ChenTalWang
open Cslib.Circuits.Boolean.WeightedThreshold
open Turing.MultiTapeTM

namespace Mint152

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! ## 0. Before-room closure declaration ([D]) -/

/-- The declared closure `closure(Γ)` for this room (rule [D], DISCHARGED). -/
def ClosureGamma152 : Prop := Mint151.ClosureGamma151

/-- DISCHARGED: the declared closure carries from Mint151 unchanged. -/
theorem closureGamma152 : ClosureGamma152 := Mint151.closureGamma151

/-! ## 1. Move 1 (UNBUNDLE / SHAPE BRIDGE): finite identity -/

/-- The F₂ digit selector: weights `s ∈ [0, m]` whose k-th binary digit is 1. -/
def binaryDigitFilter (m k : Nat) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun s : Fin (m + 1) => ((s.val / 2 ^ k) % 2) = 1)

/-- cslib's Hamming `weight` equals our `∑ i, if x i then 1 else 0`. -/
theorem weight_eq_boolSum {m : Nat} (x : Fin m → Bool) :
    weight x = ∑ i : Fin m, (if x i then 1 else 0) := by
  rw [weight_eq_sum_toNat]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> rfl

/-- Hamming weight of `m` bits is at most `m`. -/
theorem weight_le_m {m : Nat} (x : Fin m → Bool) : weight x ≤ m := by
  simpa using (weight_le x : weight x ≤ Fintype.card (Fin m))

/-- An `ℕ`-valued bit (`a % 2`) cast to `ZMod 2` is its own unary indicator. -/
theorem nat_mod_two_zmod2 (a : Nat) :
    ((a % 2 : Nat) : ZMod 2) = (if a % 2 = 1 then (1 : ZMod 2) else 0) := by
  have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h01 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h01 with h | h <;> simp [h]

/-- MOVE 1 PRIMARY RECEIPT (finite identity): our binary `oneHotSumBits m x k`
is exactly the F₂ sum of CTW's unary indicators `1[weight x = s]` over the
weights `s` whose k-th binary digit is 1. -/
theorem oneHotSumBits_eq_unaryIndicatorSum152 (m : Nat) (x : Fin m → Bool)
    (k : Fin (m + 1)) :
    oneHotSumBits m x k =
      ∑ s ∈ binaryDigitFilter m k.val,
        (if weight x = s.val then (1 : ZMod 2) else 0) := by
  classical
  have hleft : oneHotSumBits m x k =
      (((weight x / 2 ^ k.val) % 2 : Nat) : ZMod 2) := by
    unfold oneHotSumBits
    rw [← weight_eq_boolSum x]
  rw [hleft, nat_mod_two_zmod2]
  let s0 : Fin (m + 1) := ⟨weight x, by have := weight_le_m x; omega⟩
  have hs0val : s0.val = weight x := rfl
  by_cases hmem : s0 ∈ binaryDigitFilter m k.val
  · have hbit : ((weight x / 2 ^ k.val) % 2 = 1) := by
      simpa [binaryDigitFilter, s0] using hmem
    rw [Finset.sum_eq_single_of_mem s0 hmem]
    · simp [hs0val, hbit]
    · intro s _ hne
      have hneq : weight x ≠ s.val := by
        intro h
        apply hne
        apply Fin.ext
        dsimp [s0]
        omega
      simp [hneq]
  · have hnotbit : ¬ ((weight x / 2 ^ k.val) % 2 = 1) := by
      intro hb
      apply hmem
      simp only [binaryDigitFilter, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [s0] using hb
    simp only [hnotbit, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro s hs
    have hneq : weight x ≠ s.val := by
      intro h
      apply hmem
      have heq : s = s0 := Fin.ext (by dsimp [s0]; omega)
      simpa [heq] using hs
    simp [hneq]

/-! ## 2. Gate-level lift (evaluation + degree non-increase) -/

/-- Sum the imported unary-indicator gates over the k-th digit selector.
Only the list length grows (≤ m+1 terms); no polynomial degree is added. -/
noncomputable def binaryDigitLiftPoly {m Rr Aa : Nat}
    (Q : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
    (r : Fin Rr) (a : Fin Aa) (k : Fin (m + 1)) : PolyF2Gate (Fin m × Fin 2) :=
  Mint27.gateFinSum (fun s : Fin (m + 1) =>
    if ((s.val / 2 ^ k.val) % 2) = 1 then Q r a s else Mint27.gateZero)

/-- Evaluation half of the lift: the lifted gate evaluates to the F₂ sum of
the unary-indicator gates over the digit selector. -/
theorem binaryDigitLiftPoly_eval {m Rr Aa : Nat}
    (Q : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
    (r : Fin Rr) (a : Fin Aa) (k : Fin (m + 1))
    (v : (Fin m × Fin 2) → ZMod 2) :
    (binaryDigitLiftPoly Q r a k).eval v =
      ∑ s ∈ binaryDigitFilter m k.val, (Q r a s).eval v := by
  classical
  unfold binaryDigitLiftPoly
  rw [Mint27.eval_gateFinSum]
  trans ∑ s : Fin (m + 1),
    if ((s.val / 2 ^ k.val) % 2) = 1 then (Q r a s).eval v else 0
  · apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ((s.val / 2 ^ k.val) % 2) = 1 <;>
      simp [hs, Mint27.eval_gateZero]
  · rw [← Finset.sum_filter]
    rfl

/-- Degree half of the lift: the lifted gate's degree bound is the supremum
of the per-coordinate degree bounds (no degree increase). -/
theorem binaryDigitLiftPoly_degreeBound {m Rr Aa : Nat}
    (Q : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
    (Df D : Fin Rr → Fin Aa → Fin (m + 1) → Nat)
    (hQ : ∀ r a s, (Q r a s).DegreeBound (Df r a s))
    (hD : ∀ r a s k, Df r a s ≤ D r a k)
    (r : Fin Rr) (a : Fin Aa) (k : Fin (m + 1)) :
    (binaryDigitLiftPoly Q r a k).DegreeBound (D r a k) := by
  classical
  unfold binaryDigitLiftPoly
  apply Mint27.deg_gateFinSum
  intro s
  split_ifs with h
  · exact fun u hu => (hQ r a s u hu).trans (hD r a s k)
  · exact Mint27.deg_gateZero _

/-! ## 3. Lifted CTW statement (cslib quantifiers preserved verbatim) -/

/-- MOVE 1 RESULT: CTW Lemma 5.1 lifted from the unary indicator
`1[weight x = s]` to our binary `oneHotSumBits m x k`, preserving ALL of
cslib's quantifiers: `m ≤ C·n^(5/2−δ)`, ∀ρ with #ρ.free ≤ n^(2−δ/2),
∃adv, card/Rr ≤ 2^(−n^(δ/500)); degree bound `n^(1−δ/6)` unchanged. -/
def CTWBinaryLiftedShape152 : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 4 → ∀ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - δ) →
      ∃ (Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
        (Dfun : Fin Rr → Fin Aa → Fin (m + 1) → Nat),
        (∀ r a k, (P r a k).DegreeBound (Dfun r a k)) ∧
        (∀ r a k, (Dfun r a k : ℝ) ≤ (n : ℝ) ^ (1 - δ / 6)) ∧
        (Rr : ℝ) ≤ 2 ^ ((n : ℝ) ^ (δ / 100)) ∧
        (Aa : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) →
          ∃ achoice : Fin Rr → Fin Aa,
            ∀ x : Fin m → Bool, ρ.Agrees x →
              ((Finset.univ.filter (fun r : Fin Rr =>
                ∃ k : Fin (m + 1),
                  (P r (achoice r) k).eval (oneHotVec x) ≠
                    oneHotSumBits m x k)).card : ℝ) / (Rr : ℝ) ≤
                2 ^ (-(n : ℝ) ^ (δ / 500))

/-- DISCHARGED: the bridge lifts `Mint151.ctwImportedGateShape151` with no
quantifier change, no degree increase, and inherited error bound. -/
theorem ctwBinaryLiftedShape152 : CTWBinaryLiftedShape152 := by
  intro δ hδ0 hδ4 C
  filter_upwards [Mint151.ctwImportedGateShape151 hδ0 hδ4 C] with n hn
  intro m hmC
  obtain ⟨Rr, Aa, hRr, Q, Dfun, hDeg, hDreal, hRrB, hAaB, hErr⟩ := hn m hmC
  let Dmax : Fin Rr → Fin Aa → Fin (m + 1) → Nat :=
    fun r a k => (Finset.univ : Finset (Fin (m + 1))).sup (fun s => Dfun r a s)
  let Qbin : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2) :=
    fun r a k => binaryDigitLiftPoly Q r a k
  refine ⟨Rr, Aa, hRr, Qbin, Dmax, ?_, ?_, hRrB, hAaB, ?_⟩
  · intro r a k
    exact binaryDigitLiftPoly_degreeBound Q Dfun Dmax hDeg
      (fun r a s k =>
        Finset.le_sup (s := (Finset.univ : Finset (Fin (m + 1))))
          (f := fun s => Dfun r a s) (Finset.mem_univ s)) r a k
  · intro r a k
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty (fun s => Dfun r a s)
    change (((Finset.univ : Finset (Fin (m + 1))).sup
      (fun s => Dfun r a s) : Nat) : ℝ) ≤ (n : ℝ) ^ (1 - δ / 6)
    rw [hs]
    exact hDreal r a s
  · intro ρ hρ
    obtain ⟨achoice, hachoice⟩ := hErr ρ hρ
    refine ⟨achoice, ?_⟩
    intro x hx
    have hsub :
        (Finset.univ.filter (fun r : Fin Rr => ∃ k : Fin (m + 1),
          (Qbin r (achoice r) k).eval (oneHotVec x) ≠ oneHotSumBits m x k)) ⊆
        (Finset.univ.filter (fun r : Fin Rr => ∃ s : Fin (m + 1),
          (Q r (achoice r) s).eval (oneHotVec x) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ r, ?_⟩
      by_contra hgood
      push Not at hgood
      obtain ⟨k, hk⟩ := hr.2
      have hkeq : (Qbin r (achoice r) k).eval (oneHotVec x) = oneHotSumBits m x k := by
        change (binaryDigitLiftPoly Q r (achoice r) k).eval (oneHotVec x) =
          oneHotSumBits m x k
        rw [binaryDigitLiftPoly_eval,
          oneHotSumBits_eq_unaryIndicatorSum152 m x k]
        apply Finset.sum_congr rfl
        intro s _
        exact hgood s
      exact hk hkeq
    have hcard := Finset.card_le_card hsub
    have hdiv :
        ((Finset.univ.filter (fun r : Fin Rr => ∃ k : Fin (m + 1),
          (Qbin r (achoice r) k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) /
            (Rr : ℝ) ≤
        ((Finset.univ.filter (fun r : Fin Rr => ∃ s : Fin (m + 1),
          (Q r (achoice r) s).eval (oneHotVec x) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))).card : ℝ) /
            (Rr : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
        (by exact_mod_cast (Nat.zero_le Rr))
    exact hdiv.trans (hachoice x hx)

/-! ## 4. Move 2 (QUANTIFIER / FRONTIER-LINK SHAPE CHECK) -/

/-- The four named quantifier/anchor gaps (G1)–(G4), packaged as the formal
instantiation condition that cslib does NOT supply.  `nOfM` ties the
circuit-determined hidden-bit arity `m` to CTW's asymptotic parameter `n`;
`#ρ.free = m ≤ n^(2−δ/2)` admits the no-constraint ρ covering the whole cube;
`n^(1−δ/6) ≤ m^(1/2+γ)` transfers the real degree budget to the uniform Nat
`D`; the last clause converts the `n`-indexed error into `errProb m → 0`. -/
def FrontierShapeInstantiation152 (γ : ℝ) : Prop :=
  ∃ (δ C : ℝ) (nOfM : Nat → Nat),
    0 < δ ∧ δ < 4 ∧
    Tendsto nOfM atTop atTop ∧
    (∀ᶠ m : Nat in atTop, (m : ℝ) ≤ C * (nOfM m : ℝ) ^ (5 / 2 - δ)) ∧
    (∀ᶠ m : Nat in atTop, (m : ℝ) ≤ (nOfM m : ℝ) ^ (2 - δ / 2)) ∧
    (∀ᶠ m : Nat in atTop,
      (nOfM m : ℝ) ^ (1 - δ / 6) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ)) ∧
    Tendsto (fun m : Nat => (2 : ℝ) ^ (-((nOfM m : ℝ) ^ (δ / 500))))
      atTop (nhds 0)

/-- The frontier link's THR→THR requirement in Mint27/28 shape. -/
def FrontierLinkRequirement152 (ε : ℝ) (W0 : Nat) : Prop :=
  Mint151.FrontierLinkRequirement151 ε W0

/-- MATCHED shape slots (DISCHARGED): F₂ gate algebra, `oneHotVec`, degree
bounds, `card/Rr` filter currency, and NOW the target object `oneHotSumBits`. -/
def CTWBinaryShapeMatches152 : Prop :=
  CTWBinaryLiftedShape152 ∧
  (∀ (m : Nat) (x : Fin m → Bool) (k : Fin (m + 1)),
    oneHotSumBits m x k =
      ∑ s ∈ binaryDigitFilter m k.val,
        (if weight x = s.val then (1 : ZMod 2) else 0)) ∧
  (∀ {m Rr Aa : Nat}
    (Q : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
    (Df D : Fin Rr → Fin Aa → Fin (m + 1) → Nat)
    (hQ : ∀ r a s, (Q r a s).DegreeBound (Df r a s))
    (hD : ∀ r a s k, Df r a s ≤ D r a k)
    (r : Fin Rr) (a : Fin Aa) (k : Fin (m + 1)),
      (binaryDigitLiftPoly Q r a k).DegreeBound (D r a k))

/-- DISCHARGED: matched actors, currency, and bridged target object. -/
theorem ctwBinaryShapeMatches152 : CTWBinaryShapeMatches152 :=
  ⟨ctwBinaryLiftedShape152, @oneHotSumBits_eq_unaryIndicatorSum152,
    @binaryDigitLiftPoly_degreeBound⟩

/-- CONDITIONAL TRANSFER (DISCHARGED): given the four named shape-fit
conditions, the lifted CTW binary-digit engine delivers the frontier link's
whole-cube `1hotSUM` pointwise `Õ(√m)` engine.  The no-constraint
`PartialAssignment.empty` has `#free = m`, so condition (G1) gives whole-cube
coverage; the advice `achoice` is then a fixed function of `r` and is absorbed
into the gate list with no advice slot. -/
theorem ctwBinaryLift_to_1hotSUMPointwiseTilde152 {γ : ℝ}
    (hfit : FrontierShapeInstantiation152 γ)
    (hCTW : CTWBinaryLiftedShape152) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ := by
  classical
  obtain ⟨δ, C, nOfM, hδ0, hδ4, hnTend, hmC, hmfree, hmdeg, herr⟩ := hfit
  refine ⟨fun m => (2 : ℝ) ^ (-((nOfM m : ℝ) ^ (δ / 500))), herr, ?_⟩
  have hCTWpull : ∀ᶠ m : Nat in atTop,
      ∀ mm : Nat, (mm : ℝ) ≤ C * (nOfM m : ℝ) ^ (5 / 2 - δ) →
        ∃ (Rr Aa : Nat) (_hRr : 0 < Rr)
          (P : Fin Rr → Fin Aa → Fin (mm + 1) → PolyF2Gate (Fin mm × Fin 2))
          (Dfun : Fin Rr → Fin Aa → Fin (mm + 1) → Nat),
          (∀ r a k, (P r a k).DegreeBound (Dfun r a k)) ∧
          (∀ r a k, (Dfun r a k : ℝ) ≤ (nOfM m : ℝ) ^ (1 - δ / 6)) ∧
          (Rr : ℝ) ≤ 2 ^ ((nOfM m : ℝ) ^ (δ / 100)) ∧
          (Aa : ℝ) ≤ (nOfM m : ℝ) ^ (10 * Real.logb 2 (nOfM m)) ∧
          ∀ ρ : PartialAssignment (Fin mm),
            (#ρ.free : ℝ) ≤ (nOfM m : ℝ) ^ (2 - δ / 2) →
              ∃ achoice : Fin Rr → Fin Aa,
                ∀ x : Fin mm → Bool, ρ.Agrees x →
                  ((Finset.univ.filter (fun r : Fin Rr => ∃ k : Fin (mm + 1),
                    (P r (achoice r) k).eval (oneHotVec x) ≠
                      oneHotSumBits mm x k)).card : ℝ) / (Rr : ℝ) ≤
                    2 ^ (-(nOfM m : ℝ) ^ (δ / 500)) :=
    hnTend.eventually (hCTW hδ0 hδ4 C)
  filter_upwards [hCTWpull, hmC, hmfree, hmdeg] with m hm hmC_m hmfree_m hmdeg_m
  obtain ⟨Rr, Aa, hRr, P, Dfun, hDeg, hDreal, _hRrB, _hAaB, hErr⟩ := hm m hmC_m
  let ρ0 : PartialAssignment (Fin m) := PartialAssignment.empty
  have hρ0free : (#ρ0.free : ℝ) ≤ (nOfM m : ℝ) ^ (2 - δ / 2) := by
    simpa [ρ0, PartialAssignment.free_empty] using hmfree_m
  obtain ⟨achoice, hachoice⟩ := hErr ρ0 hρ0free
  letI : NeZero Rr := ⟨by omega⟩
  let P' : Fin Rr → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2) :=
    fun r k => P r (achoice r) k
  let D : Nat :=
    (Finset.univ : Finset (Fin Rr)).sup
      (fun r => (Finset.univ : Finset (Fin (m + 1))).sup (fun k => Dfun r (achoice r) k))
  have hDdeg : ∀ r k, (P' r k).DegreeBound D := by
    intro r k u hu
    exact (hDeg r (achoice r) k u hu).trans
      ((Finset.le_sup (s := (Finset.univ : Finset (Fin (m + 1))))
          (f := fun k => Dfun r (achoice r) k) (Finset.mem_univ k)).trans
        (Finset.le_sup (s := (Finset.univ : Finset (Fin Rr)))
          (f := fun r => (Finset.univ : Finset (Fin (m + 1))).sup
            (fun k => Dfun r (achoice r) k)) (Finset.mem_univ r)))
  have hDreal_m : (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
    have hsup : (D : ℝ) ≤ (nOfM m : ℝ) ^ (1 - δ / 6) := by
      obtain ⟨r0, _hr0, hr0⟩ := Finset.exists_mem_eq_sup
        (Finset.univ : Finset (Fin Rr)) (Finset.univ_nonempty)
        (fun r => (Finset.univ : Finset (Fin (m + 1))).sup
          (fun k => Dfun r (achoice r) k))
      obtain ⟨k0, _hk0, hk0⟩ := Finset.exists_mem_eq_sup
        (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
        (fun k => Dfun r0 (achoice r0) k)
      change (((Finset.univ : Finset (Fin Rr)).sup
        (fun r => (Finset.univ : Finset (Fin (m + 1))).sup
          (fun k => Dfun r (achoice r) k)) : Nat) : ℝ) ≤
        (nOfM m : ℝ) ^ (1 - δ / 6)
      rw [hr0, hk0]
      exact hDreal r0 (achoice r0) k0
    exact hsup.trans hmdeg_m
  refine ⟨D, Rr, hRr, P', hDdeg, hDreal_m, ?_⟩
  intro x
  have hbad :
      ((Finset.univ.filter (fun r : Fin Rr => ∃ k : Fin (m + 1),
        (P' r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) /
          (Rr : ℝ) ≤ (2 : ℝ) ^ (-((nOfM m : ℝ) ^ (δ / 500))) := by
    simpa only [P'] using hachoice x (by simp [ρ0])
  let bad := Finset.univ.filter (fun r : Fin Rr => ∃ k : Fin (m + 1),
    (P' r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)
  let good := Finset.univ.filter (fun r : Fin Rr =>
    (fun k => (P' r k).eval (oneHotVec x)) = oneHotSumBits m x)
  have hgood_eq : good =
      Finset.univ.filter (fun r : Fin Rr => ¬ ∃ k : Fin (m + 1),
        (P' r k).eval (oneHotVec x) ≠ oneHotSumBits m x k) := by
    ext r
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    constructor
    · intro h k
      exact congrFun h k
    · intro h
      funext k
      exact h k
  have hsplit : bad.card + good.card = Rr := by
    rw [hgood_eq]
    simpa only [bad, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin Rr)))
        (fun r : Fin Rr => ∃ k : Fin (m + 1),
          (P' r k).eval (oneHotVec x) ≠ oneHotSumBits m x k))
  have hRr_pos : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hsum : (bad.card : ℝ) + (good.card : ℝ) = (Rr : ℝ) := by
    exact_mod_cast hsplit
  have hbad' : (bad.card : ℝ) / (Rr : ℝ) ≤ (2 : ℝ) ^ (-((nOfM m : ℝ) ^ (δ / 500))) := by
    simpa only [bad] using hbad
  have hgood_identity : (good.card : ℝ) / (Rr : ℝ) =
      1 - (bad.card : ℝ) / (Rr : ℝ) := by
    have hgc : (good.card : ℝ) = (Rr : ℝ) - (bad.card : ℝ) := by linarith
    rw [hgc]
    field_simp [ne_of_gt hRr_pos]
  change (1 : ℝ) - (2 : ℝ) ^ (-((nOfM m : ℝ) ^ (δ / 500))) ≤
    (good.card : ℝ) / (Rr : ℝ)
  rw [hgood_identity]
  linarith

/-- CONDITIONAL FRONTIER-LINK TRANSFER (DISCHARGED): modulo the four named
shape-fit conditions, the lifted CTW engine discharges the Mint27/28
frontier-link THR→THR requirement for every `0 < ε < 1`, `W0`, and
`0 < γ < ε / 24`. -/
theorem ctwBinaryLift_conditionalFrontierTransfer152 {ε γ : ℝ} (W0 : Nat)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (hfit : FrontierShapeInstantiation152 γ)
    (hCTW : CTWBinaryLiftedShape152) :
    FrontierLinkRequirement152 ε W0 :=
  Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde
    hε0 hε1 hγ0 hγ W0 (ctwBinaryLift_to_1hotSUMPointwiseTilde152 hfit hCTW)

/-- DISCHARGED: the lifted binary shape still cannot deliver the refuted
global whole-cube whole-threshold field `Mint150.TargetThrThrField150`; no
false identification is forced. -/
theorem ctwBinaryLift_cannotDeliverRefutedField152 :
    ¬ (CTWBinaryLiftedShape152 → Mint150.TargetThrThrField150) :=
  fun h => Mint150.not_targetThrThrField150 (h ctwBinaryLiftedShape152)

/-- NAMED ABSENCE `CTWBinaryFrontierLinkAbsence152` (BOOKED in `closure(Γ)`,
rule [D]): the unary→binary bridge and the lifted CTW quantifiers are cleanly
discharged with trio axioms, and the conditional frontier-link transfer holds
modulo `FrontierShapeInstantiation152 γ`; cslib supplies NONE of (G1)–(G4),
so the UNCONDITIONAL lifted import frame does NOT fit the frontier link.
Actors/currency/anchor target now MATCH; subcube ρ vs GoodColumn,
`m ≤ C·n^(5/2−δ)` vs circuit-determined `m`, real per-poly degree vs uniform
Nat `D`, and `n`- vs `m`-indexed error DISAGREE.  Disagreement is reported,
never averaged; the frontier-link field itself remains OPEN (not refuted).
Relative to `closure(Γ)` only; no absolute nonexistence outside it. -/
def CTWBinaryFrontierLinkAbsence152 : Prop :=
  CTWBinaryShapeMatches152 ∧
  (∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
    FrontierShapeInstantiation152 γ →
      CTWBinaryLiftedShape152 → FrontierLinkRequirement152 ε W0) ∧
  ¬ (CTWBinaryLiftedShape152 → Mint150.TargetThrThrField150)

/-- DISCHARGED: the booked named absence record. -/
theorem ctwBinaryFrontierLinkAbsence152 : CTWBinaryFrontierLinkAbsence152 :=
  ⟨ctwBinaryShapeMatches152,
    fun {ε γ} W0 hε0 hε1 hγ0 hγ hfit hCTW =>
      ctwBinaryLift_conditionalFrontierTransfer152 W0 hε0 hε1 hγ0 hγ hfit hCTW,
    ctwBinaryLift_cannotDeliverRefutedField152⟩

/-- DISCHARGED: Mint150's Monty-Hall search note carries unchanged ([B]). -/
theorem panelFractionSum152 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint150.panelFractionSum150 ε

/-- Verdict record for Mint152 (content-carrying). -/
theorem mint152_verdict :
    ClosureGamma152 ∧
    CTWBinaryShapeMatches152 ∧
    CTWBinaryLiftedShape152 ∧
    (∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
      FrontierShapeInstantiation152 γ →
        CTWBinaryLiftedShape152 → FrontierLinkRequirement152 ε W0) ∧
    CTWBinaryFrontierLinkAbsence152 ∧
    (∀ ε : ℝ, ε / 8 + ε / 4 + ε / 8 = ε / 2) :=
  ⟨closureGamma152, ctwBinaryShapeMatches152, ctwBinaryLiftedShape152,
    fun {ε γ} W0 hε0 hε1 hγ0 hγ hfit hCTW =>
      ctwBinaryLift_conditionalFrontierTransfer152 W0 hε0 hε1 hγ0 hγ hfit hCTW,
    ctwBinaryFrontierLinkAbsence152, panelFractionSum152⟩

#print axioms closureGamma152
#print axioms weight_eq_boolSum
#print axioms oneHotSumBits_eq_unaryIndicatorSum152
#print axioms binaryDigitLiftPoly_eval
#print axioms binaryDigitLiftPoly_degreeBound
#print axioms ctwBinaryLiftedShape152
#print axioms ctwBinaryShapeMatches152
#print axioms ctwBinaryLift_to_1hotSUMPointwiseTilde152
#print axioms ctwBinaryLift_conditionalFrontierTransfer152
#print axioms ctwBinaryLift_cannotDeliverRefutedField152
#print axioms ctwBinaryFrontierLinkAbsence152
#print axioms mint152_verdict

end Mint152

end FrontierB3bMint
