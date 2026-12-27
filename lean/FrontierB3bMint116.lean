/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_116
  (`PerCoinSelector115` attack: one Dfun89-bounded window per coin
  covering all its window-good weights — the irreducible core):

  Mint115 formalized the catalog-route selection as
  `PerCoinSelector115`: for every `n, eps` in range, a selector
  `sel` mapping each canonical coin `r` ALONE to a window
  `(k, width)` with `0 < width`, `k ≤ n`, `width ≤ Dfun89 n eps`,
  containing the weight of EVERY window-good `x` for that coin
  (window at `eps/2`).  Its sufficiency (`uniform115_of_selector115`)
  was discharged; the selection itself was left named, with the
  observation (not proved) that for a fixed coin, window-good
  `x` include both extremes, so no sub-`n` window per coin can
  cover them.  This mint proves that observation and refutes the
  selector:

  * BOTH EXTREMES ARE WINDOW-GOOD (DISCHARGED, new, generic):
    for every `n ≥ 10` and `0 < eps < 1/4`, both
    `x = fun _ => false` (weight `0`, sample weight `0`) and
    `x = fun _ => true` (weight `n`, sample weight `s`) are
    `WindowGood112` at `eps/2` on every canonical coin: the
    sampled mean coincides with the true mean, while the
    deviation term is strictly positive.  Hence the set of
    window-good weights of any fixed coin contains BOTH `0`
    and `n`.

  * THE SELECTOR FORCES WIDTH `≥ n+1` (DISCHARGED):
    a window containing weight `0` has `k = 0`; a window with
    `k = 0` containing weight `n` has `width > n`.  So
    `PerCoinSelector115` would imply `n + 1 ≤ Dfun89 n eps`
    for every `n ≥ 10`, `0 < eps < 1/4`
    (`selector_implies_large116`).

  * THE NUMERIC CONTRADICTION (DISCHARGED):
    `Dfun89` has the closed-form upper bound
    `400 * sqrt(n * (log(1/eps) + 30))` (Mint89).  At
    `n = 10^7`, `eps = 1/5` this is `< 10^7 + 1` (crude
    `log 5 ≤ 4`, so the radicand is `≤ 34 * 10^7 < 18500^2`).
    Hence `PerCoinSelector115` is FALSE
    (`not_perCoinSelector116`).

  * WHAT SURVIVES (DISCHARGED): the full-range selector
    `(0, n+1)` still covers every `x` (the unconditional
    selector at degree `n`); selector sufficiency, degree
    absorption, and the whole Mint54-chain composition are
    discharged by application to Mint115.  The refutation
    does NOT touch `UniformPointwise115`: Mint115 explicitly
    does not assert the converse (uniform ⇒ selector), and a
    uniform family need not consist of single-window catalog
    gates.  `UniformPointwise115` remains the minimal named
    remainder.

  Verdict: REFUTED for `PerCoinSelector115` (the catalog-route
  selection); PARTIAL overall with the single minimal named
  sub-field `UniformPointwise116` (plus numeric
  `WindowWidth116`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint115

namespace FrontierB3bMint

open Filter Classical

namespace Mint116

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint115's `OneStep115`. -/
def OneStep116 : Prop :=
  Mint115.OneStep115

/-- DISCHARGED: `OneStep116` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep116_iff :
    OneStep116 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint115.oneStep115_iff

/-- NAMED SUB-FIELD `ComposedPointwise116` (NOT discharged):
Mint115's `ComposedPointwise115`. Retained as the original
alias field. -/
def ComposedPointwise116 : Prop :=
  Mint115.ComposedPointwise115

/-- DISCHARGED: `ComposedPointwise116` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise116_iff :
    ComposedPointwise116 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint115.composedPointwise115_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep116`. -/
theorem onestep116_of_composed116 (h : ComposedPointwise116) :
    OneStep116 :=
  Mint115.onestep115_of_composed115 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise116` (NOT
discharged): Mint115's `UniformPointwise115` =
`Mint112.PointwiseOnWindow112`.  The refutation below kills
the catalog-route selector, NOT this field: a uniform family
need not be a single-window catalog selection (Mint115's
converse is explicitly not asserted). -/
def UniformPointwise116 : Prop :=
  Mint115.UniformPointwise115

/-- DISCHARGED: `UniformPointwise116` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise116_iff :
    UniformPointwise116 ↔ Mint112.PointwiseOnWindow112 :=
  Mint115.uniformPointwise115_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise116`. -/
theorem composed116_of_uniform116 (h : UniformPointwise116) :
    ComposedPointwise116 :=
  Mint115.composed115_of_uniform115 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep116`. -/
theorem onestep116_of_uniform116 (h : UniformPointwise116) :
    OneStep116 :=
  Mint115.onestep115_of_uniform115 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth116` (NOT discharged):
Mint115's `WindowWidth115`. -/
def WindowWidth116 : Prop :=
  Mint115.WindowWidth115

/-- THE ATTEMPTED FIELD `PerCoinSelector116` (REFUTED below):
Mint115's `PerCoinSelector115`. -/
def PerCoinSelector116 : Prop :=
  Mint115.PerCoinSelector115

/-! ## The extremes are window-good (DISCHARGED, new) -/

/-- DISCHARGED: the all-false input has weight `0`. -/
theorem weight_false116 (n : Nat) :
    Mint43.weight ((fun _ => false) : Fin n → Bool) = 0 := by
  simp [Mint43.weight]

/-- DISCHARGED: the all-true input has weight `n`. -/
theorem weight_true116 (n : Nat) :
    Mint43.weight ((fun _ => true) : Fin n → Bool) = n := by
  simp [Mint43.weight]

/-- DISCHARGED: the all-false input has sample weight `0`. -/
theorem sampleWeight_false116 (n : Nat)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint46.sampleWeight ((fun _ => false) : Fin n → Bool) σ = 0 := by
  simp [Mint46.sampleWeight]

/-- DISCHARGED: the all-true input has sample weight `s`. -/
theorem sampleWeight_true116 (n : Nat)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint46.sampleWeight ((fun _ => true) : Fin n → Bool) σ =
      Mint57.ceilDiv10 n := by
  simp [Mint46.sampleWeight]

/-- DISCHARGED (deviation positivity): the Mint65 window
deviation at `eps/2` is strictly positive for
`0 < eps < 1/4`. -/
theorem dev_pos116 {n : Nat} (hn : 10 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    0 < Mint65.windowDev n (ε / 2) := by
  unfold Mint65.windowDev
  have hlog : 0 < Real.log (1 / (ε / 2)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith : (0 : ℝ) < ε / 2)]
    linarith
  have h1 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : 0 < Real.sqrt (Real.log (1 / (ε / 2))) := Real.sqrt_pos.mpr hlog
  have h3 : 0 < Real.sqrt (n : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (by omega : 0 < n)
  exact div_pos (mul_pos h1 h2) h3

/-- DISCHARGED, NEW in this mint (extremes are window-good):
the all-false input is window-good at `eps/2` on every
canonical coin — its sampled mean `0` equals its true mean
`0`, while the deviation is positive, so it is neither
sample-bad nor upper-bad. -/
theorem windowGood_false116 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n ((fun _ => false) : Fin n → Bool) (ε / 2) r := by
  have hdev : 0 < Mint65.windowDev n (ε / 2) := dev_pos116 hn hε0 hε4
  constructor
  · intro hbad
    unfold Mint73.SampleBad73 at hbad
    rw [weight_false116, sampleWeight_false116] at hbad
    simp only [Nat.cast_zero, zero_div, zero_sub] at hbad
    unfold Mint65.windowDev at hdev
    linarith
  · intro hbad
    unfold Mint112.UpperBad112 at hbad
    rw [weight_false116, sampleWeight_false116] at hbad
    simp only [Nat.cast_zero, zero_div, zero_add] at hbad
    linarith

/-- DISCHARGED, NEW in this mint (extremes are window-good):
the all-true input is window-good at `eps/2` on every
canonical coin — its sampled mean `1` equals its true mean
`1`, while the deviation is positive. -/
theorem windowGood_true116 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n ((fun _ => true) : Fin n → Bool) (ε / 2) r := by
  have hdev : 0 < Mint65.windowDev n (ε / 2) := dev_pos116 hn hε0 hε4
  have hs : ((Mint57.ceilDiv10 n : Nat) : ℝ) ≠ 0 := by
    have h := Mint57.ceilDiv10_pos hn
    exact_mod_cast (ne_of_gt h)
  have hnR : ((n : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro hbad
    unfold Mint73.SampleBad73 at hbad
    rw [weight_true116, sampleWeight_true116] at hbad
    rw [div_self hs, div_self hnR] at hbad
    unfold Mint65.windowDev at hdev
    linarith
  · intro hbad
    unfold Mint112.UpperBad112 at hbad
    rw [weight_true116, sampleWeight_true116] at hbad
    rw [div_self hs, div_self hnR] at hbad
    linarith

/-! ## The selector forces width `≥ n+1` (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint: any per-coin selector
covering all window-good weights must satisfy
`n + 1 ≤ Dfun89 n eps`, because covering weight `0` forces
`k = 0` and covering weight `n` then forces `width > n`. -/
theorem selector_implies_large116 (h : PerCoinSelector116)
    (n : Nat) (hn : 10 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) :
    n + 1 ≤ Mint89.Dfun89 n ε := by
  obtain ⟨sel, hsel, hcover⟩ := h n ε hn hε0 hε4
  obtain ⟨i, hi⟩ := hcover ((fun _ => false) : Fin n → Bool) r
    (windowGood_false116 n hn ε hε0 hε4 r)
  rw [weight_false116] at hi
  have hk0 : (sel r).1 = 0 := by omega
  obtain ⟨i', hi'⟩ := hcover ((fun _ => true) : Fin n → Bool) r
    (windowGood_true116 n hn ε hε0 hε4 r)
  rw [weight_true116] at hi'
  have hlt : i'.val < (sel r).2 := i'.isLt
  have hle := (hsel r).2.2
  omega

/-! ## The numeric contradiction (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint: at `n = 10^7`, `eps = 1/5`,
`Dfun89` is below `n + 1` — the Mint89 closed form gives
`(Dfun89 : ℝ) ≤ 400 * sqrt(10^7 * (log 5 + 30)) ≤ 400 * 18500
< 10^7 + 1`, using the crude `log 5 ≤ 4`. -/
theorem dfun_lt_succ116 :
    Mint89.Dfun89 10000000 (1 / 5) < 10000000 + 1 := by
  have hdeg := Mint89.degreeClosed89 (10000000) (1 / 5)
    (by norm_num) (by norm_num)
  have hlog : Real.log (1 / (1 / (5 : ℝ))) ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    norm_num at h ⊢
    linarith
  have hsqrt : Real.sqrt ((10000000 : ℝ) *
      (Real.log (1 / (1 / (5 : ℝ))) + 30)) ≤ 18500 := by
    have hX : (10000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30) ≤ (18500 : ℝ) ^ 2 := by
      nlinarith [hlog]
    have hnn := Real.sqrt_nonneg ((10000000 : ℝ) *
      (Real.log (1 / (1 / (5 : ℝ))) + 30))
    have hsq : (Real.sqrt ((10000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30))) ^ 2 ≤ (18500 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact hX
    by_contra hgt
    have hgt' : (18500 : ℝ) < Real.sqrt ((10000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30)) := lt_of_not_ge hgt
    nlinarith [hgt', hnn, hsq]
  have hR : (Mint89.Dfun89 10000000 (1 / 5) : ℝ) < 10000001 := by
    nlinarith [hdeg, hsqrt]
  exact_mod_cast hR

/-! ## The refutation (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint — `PerCoinSelector115` is
FALSE: it would force `10^7 + 1 ≤ Dfun89 10^7 (1/5)`, which
the closed form contradicts.  This is a refutation of the
catalog-route selector only; it does not touch
`UniformPointwise115`, whose converse (uniform ⇒ selector)
Mint115 explicitly does not assert. -/
theorem not_perCoinSelector116 : ¬ PerCoinSelector116 := by
  intro h
  have hpos : 0 < Mint111.RrCanon 10000000 := Mint111.RrCanon_pos (by norm_num)
  have hlarge := selector_implies_large116 h 10000000 (by norm_num) (1 / 5)
    (by norm_num) (by norm_num) ⟨0, hpos⟩
  have hlt := dfun_lt_succ116
  omega

/-! ## The selector construction that survives (DISCHARGED) -/

/-- DISCHARGED (the full-range selector construction): the
constant selector `fun _ => (0, n+1)` is the unconditional
per-coin window at width `n+1` — it exists, but (by the
refutation above) not at width `≤ Dfun89` in general. -/
def fullRangeSelector116 (n : Nat) :
    Fin (Mint111.RrCanon n) → Nat × Nat :=
  fun _ => (0, n + 1)

/-- DISCHARGED: the full-range selector covers every `x`. -/
theorem fullRangeSelector_covers116 (n : Nat) (x : Fin n → Bool)
    (r : Fin (Mint111.RrCanon n)) :
    Mint78.WindowContains78 x (fullRangeSelector116 n r).1
      (fullRangeSelector116 n r).2 :=
  Mint115.fullRangeSelector_covers115 n x r

/-- DISCHARGED (selector sufficiency, Mint115 by
application): a per-coin selector would give
`UniformPointwise116` — vacuously true now that the
selector is refuted, but the implication is the discharged
Mint115 result. -/
theorem uniform116_of_selector116 (h : PerCoinSelector116) :
    UniformPointwise116 :=
  Mint115.uniform115_of_selector115 h

/-- DISCHARGED (the selected gate, Mint115 by application). -/
noncomputable def selectedGate116 (n : Nat)
    (sel : Fin (Mint111.RrCanon n) → Nat × Nat)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint115.selectedGate115 n sel r j

/-- DISCHARGED: the selected gate reads `thrBit` on a window
containing `x` (Mint115 by application). -/
theorem selectedGate_reads116 {n : Nat}
    (sel : Fin (Mint111.RrCanon n) → Nat × Nat)
    (r : Fin (Mint111.RrCanon n)) {j : Nat} (hr : 0 < (sel r).2)
    {x : Fin n → Bool}
    (hpos : Mint78.WindowContains78 x (sel r).1 (sel r).2) :
    (selectedGate116 n sel r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint115.selectedGate_reads115 sel r hr hpos

/-- DISCHARGED (degree absorption, Mint115 by application):
under `WindowWidth116`, every window-good pair admits a
`Dfun89`-bounded catalog gate (per pair). -/
theorem perPairAbsorbed116
    (hw : WindowWidth116) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint115.perPairAbsorbed115 hw n hn x ε hε0 hε4 r h j

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical116_of_uniform116 (h : UniformPointwise116) :
    Mint111.CanonicalComposed111 :=
  Mint115.canonical115_of_uniform115 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction116 (hstep : OneStep116) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint115.construction115 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive116 (hstep : OneStep116) :
    Mint46.AW15_RecursiveConstruction :=
  Mint115.recursive115 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_116 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep116) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint115.assemblyVia54_115 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive116_of_uniform116 (h : UniformPointwise116) :
    Mint46.AW15_RecursiveConstruction :=
  Mint115.recursive115_of_uniform115 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly116_of_uniform116 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise116) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint115.assembly115_of_uniform115 hI3 h

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint115 by application). -/
theorem uniformFamilyDegreeN116 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint115.uniformFamilyDegreeN115 n

/-- Verdict record for Mint116 (content-carrying): the
catalog-route per-coin selector is REFUTED (both extremes
are window-good, forcing width `≥ n+1`, contradicting the
`Dfun89` closed form at `n = 10^7`, `eps = 1/5`); the
full-range selector at degree `n`, selector sufficiency,
degree absorption, and the whole chain (recursive + sharp +
whole-cube assembly) are discharged; the chain also follows
from the single remaining named sub-field
`UniformPointwise116` (whose converse-to-selector Mint115
explicitly does not assert, so the refutation does not
touch it); under `WindowWidth116` every window-good pair
admits a `Dfun89`-bounded catalog gate (per pair). -/
theorem mint116_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector116) ∧
    (PerCoinSelector116 → UniformPointwise116) ∧
    (UniformPointwise116 → OneStep116) ∧
    (UniformPointwise116 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise116 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (∀ (n : Nat), ∃ (P : Fin (Mint111.RrCanon n) → Nat →
        PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (WindowWidth116 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (Mint89.Dfun89 n ε) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  refine ⟨not_perCoinSelector116,
    fun h => uniform116_of_selector116 h,
    fun h => onestep116_of_uniform116 h,
    fun h => recursive116_of_uniform116 h,
    fun h => assembly116_of_uniform116 hI3 h,
    fun n => uniformFamilyDegreeN116 n, ?_⟩
  intro hw n hn x ε hε0 hε4 r h j
  exact perPairAbsorbed116 hw n hn x ε hε0 hε4 r h j

#print axioms oneStep116_iff
#print axioms composedPointwise116_iff
#print axioms onestep116_of_composed116
#print axioms uniformPointwise116_iff
#print axioms composed116_of_uniform116
#print axioms onestep116_of_uniform116
#print axioms weight_false116
#print axioms weight_true116
#print axioms sampleWeight_false116
#print axioms sampleWeight_true116
#print axioms dev_pos116
#print axioms windowGood_false116
#print axioms windowGood_true116
#print axioms selector_implies_large116
#print axioms dfun_lt_succ116
#print axioms not_perCoinSelector116
#print axioms fullRangeSelector_covers116
#print axioms uniform116_of_selector116
#print axioms selectedGate_reads116
#print axioms perPairAbsorbed116
#print axioms canonical116_of_uniform116
#print axioms construction116
#print axioms recursive116
#print axioms assemblyVia54_116
#print axioms recursive116_of_uniform116
#print axioms assembly116_of_uniform116
#print axioms uniformFamilyDegreeN116
#print axioms mint116_verdict

end Mint116

end FrontierB3bMint
