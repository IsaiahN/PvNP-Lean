/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_121
  (`LowDegreeSelector120` attack: the budget inequality — the last
  direct-AW15 analytic residue):

  Mint120 exhibited the exact sampled-weight selector
  (`sampleSelector120`, degree `<= s = ceilDiv10 n`) and the
  deterministic uniform gate `uniformGate120` reading `thrBit` on
  window-good coins at degree `<= s + swinSup120`, and isolated
  `LowDegreeSelector120` (a selector of degree `Dsel` with
  `Dsel + swinSup120 <= Dfun89`) as the remaining selector-form
  residue.  This mint attacks that budget and discharges:

  * THE DISCHARGED-SELECTOR BUDGET IS FALSE (DISCHARGED, new):
    `s + swinSup120 n eps <= Dfun89 n eps` fails at
    `n = 10^9`, `eps = 1/5`: `s = 100000000` while `Dfun89`
    has the Mint89 closed-form upper bound
    `(Dfun89 : R) <= 400*sqrt(n*(log(1/eps)+30)) <= 400*185000
    = 74000000 < 100000000 = s <= s + swinSup120`
    (`dfun_lt_s121`, `not_budget_s121`).  Hence the literal
    `Dsel = s` discharge cannot satisfy the Mint120 budget
    for all `n`: the deterministic route needs a STRICTLY
    lower-degree exact selector at large `n`.  The numeric
    comparison at `n = 10^7` (Mint116) is too weak for this
    purpose (`s = 10^6 < 7.4*10^6` there); the crossover is at
    `n >= 5*10^8`, witnessed at `10^9`.

  * STRICTLY-LOWER-DEGREE FORM (DISCHARGED, new): any witness
    to `LowDegreeSelector121` at `(10^9, 1/5)` must have
    `Dsel < s` (indeed `Dsel <= Dfun89 < s`, since
    `swinSup120 >= 0`) — `lt_s_of_lowDegree121`.  So the
    minimal remaining step is exactly a lower-degree exact
    sampled-weight selector; no cheaper `Dsel < s` exact
    construction is exhibited in this loop (the indicator
    polynomial has literal degree `s` over the sampled bits,
    and its `F2` multilinear lower bound is outside this
    loop's budget).

  * COMPOSITION (DISCHARGED, by application): a low-degree
    selector gives `UniformPointwise121` and hence `OneStep121`
    and the whole Mint54 chain (Mint120's reductions).

  Verdict: PARTIAL with named sub-field `LowDegreeSelector121`
  (the selector-form residue); the `Dsel = s` sub-route
  (`BudgetDischarged121`) is REFUTED.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint120

namespace FrontierB3bMint

open Filter Classical

namespace Mint121

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint120's `OneStep120`. -/
def OneStep121 : Prop :=
  Mint120.OneStep120

/-- DISCHARGED: `OneStep121` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep121_iff :
    OneStep121 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint120.oneStep120_iff

/-- NAMED SUB-FIELD `ComposedPointwise121` (NOT discharged):
Mint120's `ComposedPointwise120`. Retained as the original
alias field. -/
def ComposedPointwise121 : Prop :=
  Mint120.ComposedPointwise120

/-- DISCHARGED: `ComposedPointwise121` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise121_iff :
    ComposedPointwise121 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint120.composedPointwise120_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep121`. -/
theorem onestep121_of_composed121 (h : ComposedPointwise121) :
    OneStep121 :=
  Mint119.onestep119_of_composed119 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise121` (NOT
discharged): Mint120's `UniformPointwise120`. -/
def UniformPointwise121 : Prop :=
  Mint120.UniformPointwise120

/-- DISCHARGED: `UniformPointwise121` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise121_iff :
    UniformPointwise121 ↔ Mint112.PointwiseOnWindow112 :=
  Mint120.uniformPointwise120_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep121`. -/
theorem onestep121_of_uniform121 (h : UniformPointwise121) :
    OneStep121 :=
  Mint120.onestep120_of_uniform120 h

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise121`. -/
theorem composed121_of_uniform121 (h : UniformPointwise121) :
    ComposedPointwise121 :=
  Mint120.composed120_of_uniform120 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth121` (NOT discharged):
Mint120's `WindowWidth120`. -/
def WindowWidth121 : Prop :=
  Mint120.WindowWidth120

/-- NAMED PANEL ALIAS `ProductCoin121` (NOT discharged):
Mint120's `ProductCoin120`. -/
def ProductCoin121 : Prop :=
  Mint120.ProductCoin120

/-- THE ATTEMPTED FIELD `PerCoinSelector121` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector121 : Prop :=
  Mint120.PerCoinSelector120

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector121 : ¬ PerCoinSelector121 :=
  Mint120.not_perCoinSelector120

/-! ## The budget fields -/

/-- THE DISCHARGED-SELECTOR BUDGET `BudgetDischarged121`
(REFUTED below, `not_budget_s121`): the Mint120 discharged
selector (`Dsel = s`) would satisfy the budget for every
`(n, eps)` — `s + swinSup120 n eps <= Dfun89 n eps`. -/
def BudgetDischarged121 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    Mint57.ceilDiv10 n + Mint120.swinSup120 n ε ≤ Mint89.Dfun89 n ε

/-- NAMED SUB-FIELD `LowDegreeSelector121` (NOT discharged):
Mint120's `LowDegreeSelector120` — a sampled-weight selector
family of degree `Dsel` with `Dsel + swinSup120 <= Dfun89`.
The minimal remaining step, in strictly-lower-degree form
(`lt_s_of_lowDegree121`). -/
def LowDegreeSelector121 : Prop :=
  Mint120.LowDegreeSelector120

/-- DISCHARGED (degree accounting, Mint120 by application):
the discharged selector has degree `<= s`. -/
theorem dischargedSelector_degree121 (n : Nat) (r : Fin (Mint111.RrCanon n))
    (t : Nat) :
    (Mint120.sampleSelector120 n r t).DegreeBound (Mint57.ceilDiv10 n) :=
  Mint120.selector_degree120 n r t

/-- DISCHARGED (degree accounting, Mint120 by application):
the deterministic uniform gate has degree
`<= s + swinSup120`. -/
theorem uniformGate_degree121 (n : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) :
    (Mint120.uniformGate120 n ε r j).DegreeBound
      (Mint57.ceilDiv10 n + Mint120.swinSup120 n ε) :=
  Mint120.uniformGate_degree120 n ε r j

/-- DISCHARGED (degree accounting, Mint120 by application):
the deterministic uniform gate reads `thrBit` on window-good
coins. -/
theorem uniformGate_reads121 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (Mint120.uniformGate120 n ε r j).eval (oneHotVec x) =
      Mint43.thrBit j x :=
  Mint120.uniformGate_reads120 n hn x ε hε0 hε4 r j h

/-! ## The numeric budget refutation (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint: at `n = 10^9`, `eps = 1/5`,
`Dfun89` is below the sample size `s = 100000000` — the
Mint89 closed form gives
`(Dfun89 : R) <= 400 * sqrt(10^9 * (log 5 + 30)) <= 400 * 185000
= 74000000 < 100000000`, using the crude `log 5 <= 4`. -/
theorem dfun_lt_s121 :
    Mint89.Dfun89 1000000000 (1 / 5) < 100000000 := by
  have hdeg := Mint89.degreeClosed89 (1000000000) (1 / 5)
    (by norm_num) (by norm_num)
  have hlog : Real.log (1 / (1 / (5 : ℝ))) ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    norm_num at h ⊢
    linarith
  have hsqrt : Real.sqrt ((1000000000 : ℝ) *
      (Real.log (1 / (1 / (5 : ℝ))) + 30)) ≤ 185000 := by
    have hX : (1000000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30) ≤ (185000 : ℝ) ^ 2 := by
      nlinarith [hlog]
    have hnn := Real.sqrt_nonneg ((1000000000 : ℝ) *
      (Real.log (1 / (1 / (5 : ℝ))) + 30))
    have hsq : (Real.sqrt ((1000000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30))) ^ 2 ≤ (185000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact hX
    by_contra hgt
    have hgt' : (185000 : ℝ) < Real.sqrt ((1000000000 : ℝ) *
        (Real.log (1 / (1 / (5 : ℝ))) + 30)) := lt_of_not_ge hgt
    nlinarith [hgt', hnn, hsq]
  have hR : (Mint89.Dfun89 1000000000 (1 / 5) : ℝ) < 100000000 := by
    nlinarith [hdeg, hsqrt]
  exact_mod_cast hR

/-- DISCHARGED, NEW in this mint: at `n = 10^9`,
`s = ceilDiv10 n = 100000000`. -/
theorem s_eq_121 : Mint57.ceilDiv10 1000000000 = 100000000 := by
  unfold Mint57.ceilDiv10
  norm_num

/-- DISCHARGED, NEW in this mint — the discharged-selector
budget is FALSE: `BudgetDischarged121` would give
`s + swinSup120 <= Dfun89` at `(10^9, 1/5)`, hence
`100000000 <= Dfun89 10^9 (1/5)`, contradicting
`dfun_lt_s121`.  Hence no proof of `LowDegreeSelector121`
can use the literal `Dsel = s` selector for all `n`. -/
theorem not_budget_s121 : ¬ BudgetDischarged121 := by
  intro h
  have hle := h 1000000000 (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  rw [s_eq_121] at hle
  have hlt := dfun_lt_s121
  omega

/-- DISCHARGED, NEW in this mint (strictly-lower-degree form):
any witness to `LowDegreeSelector121` at `(10^9, 1/5)` must
have `Dsel < s` — indeed `Dsel <= Dfun89 < s`, since
`swinSup120 >= 0`.  So the minimal remaining step is a
selector of strictly lower degree than the discharged one. -/
theorem lt_s_of_lowDegree121 (h : LowDegreeSelector121) :
    ∃ Dsel : Nat,
      Dsel + Mint120.swinSup120 1000000000 (1 / 5) ≤
          Mint89.Dfun89 1000000000 (1 / 5) ∧
      Dsel < Mint57.ceilDiv10 1000000000 := by
  obtain ⟨Dsel, S, hbudget, _, _⟩ :=
    h 1000000000 (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hlt := dfun_lt_s121
  rw [s_eq_121]
  exact ⟨Dsel, hbudget, by omega⟩

/-! ## Composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction, Mint120 by application): a
low-degree selector gives `UniformPointwise121`. -/
theorem uniformPointwise121_of_selector121
    (h : LowDegreeSelector121) : UniformPointwise121 :=
  Mint120.uniformPointwise120_of_selector120 h

/-- DISCHARGED (reduction): `LowDegreeSelector121` implies
`OneStep121`. -/
theorem onestep121_of_selector121 (h : LowDegreeSelector121) :
    OneStep121 :=
  Mint120.onestep120_of_selector120 h

/-- DISCHARGED (reduction): `LowDegreeSelector121` implies
the recursive construction. -/
theorem recursive121_of_selector121 (h : LowDegreeSelector121) :
    Mint46.AW15_RecursiveConstruction :=
  Mint120.recursive120_of_selector120 h

/-- DISCHARGED (reduction): `LowDegreeSelector121` implies
Mint42 whole-cube assembly. -/
theorem assembly121_of_selector121 {I3 : ℝ} (hI3 : 0 < I3)
    (h : LowDegreeSelector121) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint120.assembly120_of_selector120 hI3 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction121 (hstep : OneStep121) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint120.construction120 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_121 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep121) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint120.assemblyVia54_120 hI3 hstep

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint120 by application). -/
theorem uniformFamilyDegreeN121 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint120.uniformFamilyDegreeN120 n

/-- Verdict record for Mint121 (content-carrying): the
discharged-selector budget is false (`not_budget_s121`), so
any low-degree selector witness is strictly below `s`
(`lt_s_of_lowDegree121`), while the selector-form residue
`LowDegreeSelector121` implies `UniformPointwise121` and the
whole Mint54 chain. -/
theorem mint121_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ BudgetDischarged121) ∧
    (¬ PerCoinSelector121) ∧
    (∀ (n : Nat) (r : Fin (Mint111.RrCanon n)) (t : Nat),
      (Mint120.sampleSelector120 n r t).DegreeBound
        (Mint57.ceilDiv10 n)) ∧
    (∀ (n : Nat) (ε : ℝ) (r : Fin (Mint111.RrCanon n)) (j : Nat),
      (Mint120.uniformGate120 n ε r j).DegreeBound
        (Mint57.ceilDiv10 n + Mint120.swinSup120 n ε)) ∧
    (LowDegreeSelector121 → UniformPointwise121) ∧
    (UniformPointwise121 → OneStep121) ∧
    (LowDegreeSelector121 → Mint46.AW15_RecursiveConstruction) ∧
    (LowDegreeSelector121 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_budget_s121, not_perCoinSelector121,
    fun n r t => dischargedSelector_degree121 n r t,
    fun n ε r j => uniformGate_degree121 n ε r j,
    fun h => uniformPointwise121_of_selector121 h,
    fun h => onestep121_of_uniform121 h,
    fun h => recursive121_of_selector121 h,
    fun h => assembly121_of_selector121 hI3 h⟩

#print axioms oneStep121_iff
#print axioms composedPointwise121_iff
#print axioms onestep121_of_composed121
#print axioms uniformPointwise121_iff
#print axioms onestep121_of_uniform121
#print axioms not_perCoinSelector121
#print axioms dischargedSelector_degree121
#print axioms uniformGate_degree121
#print axioms uniformGate_reads121
#print axioms dfun_lt_s121
#print axioms s_eq_121
#print axioms not_budget_s121
#print axioms lt_s_of_lowDegree121
#print axioms uniformPointwise121_of_selector121
#print axioms onestep121_of_selector121
#print axioms recursive121_of_selector121
#print axioms assembly121_of_selector121
#print axioms construction121
#print axioms assemblyVia54_121
#print axioms uniformFamilyDegreeN121
#print axioms mint121_verdict

end Mint121

end FrontierB3bMint
