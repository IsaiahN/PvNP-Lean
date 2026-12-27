/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_70
  (the AW15 degree budget: REFUTATION of the exact full-range route,
  option (c) — the Mint69 `D = n` construction is degree-optimal, and
  the `O(√(m log 1/ε))` budget cannot be met by any exact all-`x`
  gate on the full weight range):

  WHAT THIS MINT DOES (REFUTED / CLOSED by refutation):

  * (subwindow budget, DISCHARGED — the Mint69 construction restricted)
    `subwindow_interp70`: on any weight window `[k, k+r)` the
    Mint47/Mint48 machinery (proved `AW15_BinomDetOne`) gives an
    exact gate of degree `r − 1` (`Mint47.degreeBound_windowGate`).
    So the AW15 degree scale `O(√(m ln 1/ε))` is attained by the
    *window width*, not by the full range: covering the full weight
    range `[0, n]` needs window width `r = n + 1`, i.e. degree `n`
    (Mint69's `thr_gate69`). A wider claim ("degree `r − 1` works
    on the full range with `r ≪ n`") is exactly what is refuted
    below.

  * (kernel counterexample / lower bound, DISCHARGED) `exact_degree_ge_n70`:
    the threshold bit `thrBit 1` on the full range `[0, n]` — i.e.
    the OR function — has exact `F₂` degree `n`: every gate
    computing it on *every* `x` has degree `≥ n`.  Proof by the
    top-coefficient / full-cube sum argument recycled from
    Mint25's discharged `poly_sum_zero_plain`: a monomial of
    degree `< n` misses some coordinate, so pairs up under the
    flip involution and sums to `0` over the cube
    (`Mint25.mono_sum_zero_plain`); hence any gate of degree
    `< n` sums to `0` over the cube.  But
    `sum_thrBit_one70` computes `∑_x thrBit 1 x = 1` in `ZMod 2`
    (all `2^n` inputs sum to `0` for `n ≥ 1`, plus the single
    zero input), contradiction.  The bound is tight: Mint69's
    `thr_gate69` at `j = 1` exhibits exact degree `n`.

  * (sqrt budget impossible for the exact route, DISCHARGED)
    `sqrt_budget_eventually_lt70`: for every fixed `C > 0` and
    `0 < ε < 1/4`, eventually `C·√(n·ln(1/ε)) < n` (squaring).
    Combined with the lower bound in
    `exact_family_sqrt_impossible70`: no exact all-`x` gate can
    meet the AW15 sharp degree budget, for any constant `C`, at
    any fixed `ε < 1/4`.  The full weight range is the kernel
    window where the subgraph determinative (exact) degree is
    `n`, not `√`.

  * (corrected hypothesis, NAMED) `CorrectedBudget70`:
    `Mint46.AW15_ThresholdPolySharp` — the AW15 budget only makes
    sense with per-`x` probabilistic error `≤ ε` (a `≥ 1 − ε`
    good fraction over the coins of a *distribution*, Mint46's
    `Dfun` recursion, whose closed form / closing inequality are
    already discharged in Mint46), i.e. with the window
    restriction + sampling + error budget of AW15 §3.  The
    error-`0`, all-`x`, all-coins form attempted by extending
    Mint69's interpolation is refuted; this mint makes no claim
    that the corrected form is false, and does not prove it.

  Verdict: REFUTED (option (c)) — the exact full-range route to
  `O(√(m log 1/ε))` is impossible; corrected hypothesis named.
  No P=NP / P!=NP claim.  Scope note: the lower bound is for
  gates exact on *every* `x`; AW15's probabilistic statement
  (`CorrectedBudget70`, Mint46's recursion) is untouched by it.
-/
import FrontierB3bMint69
import FrontierB3bMint48
import FrontierB3bMint47
import FrontierB3bMint46
import FrontierB3bMint25
import FrontierB3bMint51

open Filter
open FrontierB3bShadow

namespace FrontierB3bMint

namespace Mint70

/-! ## The subwindow budget (discharged restriction of Mint69) -/

/-- DISCHARGED (subwindow budget): on any weight window `[k, k+r)`
there is a gate of degree `r − 1` taking prescribed values `c i`
on every input of weight `k + i` — Mint47's discharged
interpolation (proved `AW15_BinomDetOne` via Mint48), with the
Mint46 `k + r ≤ n` side condition unused exactly as in Mint69.
In particular the degree scale is the window width `r − 1`; the
full range is the case `r = n + 1`. -/
theorem subwindow_interp70 (n r k : Nat) (hr : 0 < r) (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (r - 1) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i := by
  classical
  obtain ⟨a, ha⟩ := Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved r k c
  refine ⟨Mint47.windowGate (Finset.univ : Finset (Fin n)) a,
    Mint47.degreeBound_windowGate hr (Finset.univ : Finset (Fin n)) a, ?_⟩
  intro x i hw
  apply Mint47.windowGate_interp (Finset.univ : Finset (Fin n)) k a c ha x i
  rw [Mint47.weightOn_univ]
  exact hw

/-- DISCHARGED (Mint69 by application): the full range is the
subwindow `r = n + 1`, degree `n` — the construction whose
minimality is refuted-improved below. -/
theorem fullrange_interp70 (n j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint69.thr_gate69 n j

/-! ## The kernel: exact full-range degree is `n` (OR / `thrBit 1`) -/

/-- Weight `0` iff `x` is the all-zero vector. -/
theorem weight_eq_zero_iff {n : Nat} (x : Fin n → Bool) :
    Mint43.weight x = 0 ↔ x = (fun _ => false) := by
  constructor
  · intro h
    funext i
    by_contra hi
    have htrue : x i = true := by cases hxi : x i <;> simp_all
    have hge : 1 ≤ (∑ j : Fin n, (if x j then (1 : Nat) else 0)) := by
      have h1 : (1 : Nat) ≤ (if x i then 1 else 0) := by simp [htrue]
      exact h1.trans
        (Finset.single_le_sum (f := fun j : Fin n => if x j then (1 : Nat) else 0)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    have hsum0 : (∑ j : Fin n, (if x j then (1 : Nat) else 0)) = 0 := h
    omega
  · intro h
    rw [h]
    simp [Mint43.weight]

/-- DISCHARGED (`∑_x thrBit 1 x = 1` in `ZMod 2`): the full-cube
top-coefficient witness.  `thrBit 1 x = 1 + [x = 0]` in `ZMod 2`;
summing, `∑_x 1 = (2^n : ZMod 2) = 0` for `n ≥ 1` and the
singleton indicator sums to `1`. -/
theorem sum_thrBit_one70 (n : Nat) (hn : 1 ≤ n) :
    (∑ x : Fin n → Bool, Mint43.thrBit 1 x) = 1 := by
  classical
  have hthr : ∀ x : Fin n → Bool,
      Mint43.thrBit 1 x =
        (1 : ZMod 2) + (if x = (fun _ => false) then (1 : ZMod 2) else 0) := by
    intro x
    by_cases h0 : x = (fun _ => false)
    · have hw : Mint43.weight x = 0 := (weight_eq_zero_iff x).mpr h0
      have hthr0 : Mint43.thrBit 1 x = 0 := by simp [Mint43.thrBit, hw]
      rw [hthr0]
      simp [h0, CharTwo.add_self_eq_zero]
    · have hw : 1 ≤ Mint43.weight x := by
        have hx : x ≠ (fun _ => false) := h0
        obtain ⟨i, hi⟩ : ∃ i, x i = true := by
          by_contra hcon
          apply hx
          funext i
          cases hxi : x i
          · rfl
          · exact False.elim (hcon ⟨i, hxi⟩)
        have h1 : (1 : Nat) ≤ (if x i then 1 else 0) := by simp [hi]
        calc (1 : Nat) ≤ (if x i then 1 else 0) := h1
          _ ≤ ∑ j : Fin n, (if x j then 1 else 0) :=
            Finset.single_le_sum (f := fun j : Fin n => if x j then (1 : Nat) else 0)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simp [Mint43.thrBit, hw, h0]
  rw [Finset.sum_congr rfl (fun x _ => hthr x), Finset.sum_add_distrib]
  have hones : (∑ _x : Fin n → Bool, (1 : ZMod 2)) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.cast_pow]
    have h2 : ((2 : Nat) : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [h2]
    simp
  have hind : (∑ x : Fin n → Bool,
      (if x = (fun _ => false) then (1 : ZMod 2) else 0)) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hones, hind, zero_add]

/-- DISCHARGED (exact degree lower bound `Ω(n)` — in fact `= n`):
no gate of degree `< n` computes `thrBit 1` (the OR function) on
every input.  The degree-`n` Mint69 construction is therefore
minimal for the exact full-range route. -/
theorem exact_degree_ge_n70 (n : Nat) (hn : 1 ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat) (hdeg : G.DegreeBound D)
    (hexact : ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :
    n ≤ D := by
  by_contra hlt
  have hlt : D < n := by omega
  have hsum0 : (∑ x : Fin n → Bool, G.eval (oneHotVec x)) = 0 :=
    Mint25.poly_sum_zero_plain G hdeg hlt
  have hsum1 : (∑ x : Fin n → Bool, G.eval (oneHotVec x)) =
      ∑ x : Fin n → Bool, Mint43.thrBit 1 x :=
    Finset.sum_congr rfl (fun x _ => hexact x)
  rw [hsum1, sum_thrBit_one70 n hn] at hsum0
  exact zero_ne_one hsum0.symm

/-- DISCHARGED (no exact gate of degree `≤ n − 1`, `n ≥ 1`):
the `D = n` bound is sharp for the exact full-range route. -/
theorem not_exact_degree_le70 (n : Nat) (hn : 1 ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2))
    (hexact : ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :
    ¬ G.DegreeBound (n - 1) := by
  intro hdeg
  have h := exact_degree_ge_n70 n hn G (n - 1) hdeg hexact
  omega

/-! ## The `√`-budget is unattainable by the exact route -/

/-- DISCHARGED (analytic budget eventually below the line):
for fixed `C > 0` and `0 < ε < 1/4`, `C·√(n·ln(1/ε)) < n`
eventually (squaring: equivalent to `C²·ln(1/ε) < n`). -/
theorem sqrt_budget_eventually_lt70 {C : ℝ} (_hC : 0 < C) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ (n : Nat) in atTop, C * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) < n := by
  have h1ε : (1 : ℝ) < 1 / ε := by
    rw [one_lt_div hε0]
    linarith
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg h1ε.le
  set A : ℝ := C ^ 2 * Real.log (1 / ε) with hAdef
  refine (eventually_ge_atTop (⌈A⌉₊ + 1)).mono (fun n hn => ?_)
  have hnA : A < n := by
    have hceil : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have hcast : ((⌈A⌉₊ + 1 : Nat) : ℝ) = (⌈A⌉₊ : ℝ) + 1 := by push_cast; ring
    have hncast : ((n : ℝ)) ≥ ((⌈A⌉₊ + 1 : Nat) : ℝ) := by exact_mod_cast hn
    rw [hcast] at hncast
    linarith
  have hn0 : (0 : ℝ) < n := by
    have hA0 : (0 : ℝ) ≤ A := mul_nonneg (sq_nonneg C) hL
    linarith
  by_contra hge
  have hge : (n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := le_of_not_gt hge
  have hsq : (n : ℝ) * n ≤ (C * Real.sqrt ((n : ℝ) * Real.log (1 / ε))) *
      (C * Real.sqrt ((n : ℝ) * Real.log (1 / ε))) :=
    mul_self_le_mul_self (Nat.cast_nonneg n) hge
  have hs2 : (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ^ 2 =
      (n : ℝ) * Real.log (1 / ε) :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hL)
  have hprod : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - A) := mul_pos hn0 (by linarith)
  nlinarith [hsq, hs2, hprod, hAdef.le]

/-- DISCHARGED (refutation of the exact route at the AW15 budget):
no gate exact on every `x` can meet `D ≤ C·√(n·ln(1/ε))`, for
any constant `C`, at any fixed `0 < ε < 1/4` (eventually in `n`).
The Mint69 degree-`n` interpolation cannot be squeezed to the
`√` scale without the probabilistic/window correction. -/
theorem exact_family_sqrt_impossible70 {C : ℝ} (hC : 0 < C) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ (n : Nat) in atTop,
      ¬ ∃ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
        G.DegreeBound D ∧
        (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) ∧
        (D : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by
  filter_upwards [sqrt_budget_eventually_lt70 hC hε0 hε4,
    eventually_ge_atTop 1] with n hnbudget hn1
  rintro ⟨G, D, hdeg, hexact, hD⟩
  have hge := exact_degree_ge_n70 n hn1 G D hdeg hexact
  have hcast : (n : ℝ) ≤ D := by exact_mod_cast hge
  linarith [hnbudget, hD, hcast]

/-! ## The corrected hypothesis (named) -/

/-- CORRECTED HYPOTHESIS (named): the AW15 `O(√(m ln 1/ε))`
budget as the *probabilistic* Mint46 statement — degree
`C·√(m·ln(1/ε))` gates from a shared-randomness distribution,
correct per `x` with good fraction `≥ 1 − ε`, via the recursive
sampling/window construction.  This mint refutes only the
error-`0`, all-`x` strengthening of it; the corrected form
itself (Mint46's `AW15_RecursiveConstruction`, whose degree
closed form `degree_closed_form` and closing inequality
`closing_ineq` are discharged in Mint46) is NOT refuted here. -/
def CorrectedBudget70 : Prop := Mint46.AW15_ThresholdPolySharp

/-- The named corrected hypothesis is definitionally Mint46's
sharp AW15 statement. -/
theorem corrected_budget70_iff :
    CorrectedBudget70 ↔ Mint46.AW15_ThresholdPolySharp := Iff.rfl

/-- The corrected hypothesis, if it held, would be consumed
through Mint46's discharged `sharp_of_recursive` chain — the
reduction this refutation does not touch.  (Re-exported so the
named target is wired, not orphaned.) -/
theorem sharp_of_recursive70 (h : Mint46.AW15_RecursiveConstruction) :
    CorrectedBudget70 :=
  Mint46.sharp_of_recursive h

/-- Verdict record for Mint70 (content-carrying): subwindow
interpolation (degree = window width − 1), the exact degree-`n`
lower bound + tightness (Mint69 `j = 1`), and the evental
impossibility of the AW15 budget for the exact route. -/
theorem mint70_verdict :
    (∀ (n r k : Nat), 0 < r → ∀ (c : Fin r → ZMod 2),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (r - 1) ∧
        ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
          G.eval (oneHotVec x) = c i) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
      G.DegreeBound D →
      (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) → n ≤ D) ∧
    (∃ G : PolyF2Gate (Fin 1 × Fin 2), G.DegreeBound 1 ∧
      ∀ (x : Fin 1 → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :=
  ⟨subwindow_interp70, exact_degree_ge_n70,
    fullrange_interp70 1 1⟩

#print axioms subwindow_interp70
#print axioms fullrange_interp70
#print axioms weight_eq_zero_iff
#print axioms sum_thrBit_one70
#print axioms exact_degree_ge_n70
#print axioms not_exact_degree_le70
#print axioms sqrt_budget_eventually_lt70
#print axioms exact_family_sqrt_impossible70
#print axioms corrected_budget70_iff
#print axioms sharp_of_recursive70
#print axioms mint70_verdict

end Mint70

end FrontierB3bMint
