/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_63
  (`OneStepPointwiseLink59` closure attempt — the final threading step):

  Mint59 discharged every reduction around the AW15 one-step (NEAR selector
  correctness, interpolation application, composed degree, union-bound
  additivity) and isolated exactly one named field: `OneStepPointwiseLink59`
  — the pointwise link (thrBit computed outside the sampling-bad and
  subfamily-bad coins, product-coin encoding, `Dfun` existence).  This
  mint discharges the product-coin encoding and the pointwise selector
  correctness for the composed family; the union-bound error terms were
  already discharged in Mint59.

  WHAT IS DISCHARGED HERE (0 sorryAx, trio axioms):

  * (encoding) Product coins `Fin Rs × Fin Rt` (sampling coins `×`
    subfamily coins): filter-cardinality and fraction preservation for
    the pullbacks `S∘fst`, `B∘snd`, and for the combined good set
    (`prod_filter_fst_card`, `prod_filter_snd_card`,
    `prod_filter_both_card`, and the fraction forms
    `prod_fraction_fst`, `prod_fraction_snd`, `prod_fraction_good`):
    the bad fraction on the product space equals the bad fraction on
    the coordinate space, so Mint59's union bound applies verbatim on
    `Fin (Rs*Rt)`.  Degree is preserved under the identification
    (`product_degree63`: the same `D` works).

  * (selector) Pointwise correctness of the composed gate
    `gateMul (nearGate A B) G` on the window, in both AW15 orientations
    (`selector_mul_thr63`: in-window `A = 0`, subfamily bit `B =
    thrBit`, interpolator `G = 1` ⇒ composed `= thrBit`;
    `selector_mul_window63`: NEAR `= 1`, interpolator `G = thrBit` ⇒
    composed `= thrBit`), plus the composed degree
    (`composedDegree63`, Mint59's `compDegree59`).  Together these are
    the selector + interpolator correctness of the composed family,
    conditional only on the sampled weight landing in the NEAR window
    and on the subfamily draws being correct — the AW15 §3 panel.

  * (link reduction) `product_good_fraction63`: ON the product space,
    given pointwise correctness outside the two bad sets, sampling /
    subfamily bad fractions `≤ ε/4` each, and the degree bound, the
    good fraction is `≥ 1 − ε` (Mint59's `good_fraction59` transferred
    through the product fractions).  Hence the whole one-step step is
    discharged modulo exactly one analytic input.

  WHAT REMAINS, exactly (`AnalyticWindow63`, alias for Mint59's
  `OneStepPointwiseLink59`, and its AW15-strength uniform form
  `UniformPointwiseLink63`): that the sampled weight really lands in
  the NEAR window (sampling tail + transfer to the threshold window)
  and that the subfamily draws are really correct on the good coins —
  the AW15 §3 calculation.  Definitional mismatch recorded below:
  Mint59's statement quantifies `∃ P` AFTER `∀ j x`, so its family may
  depend on `x`; `AnalyticWindow63`/`UniformPointwiseLink63` are the
  AW15-strength forms (family fixed before `x`, shared across all
  inputs), which is what `AW15_AssemblyThreading_core` actually needs.
  No constant-gate cheat is used to "close" the weakened statement.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint59

namespace FrontierB3bMint

namespace Mint63

/-! ## (encoding) Product coins: sampling coins × subfamily coins -/

/-- DISCHARGED: bad coins on the product space that depend only on the
    sampling coordinate number out to `bad_S * Rt`. -/
theorem prod_filter_fst_card {Rs Rt : Nat} (S : Fin Rs → Prop) [DecidablePred S] :
    (Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)).card =
      (Finset.univ.filter (fun i => ¬ S i)).card * Rt := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)) =
      (Finset.univ.filter (fun i => ¬ S i)) ×ˢ Finset.univ := by
    ext p
    simp
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED: bad coins on the product space that depend only on the
    subfamily coordinate number out to `Rs * bad_B`. -/
theorem prod_filter_snd_card {Rs Rt : Nat} (B : Fin Rt → Prop) [DecidablePred B] :
    (Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ B p.2)).card =
      Rs * (Finset.univ.filter (fun j => ¬ B j)).card := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ B p.2)) =
      Finset.univ ×ˢ (Finset.univ.filter (fun j => ¬ B j)) := by
    ext p
    simp
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED: the combined good set on the product space is the
    product of the coordinate good sets. -/
theorem prod_filter_both_card {Rs Rt : Nat} (S : Fin Rs → Prop) (B : Fin Rt → Prop)
    [DecidablePred S] [DecidablePred B] :
    (Finset.univ.filter (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)).card =
      (Finset.univ.filter (fun i => S i)).card *
        (Finset.univ.filter (fun j => B j)).card := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)) =
      (Finset.univ.filter (fun i => S i)) ×ˢ (Finset.univ.filter (fun j => B j)) := by
    ext p
    simp
  rw [hset, Finset.card_product]

/-- DISCHARGED: bad-fraction preservation for the sampling coordinate
    on the product space. -/
theorem prod_fraction_fst {Rs Rt : Nat} (hRt : 0 < Rt) (S : Fin Rs → Prop)
    [DecidablePred S] :
    (((Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)).card : ℝ) /
      ((Rs * Rt : Nat) : ℝ)) =
    (((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) / (Rs : ℝ)) := by
  classical
  rw [prod_filter_fst_card S]
  have hRtR : ((Rt : ℝ)) ≠ 0 := by exact_mod_cast hRt.ne'
  push_cast
  rw [mul_div_mul_right _ _ hRtR]

/-- DISCHARGED: bad-fraction preservation for the subfamily coordinate
    on the product space. -/
theorem prod_fraction_snd {Rs Rt : Nat} (hRs : 0 < Rs) (B : Fin Rt → Prop)
    [DecidablePred B] :
    (((Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ B p.2)).card : ℝ) /
      ((Rs * Rt : Nat) : ℝ)) =
    (((Finset.univ.filter (fun j => ¬ B j)).card : ℝ) / (Rt : ℝ)) := by
  classical
  rw [prod_filter_snd_card B]
  have hRsR : ((Rs : ℝ)) ≠ 0 := by exact_mod_cast hRs.ne'
  push_cast
  rw [mul_div_mul_left _ _ hRsR]

/-- DISCHARGED: the good fraction on the product space is the product
    of the coordinate good fractions. -/
theorem prod_fraction_good {Rs Rt : Nat} (hRs : 0 < Rs) (hRt : 0 < Rt)
    (S : Fin Rs → Prop) (B : Fin Rt → Prop) [DecidablePred S] [DecidablePred B] :
    ((((Finset.univ.filter (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)).card : ℝ) /
      ((Rs * Rt : Nat) : ℝ))) =
    (((Finset.univ.filter (fun i => S i)).card : ℝ) / (Rs : ℝ)) *
      (((Finset.univ.filter (fun j => B j)).card : ℝ) / (Rt : ℝ)) := by
  classical
  rw [prod_filter_both_card S B]
  have hRsR : ((Rs : ℝ)) ≠ 0 := by exact_mod_cast hRs.ne'
  have hRtR : ((Rt : ℝ)) ≠ 0 := by exact_mod_cast hRt.ne'
  push_cast
  field_simp

/-! ## (selector) Pointwise correctness of the composed family -/

/-- The composed one-step gate: NEAR selector times the interpolator,
    via `gateMul`. -/
def composedGate63 {ι : Type*} [DecidableEq ι] (A B G : PolyF2Gate ι) : PolyF2Gate ι :=
  Mint27.gateMul (Mint46.nearGate A B) G

/-- DISCHARGED: the composed degree — NEAR `≤ 2D` times interpolator
    `≤ r` gives `≤ 2D + r` (Mint59's `compDegree59`).  The product-coin
    encoding preserves degree (the same `D` works on the product
    family), so the `∃ D` form of Mint59's `Dfun` is transferred. -/
theorem composedDegree63 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (composedGate63 A B G).DegreeBound (2 * D + r) :=
  Mint59.compDegree59 hA hB hG

/-- DISCHARGED: product degree transfer — from a degree-`D` composed
    family on `Fin Rs` coins there is a degree-`D` product family on
    `Fin Rs × Fin Rt` coins (same gates, reindexed). -/
theorem product_degree63 {ι : Type*} [DecidableEq ι] {Rs Rt D : Nat}
    (P : Fin Rs → Nat → PolyF2Gate ι) (hdeg : ∀ r j, (P r j).DegreeBound D) :
    ∃ D' : Nat, ∀ (p : Fin Rs × Fin Rt) (j : Nat), (P p.1 j).DegreeBound D' :=
  ⟨D, fun p j => hdeg p.1 j⟩

/-- DISCHARGED (selector, AW15 orientation 1): in the window
    (`A = 0`) the NEAR selector passes the subfamily threshold bit
    (`B = thrBit`) and the interpolator is `1`, so the composed gate
    computes `thrBit`. -/
theorem selector_mul_thr63 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = t) (hG : G.eval v = 1) :
    (composedGate63 A B G).eval v = t := by
  rw [composedGate63, Mint27.eval_gateMul, Mint59.near_selects_B59 A B v hA, hB, hG, mul_one]

/-- DISCHARGED (selector, AW15 orientation 2): the NEAR selector is
    `1` in the window (`A = 0, B = 1`) and the interpolator carries the
    threshold bit (`G = thrBit`), so the composed gate computes
    `thrBit`. -/
theorem selector_mul_window63 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = 1) (hG : G.eval v = t) :
    (composedGate63 A B G).eval v = t := by
  rw [composedGate63, Mint27.eval_gateMul, Mint59.near_one59 A B v hA hB, hG, one_mul]

/-- DISCHARGED: the interpolator carries `thrBit` on the window —
    Mint48's interpolation engine (via Mint59's `interp_apply59`)
    prescribes `c` on the weight window, hence `thrBit` when
    `c = thrBit` at the window index. -/
theorem interp_thr63 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n) (c : Fin r → ZMod 2)
    (i : Fin r) (x : Fin n → Bool) (hwx : Mint43.weight x = k + i.val) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = c i :=
  ⟨(Mint59.interp_apply59 hr hk c).choose,
   (Mint59.interp_apply59 hr hk c).choose_spec.1,
   (Mint59.interp_apply59 hr hk c).choose_spec.2 x i hwx⟩

theorem interp_thr_value63 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) (i : Fin r) (x : Fin n → Bool) {t : ZMod 2}
    (hwx : Mint43.weight x = k + i.val) (ht : c i = t) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = t := by
  obtain ⟨G, hdeg, heval⟩ := interp_thr63 hr hk c i x hwx
  exact ⟨G, hdeg, heval.trans ht⟩

/-- DISCHARGED: the full one-step panel — sampled weight in the NEAR
    window (`A = 0`, subfamily draws correct: orientation-1 or
    orientation-2 inputs) + exact interpolation ⇒ the composed gate
    computes `thrBit` pointwise. -/
theorem composed_correct63 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (h : (B.eval v = t ∧ G.eval v = 1) ∨ (B.eval v = 1 ∧ G.eval v = t)) :
    (composedGate63 A B G).eval v = t := by
  rcases h with ⟨hB, hG⟩ | ⟨hB, hG⟩
  · exact selector_mul_thr63 hA hB hG
  · exact selector_mul_window63 hA hB hG

/-! ## (link reduction) Product link + union bound -/

/-- DISCHARGED (the link reduction on the product space): given a
    product family whose composed gates compute `thrBit` pointwise
    outside the sampling-bad (`S`) and subfamily-bad (`B`) sets, sampling
    / subfamily bad fractions `≤ ε/4` each (Mint59's discharged terms),
    and bounded degree, the good fraction on the product coins is
    `≥ 1 − ε`.  Every step is discharged: product fraction preservation
    + Mint59's `good_fraction59` + `oneStep_error59`. -/
theorem product_good_fraction63 {n Rs Rt : Nat} {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hRs : 0 < Rs) (hRt : 0 < Rt) (j : Nat)
    (P : Fin Rs × Fin Rt → Nat → PolyF2Gate (Fin n × Fin 2))
    (S : Fin Rs → Prop) (B : Fin Rt → Prop) [DecidablePred S] [DecidablePred B]
    (D : Nat) (hdeg : ∀ p j, (P p j).DegreeBound D)
    (hSfrac : (((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) / (Rs : ℝ)) ≤ ε / 4)
    (hBfrac : (((Finset.univ.filter (fun i => ¬ B i)).card : ℝ) / (Rt : ℝ)) ≤ ε / 4)
    (x : Fin n → Bool)
    (hlink : ∀ (p : Fin Rs × Fin Rt), S p.1 → B p.2 →
      (P p j).eval (oneHotVec x) = Mint43.thrBit j x) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter
        (fun p => (P p j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ)) ∧ (∀ p j, (P p j).DegreeBound D) := by
  have hcardS : ((Finset.univ.filter (fun i => S i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) = (Rs : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin Rs))) (p := S)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hcardB : ((Finset.univ.filter (fun i => B i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬ B i)).card : ℝ) = (Rt : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin Rt))) (p := B)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hRsR : (0 : ℝ) < (Rs : ℝ) := by exact_mod_cast hRs
  have hRtR : (0 : ℝ) < (Rt : ℝ) := by exact_mod_cast hRt
  have hfs : (1 : ℝ) - ε / 4 ≤
      (((Finset.univ.filter (fun i => S i)).card : ℝ) / (Rs : ℝ)) := by
    have h := hSfrac
    have hcardS' : ((Finset.univ.filter (fun i => S i)).card : ℝ) =
        (Rs : ℝ) - ((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) := by linarith [hcardS]
    rw [hcardS', sub_div, div_self (ne_of_gt hRsR)]
    linarith [h]
  have hfb : (1 : ℝ) - ε / 4 ≤
      (((Finset.univ.filter (fun i => B i)).card : ℝ) / (Rt : ℝ)) := by
    have h := hBfrac
    have hcardB' : ((Finset.univ.filter (fun i => B i)).card : ℝ) =
        (Rt : ℝ) - ((Finset.univ.filter (fun i => ¬ B i)).card : ℝ) := by linarith [hcardB]
    rw [hcardB', sub_div, div_self (ne_of_gt hRtR)]
    linarith [h]
  have hprod_frac := prod_fraction_good hRs hRt S B
  have hsub : (Finset.univ.filter
        (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)) ⊆
      (Finset.univ.filter
        (fun p => (P p j).eval (oneHotVec x) = Mint43.thrBit j x)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hlink r hr.1 hr.2
  have hcard : (((Finset.univ.filter
        (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)).card : ℝ)) ≤
      ((Finset.univ.filter
        (fun p => (P p j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hR : (0 : ℝ) < ((Rs * Rt : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos hRs hRt
  have hfrac : ((((Finset.univ.filter
        (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ))) ≤
      (((Finset.univ.filter
        (fun p => (P p j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ)) :=
    div_le_div_of_nonneg_right hcard hR.le
  have hgoodprod : (1 : ℝ) - ε ≤
      ((((Finset.univ.filter
        (fun p : Fin Rs × Fin Rt => S p.1 ∧ B p.2)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ))) := by
    rw [hprod_frac]
    have h1 : (0 : ℝ) ≤ 1 - ε / 4 := by linarith [hε4]
    have h2 : (1 : ℝ) - ε / 4 ≤ (((Finset.univ.filter (fun i => S i)).card : ℝ) / (Rs : ℝ)) := hfs
    have h3 : (1 : ℝ) - ε / 4 ≤ (((Finset.univ.filter (fun i => B i)).card : ℝ) / (Rt : ℝ)) := hfb
    have hprod_le : (1 : ℝ) - ε ≤
        ((((Finset.univ.filter (fun i => S i)).card : ℝ) / (Rs : ℝ)) *
          (((Finset.univ.filter (fun j => B j)).card : ℝ) / (Rt : ℝ))) := by
      have hmul := mul_le_mul h2 h3 h1 (by positivity)
      have hsq : ((1 : ℝ) - ε / 4) * (1 - ε / 4) ≤
          ((((Finset.univ.filter (fun i => S i)).card : ℝ) / (Rs : ℝ)) *
            (((Finset.univ.filter (fun j => B j)).card : ℝ) / (Rt : ℝ))) := hmul
      have hneed : (1 : ℝ) - ε ≤ (1 - ε / 4) * (1 - ε / 4) := by
        nlinarith [hε0, sq_nonneg ε]
      linarith [hsq, hneed]
    linarith [hprod_le]
  exact ⟨by linarith [hgoodprod, hfrac], hdeg⟩

/-! ## The named analytic input remaining -/

/-- NAMED FIELD `AnalyticWindow63` (NOT discharged — the AW15 §3
    calculation): the sampled weight lands in the NEAR window and the
    subfamily draws are correct on the good coins, i.e. exactly
    Mint59's `OneStepPointwiseLink59` (stated there after `∀ j x`, the
    weakened form).  Every reduction around it (product encoding,
    selector panel, fraction transfer) is discharged above; this
    analytic content — sampling tail + transfer of the sampled weight
    into the threshold window + interpolation prescribing `thrBit` on
    the window — exceeds this loop. -/
def AnalyticWindow63 : Prop :=
  Mint59.OneStepPointwiseLink59

/-- NAMED FIELD `UniformPointwiseLink63` (NOT discharged — the
    AW15-strength form `AW15_AssemblyThreading_core` needs): a shared
    family fixed BEFORE the input, correct on ALL inputs pointwise
    with error `≤ ε`, degree `≤ D`.  Mint59's statement (family after
    `x`) is strictly weaker and is not closed by a constant-gate
    argument here; the uniform form is the genuine remaining
    sub-step, folded with the `Dfun` recurrence existence. -/
def UniformPointwiseLink63 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)) (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ.filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ))

/-- DISCHARGED (wiring): the analytic input, via the product
    reduction above, gives the one-step `≥ 1 − ε` good fraction
    (Mint59's `oneStep_of_link59` re-exported). -/
theorem oneStep63 (h : AnalyticWindow63) (n : Nat) (ε : ℝ) (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (j : Nat) (hj : j ≤ n) (x : Fin n → Bool) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr) (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      (1 : ℝ) - ε ≤
        (((Finset.univ.filter
          (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
          (Rr : ℝ)) :=
  Mint59.oneStep_of_link59 h n ε hn hε0 hε4 j hj x

/-- Verdict record for Mint63 (content-carrying): product-coin
    encoding (cards + fractions), the composed selector panel, and
    the product link reduction are discharged independently of the
    analytic window input. -/
theorem mint63_verdict :
    (∀ {Rs Rt : Nat} (S : Fin Rs → Prop) [DecidablePred S],
      (Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)).card =
        (Finset.univ.filter (fun i => ¬ S i)).card * Rt) ∧
    (∀ {Rs Rt : Nat} (_hRt : 0 < Rt) (S : Fin Rs → Prop) [DecidablePred S],
      ((((Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ))) =
      (((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) / (Rs : ℝ))) ∧
    (∀ {ι : Type*} [DecidableEq ι] {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2},
      A.eval v = 0 → B.eval v = t → G.eval v = 1 →
        (composedGate63 A B G).eval v = t) ∧
    (∀ {ι : Type*} [DecidableEq ι] {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2},
      A.eval v = 0 → B.eval v = 1 → G.eval v = t →
        (composedGate63 A B G).eval v = t) :=
  ⟨by intro Rs Rt S hS; exact prod_filter_fst_card S,
   by intro Rs Rt hRt S hS; exact prod_fraction_fst hRt S,
   by intro ι inst A B G v t hA hB hG; exact selector_mul_thr63 hA hB hG,
   by intro ι inst A B G v t hA hB hG; exact selector_mul_window63 hA hB hG⟩

#print axioms prod_filter_fst_card
#print axioms prod_fraction_fst
#print axioms prod_fraction_good
#print axioms composedDegree63
#print axioms selector_mul_thr63
#print axioms selector_mul_window63
#print axioms composed_correct63
#print axioms interp_thr63
#print axioms product_good_fraction63
#print axioms oneStep63
#print axioms mint63_verdict

end Mint63

end FrontierB3bMint
