/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_79
  (`ProductCoin78` attempt — the sharp window sizing, the last
  AW-side named step):

  Mint78 named `ProductCoin78 Dfun`: the canonical product coin with
  EXPLICIT per-coin positioned windows `(kOf, rOf)` (sizing
  `0 < rOf ≤ Dfun n ε`, `kOf + rOf ≤ n`), degree budgets,
  subfamily-bad `≤ ε/8`, the selector-band clause and the
  interpolator-reading clause on two-sided-good ∧ B coins, and
  per-coin window containment on two-sided-good coins.  Its
  reductions (forgetting the windows to `ProductCoin77 →
  ProductCoin76 → OneStep72`, and the Mint54 chain by application)
  are discharged in Mint78.  This mint attacks the sharp sizing:

  * THE WIDTH BUDGET (DISCHARGED, analytic): the Mint78 sampled
    window transports to a true-weight window of half-width
    `δ·n`, `δ = √10·√(ln 1/ε)/√n`; hence
    `2·δ·n = 2√10·√(n·L) ≤ 7·√(n·(L+30))` with `L = ln(1/ε)`
    (`delta_mul_n79`, `width_budget79`).  So the *width* is within
    the sharp `O(√(n·(L+30)))` scale that bounds `Dfun` in Mint46.
  * THE PER-PAIR WINDOW SELECTION (DISCHARGED, conditional): for a
    *given* good pair `(x, σ)` with the window top `Hi ≤ n`,
    the integer window `[⌊Lo⌋₊, ⌈Hi⌉₊)` — selected from the
    sampled weight alone, not from the true weight — contains
    the true weight, has `0 < r` and `k + r ≤ n`, and has
    `(r:ℝ) < 2δn + 2` (`pair_window79`).  The degree-budget
    comparison `r ≤ Dfun n ε` then follows from
    `2δn + 2 ≤ Dfun n ε` (`pair_window_degree79`).
  * THE UNIFORM PER-COIN SIZING (REFUTED): the residual named
    field `SharpWindowSizing79` isolates exactly the window part
    of `ProductCoin78` (per-*coin* `(kOf, rOf)` with
    `kOf + rOf ≤ n` containing the true weight for *every* `x`
    on good coins).  It is REFUTED (`sizing_refuted79`): on the
    all-true input (`weight = n`) some canonical coin is good
    (Mint78's band `ε/2 < 1`), and no window with `k + r ≤ n`
    contains weight `n` (`n = k + i`, `i < r` gives `k + r ≥
    n + 1`).  Hence `ProductCoin78` is uninhabited for every
    `Dfun` (`productCoin78_refuted79`).  The obstruction is the
    *uniformity* + the `w = n` boundary (Mint46's `k + r ≤ n`
    side condition), NOT the width: the conditional per-pair
    sizing above accounts for everything else.  A repair would
    need `k + r ≤ n + 1` (or excluding the weight-`n` input)
    and coin/x-dependent positioning.
  * THE REDUCTIONS (DISCHARGED): `SharpWindowSizing79 →
    ProductCoin78` given `ProductCoin77` (`productCoin78_of_sizing`),
    `ProductCoin78 → ProductCoin77 → ProductCoin76 → OneStep72`,
    and the Mint54 chain (assembly/Tilde/CAPP) by application.

  Verdict: REFUTED (as stated) — `ProductCoin78` and
  `SharpWindowSizing79` are unsatisfiable (uniform per-coin
  windows cannot contain the weight-`n` boundary input under
  `k + r ≤ n`); the sharp width budget and the conditional
  per-pair sizing are discharged.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint78
import FrontierB3bMint46
import FrontierB3bMint70

open Filter Classical

namespace FrontierB3bMint

namespace Mint79

/-! ## The width budget (analytic, discharged) -/

/-- The Mint78 sampled-window half-width: band half-width
`δ = √10·√(ln(1/ε))/√n` at the weight scale. -/
noncomputable def delta79 (n : Nat) (ε : ℝ) : ℝ :=
  (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)

/-- DISCHARGED: `δ·n = √10·√L·√n` with `L = ln(1/ε)` (for
`0 < n`). -/
theorem delta_mul_n79 {n : Nat} (hn : 0 < n) (ε : ℝ) :
    delta79 n ε * (n : ℝ) =
      Real.sqrt 10 * Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ) := by
  unfold delta79
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hnnz : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnR
  have hdiv : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
    (div_eq_iff hnnz).mpr hsq.symm
  rw [div_mul_eq_mul_div, mul_div_assoc, hdiv]

/-- DISCHARGED (`√10 ≤ 7/2`, `√(nL) ≤ √(n(L+30))`): the Mint78
window half-width times two is within the sharp
`O(√(n·(L+30)))` scale. -/
theorem width_budget79 {n : Nat} (hn : 10 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    2 * (delta79 n ε * (n : ℝ)) ≤
      7 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  rw [delta_mul_n79 (show 0 < n by omega) ε]
  have hL0 : (0 : ℝ) ≤ Real.log (1 / ε) := by
    have h1ε : (1 : ℝ) < 1 / ε := by
      rw [one_lt_div hε0]
      linarith
    exact Real.log_nonneg h1ε.le
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt10 : Real.sqrt 10 ≤ 7 / 2 := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ≤ (7 / 2 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)] at h
  have hBs : Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ) =
      Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by
    calc Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ)
        = Real.sqrt (Real.log (1 / ε) * (n : ℝ)) :=
          (Real.sqrt_mul hL0 _).symm
      _ = Real.sqrt ((n : ℝ) * Real.log (1 / ε)) := by rw [mul_comm]
  have hmul : (n : ℝ) * Real.log (1 / ε) ≤
      (n : ℝ) * (Real.log (1 / ε) + 30) := by
    have h1 : Real.log (1 / ε) ≤ Real.log (1 / ε) + 30 := by linarith [hL0]
    exact mul_le_mul_of_nonneg_left h1 hnR
  have hle : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
      Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
    Real.sqrt_le_sqrt hmul
  have hnn : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
    Real.sqrt_nonneg _
  have hs10 : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hB : (0 : ℝ) ≤ Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ) := by
    rw [hBs]
    exact Real.sqrt_nonneg _
  calc 2 * (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ))
      = 2 * Real.sqrt 10 * (Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ)) :=
        by ring
    _ ≤ 7 * (Real.sqrt (Real.log (1 / ε)) * Real.sqrt (n : ℝ)) := by
        nlinarith [hsqrt10, hB, hs10]
    _ ≤ 7 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
        rw [hBs]
        nlinarith [hle, hnn]

/-! ## The conditional per-pair window selection (discharged) -/

/-- DISCHARGED (per-pair window selection from the sampled weight,
conditional on `Hi ≤ n`): on a two-sided-good pair `(x, σ)` the
window `[⌊Lo⌋₊, ⌈Hi⌉₊)` (selected from the sample scale alone)
contains the true weight, has `0 < r`, `k + r ≤ n`, and width
`(r:ℝ) < 2δn + 2`. -/
theorem pair_window79 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ)) :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧
      Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (delta79 n ε * (n : ℝ)) + 2 := by
  obtain ⟨hlo, hhi⟩ := Mint78.weight_in_window78 n hn x ε σ h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hHi0 : (0 : ℝ) ≤ ((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) := by
    positivity
  have hkle : (Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) ≤
      (Mint43.weight x : ℝ) := by
    by_cases hLo0 : (0 : ℝ) ≤ ((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)
    · exact (Nat.floor_le hLo0).trans (le_of_lt hlo)
    · have hfl : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl]
      simp only [Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hwRr : (Mint43.weight x : ℝ) < (Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) :=
    (lt_of_lt_of_le hhi (Nat.le_ceil _))
  have hkT : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) <
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) :=
    by exact_mod_cast (lt_of_le_of_lt hkle hwRr)
  refine ⟨Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
    Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
    Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
    ?_, ?_, ?_, ?_⟩
  · omega
  · have hceil_le : Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤ n :=
      Nat.ceil_le.mpr hHi
    omega
  · have hkleN : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        Mint43.weight x := by exact_mod_cast hkle
    have hwRN : Mint43.weight x < Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) := by
      exact_mod_cast hwRr
    have hlt2 : Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) <
        Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
        Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) := by
      omega
    refine ⟨⟨Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
      hlt2⟩, ?_⟩
    show Mint43.weight x = Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) +
      (Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)))
    omega
  · have hceil_lt : (Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) <
        ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one hHi0
    have hfloor : ((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) <
        (Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsub : (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
        (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) =
        2 * (delta79 n ε * (n : ℝ)) := by
      unfold delta79
      ring
    have hR := Nat.cast_sub (R := ℝ) (Nat.le_of_lt hkT)
    linarith [hceil_lt, hfloor, hsub]

/-- DISCHARGED (the degree comparison on the per-pair window):
if the budget covers the integer-rounded width
(`2δn + 2 ≤ D`, as reals), the per-pair window has
`r ≤ D`, hence in particular an interpolator of degree `< r`
is within the sharp budget (via Mint78
`interp_read_positioned78`). -/
theorem pair_window_degree79 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ))
    {D : Nat}
    (hD : 2 * (delta79 n ε * (n : ℝ)) + 2 ≤ (D : ℝ)) :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧ r ≤ D ∧
      Mint78.WindowContains78 x k r := by
  obtain ⟨k, r, hr0, hkr, hcont, hrw⟩ := pair_window79 n hn x ε σ h hHi
  have hrD : (r : ℝ) ≤ (D : ℝ) := le_trans (le_of_lt hrw) hD
  exact ⟨k, r, hr0, hkr, (by exact_mod_cast hrD), hcont⟩

/-! ## The named field: sharp uniform window sizing (refuted) -/

/-- NAMED SUB-FIELD `SharpWindowSizing79 Dfun` (NOT discharged —
refuted below): the window part of Mint78's `ProductCoin78`,
isolated — per-*coin* positioned windows `(kOf, rOf)` with sharp
sizing `0 < rOf ≤ Dfun n ε`, `kOf + rOf ≤ n`, containing the true
weight for *every* `x` on two-sided-good coins. -/
def SharpWindowSizing79 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      (∀ (x : Fin n → Bool) (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
        Mint78.WindowContains78 x (kOf r) (rOf r))

/-- The top weight: the all-true input has weight `n`. -/
theorem weight_all_true79 {n : Nat} :
    Mint43.weight ((fun _ => true) : Fin n → Bool) = n := by
  simp [Mint43.weight]

/-- DISCHARGED (no window with `k + r ≤ n` contains weight `n`):
the `w = n` boundary cannot be positioned under Mint46's
`k + r ≤ n` side condition. -/
theorem no_window_top79 {n k r : Nat} (hkr : k + r ≤ n) :
    ¬ Mint78.WindowContains78 ((fun _ => true) : Fin n → Bool) k r := by
  rintro ⟨i, hi⟩
  rw [weight_all_true79] at hi
  have := i.isLt
  omega

/-- DISCHARGED (a canonical coin is good); Mint78's band
`ε/2 < 1` leaves at least one two-sided-good coin. -/
theorem good_coin_exists79 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ r : Fin (n ^ (Mint57.ceilDiv10 n)),
      ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) := by
  classical
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hband := Mint78.canonical_band78 n hn x ε hε0 hε4
  have hF : (Finset.univ : Finset (Fin (n ^ (Mint57.ceilDiv10 n)))).filter
      (fun r => Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r)) =
      Finset.univ := by
    ext r
    simp [hcon r]
  rw [hF] at hband
  have htot : (0 : ℝ) < ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) := by
    have hpos : 0 < n ^ (Mint57.ceilDiv10 n) :=
      pow_pos (show 0 < n by omega) _
    exact_mod_cast hpos
  have hcard : (Finset.univ : Finset (Fin (n ^ (Mint57.ceilDiv10 n)))).card =
      n ^ (Mint57.ceilDiv10 n) := by
    simp
  rw [hcard] at hband
  have hone : (((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) = 1 := by
    exact div_self (ne_of_gt htot)
  rw [hone] at hband
  linarith [hband, hε4]

/-- REFUTED: the uniform per-coin sharp sizing is unsatisfiable
for every `Dfun` — the all-true input forces `kOf + rOf ≥ n + 1`
on the good coin, contradicting `kOf + rOf ≤ n`. -/
theorem sizing_refuted79 (Dfun : Nat → ℝ → Nat) :
    ¬ SharpWindowSizing79 Dfun := by
  intro hS
  obtain ⟨kOf, rOf, _hr0, hkr, _hD, hcont⟩ :=
    hS 10 (1 / 8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r0, hgood⟩ := good_coin_exists79 10 (by norm_num)
    ((fun _ => true) : Fin 10 → Bool) (1 / 8 : ℝ) (by norm_num) (by norm_num)
  exact no_window_top79 (hkr r0) (hcont _ r0 hgood)

/-- REFUTED: consequently `ProductCoin78` is uninhabited for
every `Dfun`: at `n = 10`, `ε = 1/8` the canonical coin space
has `10` coins, so the band `≤ 1/16` and subfamily `≤ 1/64`
fractions both force zero bad coins — some coin is good *and*
in `Bset`, and its window must contain weight `10`,
contradicting `kOf + rOf ≤ 10`. -/
theorem productCoin78_refuted79 (Dfun : Nat → ℝ → Nat) :
    ¬ Mint78.ProductCoin78 Dfun := by
  classical
  intro hP
  obtain ⟨_A, _B, _G, kOf, rOf, _hr0, hkr, _hD, _hAd, _hBd, _hGd, _hPd, hper⟩ :=
    hP 10 (1 / 8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Bset, _hBdec, hBfrac, hwin, _hband, _hread⟩ :=
    hper 0 (by norm_num) ((fun _ => true) : Fin 10 → Bool)
  have hband := Mint78.canonical_band78 10 (by norm_num)
    ((fun _ => true) : Fin 10 → Bool) (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hs1 : Mint57.ceilDiv10 10 = 1 := by rfl
  have hT : (10 ^ Mint57.ceilDiv10 10) = 10 := by rw [hs1]; norm_num
  have hTr : ((10 ^ Mint57.ceilDiv10 10 : Nat) : ℝ) = 10 := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < ((10 ^ Mint57.ceilDiv10 10 : Nat) : ℝ) := by positivity
  have hnBfrac : (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ)) ≤
      (1 / 8 : ℝ) / 8 * 10 := by
    have h := (div_le_iff₀ hTpos).mp hBfrac
    linarith [hTr]
  have hbadR : (((Finset.univ.filter
      (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
        (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r))).card : ℝ)) ≤
      ((1 / 8 : ℝ) / 2) * 10 := by
    have h := (div_le_iff₀ hTpos).mp hband
    linarith [hTr]
  have hbadCard : (Finset.univ.filter
      (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
        (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r))).card = 0 := by
    have hlt : (((Finset.univ.filter
        (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
          (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r))).card : ℝ)) < 1 := by
      linarith [hbadR]
    have hltN : (Finset.univ.filter
        (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
          (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r))).card < 1 := by
      exact_mod_cast hlt
    omega
  have hBCard : (Finset.univ.filter (fun r => ¬Bset r)).card = 0 := by
    have hlt : (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ)) < 1 := by
      linarith [hnBfrac]
    have hltN : (Finset.univ.filter (fun r => ¬Bset r)).card < 1 := by
      exact_mod_cast hlt
    omega
  have hpos : 0 < 10 ^ Mint57.ceilDiv10 10 := pow_pos (by norm_num) _
  set r0 : Fin (10 ^ Mint57.ceilDiv10 10) := ⟨0, hpos⟩
  have hgood : ¬Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
      (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r0) := by
    by_contra hb
    have hmem : r0 ∈ Finset.univ.filter
        (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
          (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hb⟩
    have hpos2 : 0 < (Finset.univ.filter
        (fun r => Mint75.BandBad75 10 ((fun _ => true) : Fin 10 → Bool)
          (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r))).card :=
      Finset.card_pos.mpr ⟨r0, hmem⟩
    omega
  have hBset : Bset r0 := by
    by_contra hnb
    have hmem : r0 ∈ Finset.univ.filter (fun r => ¬Bset r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hnb⟩
    have hpos2 : 0 < (Finset.univ.filter (fun r => ¬Bset r)).card :=
      Finset.card_pos.mpr ⟨r0, hmem⟩
    omega
  exact no_window_top79 (hkr r0) (hwin r0 hgood hBset)

/-! ## Discharged reductions (Mint78 by application) -/

/-- DISCHARGED (reduction, retained for the record):
`SharpWindowSizing79` + Mint77's `ProductCoin77` assemble
Mint78's `ProductCoin78` — the windows from the sizing field,
the gates, degree bounds, bad fractions and selector/interpolator
clauses from `ProductCoin77`. -/
theorem productCoin78_of_sizing {Dfun : Nat → ℝ → Nat}
    (hS : SharpWindowSizing79 Dfun) (hP : Mint77.ProductCoin77 Dfun) :
    Mint78.ProductCoin78 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨kOf, rOf, hr0, hkr, hD, hcont⟩ := hS n ε hn hε0 hε4
  obtain ⟨A, B, G, hAd, hBd, hGd, hPd, hper⟩ := hP n ε hn hε0 hε4
  refine ⟨A, B, G, kOf, rOf, hr0, hkr, hD, hAd, hBd, hGd, hPd, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hband, hread⟩ := hper j hj x
  exact ⟨Bset, hBdec, hBfrac, fun r hg _ => hcont x r hg, hband, hread⟩

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin77 →
ProductCoin76` (Mint78 by application). -/
theorem productCoin77_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint77.ProductCoin77 Dfun :=
  Mint78.productCoin77_of_productCoin78 hP

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin76`
(Mint78 by application). -/
theorem productCoin76_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint78.productCoin76_of_productCoin78 hP

/-- DISCHARGED (reduction): `ProductCoin78 → OneStep72`
(Mint78 by application). -/
theorem onestep72_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint72.OneStep72 Dfun :=
  Mint78.onestep72_of_productCoin78 hP

/-- DISCHARGED (reduction): `ProductCoin78 →` Mint54 chain, by
application (Mint78 `construction78_of_parts` etc.).  Recorded
as implications — the antecedent is refuted above, so no
endpoint claim is made. -/
theorem construction79_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : Mint78.ProductCoin78 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint78.construction78_of_parts hC hrec hbase hbasefam hprod

/-- DISCHARGED (reduction, by application): sharp form
(Mint78 `sharp78_of_productCoin78`). -/
theorem sharp79_of_productCoin78 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : Mint78.ProductCoin78 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint78.sharp78_of_productCoin78 hC hrec hbase hbasefam hprod

/-- Verdict record for Mint79 (content-carrying): the sharp
width budget, the conditional per-pair sizing, the refutation
boundary (no window with `k + r ≤ n` contains weight `n`), and
the three discharged chain reductions hold independently of the
named field. -/
theorem mint79_verdict :
    (∀ (n : Nat), 10 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      2 * (delta79 n ε * (n : ℝ)) ≤
        7 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ¬ SharpWindowSizing79 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ¬ Mint78.ProductCoin78 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun →
      Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun →
      Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun →
      Mint72.OneStep72 Dfun) :=
  ⟨fun _n hn _ε h0 h4 => width_budget79 hn h0 h4,
   fun _ => sizing_refuted79 _,
   fun _ => productCoin78_refuted79 _,
   fun _ h => productCoin77_of_productCoin78 h,
   fun _ h => productCoin76_of_productCoin78 h,
   fun _ h => onestep72_of_productCoin78 h⟩

#print axioms delta_mul_n79
#print axioms width_budget79
#print axioms pair_window79
#print axioms pair_window_degree79
#print axioms weight_all_true79
#print axioms no_window_top79
#print axioms good_coin_exists79
#print axioms sizing_refuted79
#print axioms productCoin78_refuted79
#print axioms productCoin78_of_sizing
#print axioms productCoin77_of_productCoin78
#print axioms productCoin76_of_productCoin78
#print axioms onestep72_of_productCoin78
#print axioms construction79_of_parts
#print axioms sharp79_of_productCoin78
#print axioms mint79_verdict

end Mint79

end FrontierB3bMint
