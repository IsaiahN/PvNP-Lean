/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_80
  (`ProductCoin78` REPAIR attempt — the `w = n` boundary /
  `k + r ≤ n + 1` correction):

  Mint79 REFUTED `ProductCoin78` / `SharpWindowSizing79` as stated:
  on the all-true input (`weight = n`) Mint78's band leaves a good
  coin but no window with `k + r ≤ n` contains weight `n`.  Mint79
  named the repair: `k + r ≤ n + 1` (or excluding the weight-`n`
  input) with coin/x-dependent positioning.  This mint attempts
  BOTH named repairs and finds a uniformity resonance — each
  repair buys closure at one side and breaks at another:

  * REPAIR 1 — `k + r ≤ n + 1` (`SharpWindowSizing80`):
    (a) the `w = n` single-input obstruction IS removed: the
    window `(n, 1)` satisfies `n + 1 ≤ n + 1` and contains
    weight `n` (`top_window_admits80`).  But (i) the window
    `(n, 1)` lies outside every interpolator interface in the
    chain — Mint63 `interp_thr63`, Mint76 `interp_read76`,
    Mint78 `interp_read_positioned78` all carry the side
    condition `k + r ≤ n`, so the composed gate's
    `thrBit`-reading does NOT transport to the `n + 1` window
    (`top_window_outside_interp80`; the extension is the named
    field `InterpTop80`); and (ii) the couple bound below
    forces `rOf = n + 1` on a coin good for both weight `0`
    and weight `n`, so `Dfun n ε ≥ n + 1`, contradicting the
    sharp budget `Dfun n ε ≤ 200C·√(n·(L+30))` for large `n`
    (`sizing80_refuted_of_budget80`).
  * REPAIR 2 — excluding the top (`ExcludingTop80`):
    sizing only for `weight < n` (`k + r ≤ n` kept), with the
    `w = n` path delegated to an x-dependent degree-budgeted
    selector `TopSelector80` (named field, NOT discharged).
    But the couple `(weight 0, weight n − 1)` — both included —
    forces `rOf ≥ n` on a coin good for both, again
    contradicting the sharp budget
    (`excludingTop80_refuted_of_budget80`).
  * THE COUPLE BOUND (discharged): Mint78's canonical band
    `ε/2` per input leaves, by the union bound, a coin good
    for TWO prescribed inputs at once (`good_coin_couple80`).
    Two inputs at opposite ends of the weight axis pin the
    window: containing `0` forces `k = 0`; containing `n`
    (resp. `n − 1`) then forces `r ≥ n + 1` (resp. `r ≥ n`).
    Uniform per-coin windows cannot be sharp on both sides.
  * THE CORRECTED STATEMENT (discharged): positioning must be
    PER-PAIR `(x, σ)`, not per-coin: the window
    `[⌊Lo⌋₊, ⌈Hi⌉₊)` read off the sampled weight contains the
    true weight with `k + r ≤ n` and `(r:ℝ) < 2δn + 2`
    (Mint79 `pair_window79` / `pair_window_degree79`, by
    application — `corrected_window80`).  This is the named
    corrected replacement for the uniform sizing field.
  * Reductions (discharged): `ProductCoin80` (the `n + 1`
    product coin) → `ProductCoin77` → `ProductCoin76` →
    `OneStep72`, the sharp/gamma/assembly/Tilde/CAPP chain by
    application, the Mint57 degree closed form, and the
    Mint78 error accounting `ε/2 + ε/8 ≤ ε`.

  Verdict: REFUTED — both Mint79-named repairs fail as uniform
  sharp statements (uniformity resonance, exact couple bound
  above); the corrected per-pair statement is discharged.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint79
import FrontierB3bMint57
import FrontierB3bMint75

open Filter Classical

namespace FrontierB3bMint

namespace Mint80

/-! ## (a) The `k + r ≤ n + 1` window admits the top input -/

/-- DISCHARGED: the top weight IS admitted by the `n + 1`
window `(n, 1)` — Mint79's single-input obstruction is removed
by the `+1`. -/
theorem top_window_admits80 {n : Nat} :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n + 1 ∧
      Mint78.WindowContains78 ((fun _ => true) : Fin n → Bool) k r :=
  ⟨n, 1, by omega, by omega,
    ⟨⟨0, by omega⟩, by rw [Mint79.weight_all_true79]; omega⟩⟩

/-- DISCHARGED: the trivial window `(0, n + 1)` contains every
weight (Mint78 `window_all78`) and saturates `k + r = n + 1`. -/
theorem window_all_top80 {n : Nat} (x : Fin n → Bool) :
    Mint78.WindowContains78 x 0 (n + 1) :=
  Mint78.window_all78 x

/-- DISCHARGED: the admitting top window `(n, 1)` lies outside
the interpolator interface — `n + 1 ≤ n` is false, so Mint63 /
Mint76 / Mint78 interpolation (all with side condition
`k + r ≤ n`) does not apply to it. -/
theorem top_window_outside_interp80 {n : Nat} : ¬ (n + 1 ≤ n) := by omega

/-- NAMED SUB-FIELD `InterpTop80` (NOT discharged): an
interpolator engine extended to windows with `k + r ≤ n + 1`
(degree `< r`, reading `thrBit` on the window).  Mint63's
`interp_thr63` and Mint78's `interp_read_positioned78` both
require `k + r ≤ n`; extending them across the top window is
the external sub-theorem Repair 1 needs for its composed
gate. -/
def InterpTop80 : Prop :=
  ∀ {n r k j : Nat}, 0 < r → k + r ≤ n + 1 → ∀ (x : Fin n → Bool),
    Mint78.WindowContains78 x k r →
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x

/-! ## The couple: a coin good for two prescribed inputs -/

/-- DISCHARGED (the couple bound, step 1): Mint78's canonical
band `ε/2` per input plus the union bound leave a coin good
for two prescribed inputs simultaneously. -/
theorem good_coin_couple80 {n : Nat} (hn : 10 ≤ n)
    (x y : Fin n → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ r : Fin (n ^ (Mint57.ceilDiv10 n)),
      ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) ∧
      ¬Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r) := by
  classical
  by_contra hcon
  have hcon' : ∀ r : Fin (n ^ (Mint57.ceilDiv10 n)),
      ¬(¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) ∧
        ¬Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r)) :=
    fun r hr => hcon ⟨r, hr⟩
  have hRr : 0 < n ^ (Mint57.ceilDiv10 n) := pow_pos (by omega) _
  have hRrR : (0 : ℝ) < ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) := by
    exact_mod_cast hRr
  have hUB := Mint78.union_bound78 hRr
    (fun r => ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (fun r => ¬Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r))
  have hbx := Mint78.canonical_band78 n hn x ε hε0 hε4
  have hby := Mint78.canonical_band78 n hn y ε hε0 hε4
  have hf1 : (Finset.univ.filter
      (fun r => ¬¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))) =
      Finset.univ.filter
        (fun r => Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact of_not_not h
    · intro h hn
      exact hn h
  have hf2 : (Finset.univ.filter
      (fun r => ¬¬Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r))) =
      Finset.univ.filter
        (fun r => Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact of_not_not h
    · intro h hn
      exact hn h
  rw [hf1] at hUB
  rw [hf2] at hUB
  have hfall : (Finset.univ.filter
      (fun r => ¬(¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) ∧
        ¬Mint75.BandBad75 n y ε (Mint77.canonicalOf77 n r)))) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      intro h
      exact hcon' r h
  rw [hfall] at hUB
  have hcard : (Finset.univ : Finset (Fin (n ^ (Mint57.ceilDiv10 n)))).card =
      n ^ (Mint57.ceilDiv10 n) := by simp
  rw [hcard] at hUB
  have hone : (((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) = 1 :=
    div_self (ne_of_gt hRrR)
  rw [hone] at hUB
  linarith [hUB, hbx, hby, hε4]

/-- The all-false input has weight `0`. -/
theorem weight_all_false80 {n : Nat} :
    Mint43.weight ((fun _ => false) : Fin n → Bool) = 0 := by
  simp [Mint43.weight]

/-- The almost-all-true input: all coordinates true except the
last one. -/
def almostAllTrue80 (n : Nat) : Fin n → Bool :=
  fun i => decide (i.val ≠ n - 1)

/-- DISCHARGED: a single-true input has weight `1`. -/
theorem weight_single80 {n : Nat} (hn : 1 ≤ n) :
    Mint43.weight (fun i : Fin n => decide (i.val = n - 1)) = 1 := by
  unfold Mint43.weight
  have hsum : (∑ i : Fin n, (if decide (i.val = n - 1) then 1 else 0)) =
      (∑ i : Fin n, (if i.val = n - 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = n - 1 <;> simp [hi]
  rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = n - 1 then 1 else 0) n]
  refine Finset.sum_eq_single (n - 1) ?_ ?_ |>.trans ?_
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp

/-- DISCHARGED: the almost-all-true input has weight `n − 1`. -/
theorem weight_almost80 {n : Nat} (hn : 1 ≤ n) :
    Mint43.weight (almostAllTrue80 n) = n - 1 := by
  have hcomp := Mint75.weight_compl_add75 (almostAllTrue80 n)
  have hcompl : Mint75.complOf75 (almostAllTrue80 n) =
      (fun i : Fin n => decide (i.val = n - 1)) := by
    funext i
    unfold Mint75.complOf75 almostAllTrue80
    by_cases hi : i.val = n - 1 <;> simp [hi]
  rw [hcompl, weight_single80 hn] at hcomp
  omega

/-! ## (b) The two repair statements, exact forms -/

/-- REPAIR 1, exact form `SharpWindowSizing80 Dfun`: Mint79's
uniform per-coin sizing with the boundary relaxed to
`kOf + rOf ≤ n + 1`. -/
def SharpWindowSizing80 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n + 1) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      (∀ (x : Fin n → Bool) (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
        Mint78.WindowContains78 x (kOf r) (rOf r))

/-- REPAIR 2, sizing part `SharpWindowExcludingTop80 Dfun`:
Mint79's uniform per-coin sizing with `k + r ≤ n` kept, but
containment required only for `weight x < n` — the all-true
input is excluded from the window obligation. -/
def SharpWindowExcludingTop80 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      (∀ (x : Fin n → Bool) (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
        Mint43.weight x < n →
        Mint78.WindowContains78 x (kOf r) (rOf r))

/-- NAMED SUB-FIELD `TopSelector80 Dfun` (NOT discharged): the
x-dependent selector handling the excluded `w = n` path — a
degree-budgeted gate family reading `thrBit` on every
weight-`n` input, on two-sided-good coins. -/
def TopSelector80 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (H : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (H r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool), Mint43.weight x = n →
        ∀ r : Fin (n ^ (Mint57.ceilDiv10 n)),
          ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
          (H r j).eval (oneHotVec x) = Mint43.thrBit j x

/-- REPAIR 2, exact form `ExcludingTop80 Dfun`: the
top-excluded sizing together with the named top selector. -/
def ExcludingTop80 (Dfun : Nat → ℝ → Nat) : Prop :=
  SharpWindowExcludingTop80 Dfun ∧ TopSelector80 Dfun

/-- The repaired product coin `ProductCoin80 Dfun` (Repair 1
assembled): Mint78's `ProductCoin78` with `kOf + rOf ≤ n + 1`. -/
def ProductCoin80 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (A B G : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧
      (∀ r, kOf r + rOf r ≤ n + 1) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
          (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
            ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            Mint78.WindowContains78 x (kOf r) (rOf r)) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## The couple bound against both repairs (discharged) -/

/-- DISCHARGED (the exact couple bound, Repair 1): under
`SharpWindowSizing80`, containing weight `0` forces `kOf = 0`
on the couple coin and containing weight `n` forces
`rOf ≥ n + 1`; hence `Dfun n ε ≥ n + 1`. -/
theorem sizing80_lower {Dfun : Nat → ℝ → Nat}
    (hS : SharpWindowSizing80 Dfun) (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    n + 1 ≤ Dfun n ε := by
  obtain ⟨kOf, rOf, _hr0, _hkr, hD, hcont⟩ := hS n ε hn hε0 hε4
  obtain ⟨r0, hg0, hgn⟩ := good_coin_couple80 hn
    ((fun _ => false) : Fin n → Bool) ((fun _ => true) : Fin n → Bool) hε0 hε4
  obtain ⟨i0, hi0⟩ := hcont _ r0 hg0
  obtain ⟨in_, hin⟩ := hcont _ r0 hgn
  rw [weight_all_false80] at hi0
  rw [Mint79.weight_all_true79] at hin
  have hlt : in_.val < rOf r0 := in_.isLt
  have h1 : n + 1 ≤ rOf r0 := by omega
  exact le_trans h1 (hD r0)

/-- DISCHARGED (the exact couple bound, Repair 2): under
`SharpWindowExcludingTop80`, containing weight `0` forces
`kOf = 0` and containing weight `n − 1` (included) forces
`rOf ≥ n`; hence `Dfun n ε ≥ n`. -/
theorem excludingTop80_lower {Dfun : Nat → ℝ → Nat}
    (hS : SharpWindowExcludingTop80 Dfun) (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    n ≤ Dfun n ε := by
  obtain ⟨kOf, rOf, _hr0, _hkr, hD, hcont⟩ := hS n ε hn hε0 hε4
  have hn1 : 1 ≤ n := by omega
  obtain ⟨r0, hg0, hg1⟩ := good_coin_couple80 hn
    ((fun _ => false) : Fin n → Bool) (almostAllTrue80 n) hε0 hε4
  obtain ⟨i0, hi0⟩ := hcont _ r0 hg0 (by
    rw [weight_all_false80]; omega)
  obtain ⟨i1, hi1⟩ := hcont _ r0 hg1 (by
    rw [weight_almost80 hn1]; omega)
  rw [weight_all_false80] at hi0
  rw [weight_almost80 hn1] at hi1
  have hlt : i1.val < rOf r0 := i1.isLt
  have h1 : n ≤ rOf r0 := by omega
  exact le_trans h1 (hD r0)

/-! ## (c) Degree / error accounting -/

/-- The sharp degree budget (Mint57's recurrence + base bounds). -/
def SharpBudget80 (Dfun : Nat → ℝ → Nat) (C : ℝ) : Prop :=
  0 < C ∧
  (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
      C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
  (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))

/-- DISCHARGED (degree accounting): under the sharp budget,
Mint57's closed form bounds `Dfun n ε ≤ 200C·√(n·(L+30))`
(Mint57 `degree_closed_form57`, by application). -/
theorem degree_accounting80 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : SharpBudget80 Dfun C) (n : Nat) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint57.degree_closed_form57 Dfun C hB.1 hB.2.1 hB.2.2 n ε hε0 hε4

/-- DISCHARGED (error accounting): band `ε/2` + subfamily
`ε/8` folds to `5ε/8 ≤ ε` (Mint78 `band_error78`, by
application) — unchanged by either repair, since no repair
alters the bad-coin fractions. -/
theorem error_accounting80 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint78.band_error78 hε0 hε4

/-- DISCHARGED (composed-gate degree accounting): the composed
gate has degree `≤ 2D + r` (Mint78 by application); with the
couple-forced `r ≥ n`, the interpolator allowance alone
exceeds the sharp `200C·√(n·(L+30))` budget for large `n`. -/
theorem composed_degree_accounting80 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) :=
  Mint78.composed_degree78 hA hB hG

/-- A large-enough square beats the sharp budget: for
`n = K²` with `K > 1400C`, `200C·√(n·(ln 8 + 30)) < n`. -/
theorem budget_beaten80 {C : ℝ} (hC : 0 < C) :
    ∃ n : Nat, 10 ≤ n ∧
      (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / (1 / 8 : ℝ)) + 30)) <
        (n : ℝ) := by
  set K : Nat := Nat.ceil (1400 * C) + 10 with hKdef
  have hceil : 1400 * C ≤ (Nat.ceil (1400 * C) : ℝ) := Nat.le_ceil _
  have hKgt : 1400 * C < (K : ℝ) := by
    have hKcast : (K : ℝ) = (Nat.ceil (1400 * C) : ℝ) + 10 := by
      simp [hKdef]
    linarith [hceil]
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith [hKgt, hC]
  refine ⟨K * K, ?_, ?_⟩
  · have hK10 : 10 ≤ K := by simp [hKdef]
    nlinarith [hK10]
  · have hnR : ((K * K : Nat) : ℝ) = (K : ℝ) * (K : ℝ) := by push_cast; ring
    have hlog : Real.log (1 / (1 / 8 : ℝ)) ≤ 7 := by
      have h8 : (1 : ℝ) / (1 / 8 : ℝ) = 8 := by norm_num
      rw [h8]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      linarith
    have harg : ((K * K : Nat) : ℝ) * (Real.log (1 / (1 / 8 : ℝ)) + 30) ≤
        ((K * K : Nat) : ℝ) * 49 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [hlog]
    have hsqrt : Real.sqrt (((K * K : Nat) : ℝ) *
        (Real.log (1 / (1 / 8 : ℝ)) + 30)) ≤ 7 * (K : ℝ) := by
      have h1 : Real.sqrt (((K * K : Nat) : ℝ) *
          (Real.log (1 / (1 / 8 : ℝ)) + 30)) ≤
          Real.sqrt (((K * K : Nat) : ℝ) * 49) := Real.sqrt_le_sqrt harg
      have h2 : ((K * K : Nat) : ℝ) * 49 = (7 * (K : ℝ)) ^ 2 := by
        rw [hnR]; ring
      rw [h2, Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hmul : 200 * C * (7 * (K : ℝ)) < (K : ℝ) * (K : ℝ) := by
      have h := mul_lt_mul_of_pos_right hKgt hKpos
      have h' : (1400 : ℝ) * C * (K : ℝ) = 200 * C * (7 * (K : ℝ)) := by ring
      linarith [h, h']
    have hnn : (0 : ℝ) ≤ 200 * C := by positivity
    calc (200 * C) * Real.sqrt (((K * K : Nat) : ℝ) *
          (Real.log (1 / (1 / 8 : ℝ)) + 30))
        ≤ (200 * C) * (7 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt hnn
      _ < (K : ℝ) * (K : ℝ) := hmul
      _ = ((K * K : Nat) : ℝ) := hnR.symm

/-- REFUTED (Repair 1, under the sharp budget): `SharpWindowSizing80`
combined with the Mint57 budget is contradictory — the couple
bound gives `n + 1 ≤ Dfun n (1/8)` while the closed form gives
`Dfun n (1/8) < n` at the large square from `budget_beaten80`. -/
theorem sizing80_refuted_of_budget80 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : SharpBudget80 Dfun C) : ¬ SharpWindowSizing80 Dfun := by
  intro hS
  obtain ⟨n, hn, hbeat⟩ := budget_beaten80 hB.1
  have hlow := sizing80_lower hS n (1 / 8 : ℝ) hn (by norm_num) (by norm_num)
  have hup := degree_accounting80 hB n (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hlowR : ((n : ℝ) + 1) ≤ (Dfun n (1 / 8 : ℝ) : ℝ) := by
    exact_mod_cast hlow
  linarith [hlowR, hup, hbeat]

/-- REFUTED (Repair 2, under the sharp budget): `ExcludingTop80`
is contradictory already in its sizing part — the couple bound
gives `n ≤ Dfun n (1/8)` against the same budget. -/
theorem excludingTop80_refuted_of_budget80 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : SharpBudget80 Dfun C) : ¬ ExcludingTop80 Dfun := by
  intro hE
  obtain ⟨n, hn, hbeat⟩ := budget_beaten80 hB.1
  have hlow := excludingTop80_lower hE.1 n (1 / 8 : ℝ) hn (by norm_num) (by norm_num)
  have hup := degree_accounting80 hB n (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hlowR : (n : ℝ) ≤ (Dfun n (1 / 8 : ℝ) : ℝ) := by exact_mod_cast hlow
  linarith [hlowR, hup, hbeat]

/-- DISCHARGED (the four-predicate couple bound for the
assembled coin): at `n, ε`, `ProductCoin80` yields a coin that
is simultaneously good for the all-false and all-true inputs
and in both per-input `Bset`s.  The four bad fractions
(`ε/2 + ε/8 + ε/2 + ε/8 = 5ε/4 < 1`) cannot cover the coin
space, by Mint78's union bound applied twice. -/
theorem productCoin80_couple_coin80 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin80 Dfun) (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n + 1) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      ∃ r0 : Fin (n ^ (Mint57.ceilDiv10 n)),
        Mint78.WindowContains78 ((fun _ => false) : Fin n → Bool) (kOf r0) (rOf r0) ∧
        Mint78.WindowContains78 ((fun _ => true) : Fin n → Bool) (kOf r0) (rOf r0) := by
  classical
  obtain ⟨_A, _B, _G, kOf, rOf, hr0, hkr, hD, _hAd, _hBd, _hGd, _hPd, hper⟩ :=
    hP n ε hn hε0 hε4
  obtain ⟨B0, _hdec0, hfrac0, hw0, _hb0, _hr0⟩ := hper 0 (by omega)
    ((fun _ => false) : Fin n → Bool)
  obtain ⟨B1, _hdec1, hfrac1, hw1, _hb1, _hr1⟩ := hper 0 (by omega)
    ((fun _ => true) : Fin n → Bool)
  have hRr : 0 < n ^ (Mint57.ceilDiv10 n) := pow_pos (by omega) _
  have hRrR : (0 : ℝ) < ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) := by
    exact_mod_cast hRr
  -- predicates P (good on false), Q (in B0), R (good on true), S (in B1)
  set P : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop :=
    fun r => ¬Mint75.BandBad75 n ((fun _ => false) : Fin n → Bool) ε
      (Mint77.canonicalOf77 n r) with hPdef
  set Q : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop := fun r => B0 r with hQdef
  set R : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop :=
    fun r => ¬Mint75.BandBad75 n ((fun _ => true) : Fin n → Bool) ε
      (Mint77.canonicalOf77 n r) with hRdef
  set S : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop := fun r => B1 r with hSdef
  have hUB_PQ := Mint78.union_bound78 hRr P Q
  have hUB_RS := Mint78.union_bound78 hRr R S
  have hUB_PQRS := Mint78.union_bound78 hRr (fun r => P r ∧ Q r) (fun r => R r ∧ S r)
  have hbf : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2 := by
    have hf : (Finset.univ.filter (fun r => ¬P r)) =
        Finset.univ.filter
          (fun r => Mint75.BandBad75 n ((fun _ => false) : Fin n → Bool) ε
            (Mint77.canonicalOf77 n r)) := by
      ext r
      simp [hPdef]
    rw [hf]
    exact Mint78.canonical_band78 n hn _ ε hε0 hε4
  have hbt : (((Finset.univ.filter (fun r => ¬R r)).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2 := by
    have hf : (Finset.univ.filter (fun r => ¬R r)) =
        Finset.univ.filter
          (fun r => Mint75.BandBad75 n ((fun _ => true) : Fin n → Bool) ε
            (Mint77.canonicalOf77 n r)) := by
      ext r
      simp [hRdef]
    rw [hf]
    exact Mint78.canonical_band78 n hn _ ε hε0 hε4
  have hQB : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8 := hfrac0
  have hSB : (((Finset.univ.filter (fun r => ¬S r)).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8 := hfrac1
  -- `5ε/4 < 1` at ε < 1/4, so some coin passes all four predicates
  have hex : ∃ r, P r ∧ Q r ∧ R r ∧ S r := by
    by_contra hcon
    have hcon' : ∀ r, ¬(P r ∧ Q r ∧ R r ∧ S r) := fun r hr => hcon ⟨r, hr⟩
    have hfall : (Finset.univ.filter
        (fun r => ¬((P r ∧ Q r) ∧ (R r ∧ S r)))) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        intro h
        exact hcon' r ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
    rw [hfall] at hUB_PQRS
    have hcard : (Finset.univ : Finset (Fin (n ^ (Mint57.ceilDiv10 n)))).card =
        n ^ (Mint57.ceilDiv10 n) := by simp
    rw [hcard] at hUB_PQRS
    have hone : (((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ) /
        ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) = 1 :=
      div_self (ne_of_gt hRrR)
    rw [hone] at hUB_PQRS
    linarith [hUB_PQRS, hUB_PQ, hUB_RS, hbf, hbt, hQB, hSB, hε4]
  obtain ⟨r0, hp, hq, hr, hs⟩ := hex
  exact ⟨kOf, rOf, hr0, hkr, hD, r0, hw0 r0 hp hq, hw1 r0 hr hs⟩

/-- DISCHARGED (the couple bound for the assembled coin):
`ProductCoin80` at `n, ε` forces `n + 1 ≤ Dfun n ε`. -/
theorem productCoin80_lower80 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin80 Dfun) (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    n + 1 ≤ Dfun n ε := by
  obtain ⟨kOf, rOf, _hr0, _hkr, hD, r0, hw0, hw1⟩ :=
    productCoin80_couple_coin80 hP n ε hn hε0 hε4
  obtain ⟨i0, hi0⟩ := hw0
  obtain ⟨in_, hin⟩ := hw1
  rw [weight_all_false80] at hi0
  rw [Mint79.weight_all_true79] at hin
  have hlt : in_.val < rOf r0 := in_.isLt
  have h1 : n + 1 ≤ rOf r0 := by omega
  exact le_trans h1 (hD r0)

/-- REFUTED (the assembled Repair 1 coin, under the sharp
budget): `ProductCoin80` + budget are contradictory, by the
couple bound and Mint57's closed form. -/
theorem productCoin80_refuted_of_budget80 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : SharpBudget80 Dfun C) : ¬ ProductCoin80 Dfun := by
  intro hP
  obtain ⟨n, hn, hbeat⟩ := budget_beaten80 hB.1
  have hlow := productCoin80_lower80 hP n (1 / 8 : ℝ) hn (by norm_num) (by norm_num)
  have hup := degree_accounting80 hB n (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hlowR : ((n : ℝ) + 1) ≤ (Dfun n (1 / 8 : ℝ) : ℝ) := by
    exact_mod_cast hlow
  linarith [hlowR, hup, hbeat]

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `SharpWindowSizing80` + Mint77's
`ProductCoin77` assemble `ProductCoin80` — the windows from
the sizing field (with `n + 1`), the rest from `ProductCoin77`. -/
theorem productCoin80_of_sizing80 {Dfun : Nat → ℝ → Nat}
    (hS : SharpWindowSizing80 Dfun) (hP : Mint77.ProductCoin77 Dfun) :
    ProductCoin80 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨kOf, rOf, hr0, hkr, hD, hcont⟩ := hS n ε hn hε0 hε4
  obtain ⟨A, B, G, hAd, hBd, hGd, hPd, hper⟩ := hP n ε hn hε0 hε4
  refine ⟨A, B, G, kOf, rOf, hr0, hkr, hD, hAd, hBd, hGd, hPd, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hband, hread⟩ := hper j hj x
  exact ⟨Bset, hBdec, hBfrac, fun r hg _ => hcont x r hg, hband, hread⟩

/-- DISCHARGED (reduction): `ProductCoin80 → ProductCoin77`
(forget the explicit windows). -/
theorem productCoin77_of_productCoin80 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin80 Dfun) : Mint77.ProductCoin77 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨A, B, G, _kOf, _rOf, _hr0, _hkr, _hD, hAd, hBd, hGd, hPd, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨A, B, G, hAd, hBd, hGd, hPd, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, _hwin, hband, hread⟩ := hper j hj x
  exact ⟨Bset, hBdec, hBfrac, hband, hread⟩

/-- DISCHARGED (reduction): `ProductCoin80 → ProductCoin76`
(Mint77/Mint78 by application). -/
theorem productCoin76_of_productCoin80 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin80 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint77.productCoin76_of_productCoin77 (productCoin77_of_productCoin80 hP)

/-- DISCHARGED (reduction): `ProductCoin80 → OneStep72`
(Mint77 by application). -/
theorem onestep72_of_productCoin80 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin80 Dfun) : Mint72.OneStep72 Dfun :=
  Mint77.onestep72_of_productCoin77 (productCoin77_of_productCoin80 hP)

/-- DISCHARGED (reduction): sharp form from `ProductCoin80`
(Mint77 by application). -/
theorem sharp80_of_productCoin80 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin80 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint77.sharp77_of_productCoin77 hC hrec hbase hbasefam
    (productCoin77_of_productCoin80 hprod)

/-! ## The corrected statement (per-pair positioning) -/

/-- DISCHARGED (the corrected statement): the window must be
positioned per pair `(x, σ)` from the sampled weight — the
window `[⌊Lo⌋₊, ⌈Hi⌉₊)` contains the true weight with
`k + r ≤ n` and `(r:ℝ) < 2δn + 2` (Mint79 `pair_window79`,
by application).  This replaces the refuted uniform per-coin
sizing; no `n + 1` relaxation and no top exclusion is needed,
because the window moves with `x` via `σ`. -/
theorem corrected_window80 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ)) :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧
      Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 :=
  Mint79.pair_window79 n hn x ε σ h hHi

/-- DISCHARGED (the corrected statement, degree form): under
the sharp budget `2δn + 2 ≤ D`, the per-pair window has
`r ≤ D` (Mint79 `pair_window_degree79`, by application). -/
theorem corrected_window_degree80 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ))
    {D : Nat}
    (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤ (D : ℝ)) :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧ r ≤ D ∧
      Mint78.WindowContains78 x k r :=
  Mint79.pair_window_degree79 n hn x ε σ h hHi hD

/-- Verdict record for Mint80 (content-carrying): the top
admission under `n + 1`, the couple lower bounds for both
repairs and the assembled coin, the three budget refutations,
and the discharged corrected per-pair statement with its
reductions hold independently of the named fields
`InterpTop80` / `TopSelector80`. -/
theorem mint80_verdict :
    (∃ (k r : Nat), 0 < r ∧ k + r ≤ 10 + 1 ∧
      Mint78.WindowContains78 ((fun _ => true) : Fin 10 → Bool) k r) ∧
    (∀ (Dfun : Nat → ℝ → Nat), SharpWindowSizing80 Dfun →
      ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        n + 1 ≤ Dfun n ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat), SharpWindowExcludingTop80 Dfun →
      ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        n ≤ Dfun n ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat) (C : ℝ), SharpBudget80 Dfun C →
      ¬ SharpWindowSizing80 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat) (C : ℝ), SharpBudget80 Dfun C →
      ¬ ExcludingTop80 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat) (C : ℝ), SharpBudget80 Dfun C →
      ¬ ProductCoin80 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin80 Dfun →
      Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin80 Dfun →
      Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin80 Dfun →
      Mint72.OneStep72 Dfun) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), ¬Mint75.BandBad75 n x ε σ →
      ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
        (n : ℝ) →
      ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧
        Mint78.WindowContains78 x k r ∧
        (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) :=
  ⟨top_window_admits80 (n := 10),
   fun _ hS _ _ hn h0 h4 => sizing80_lower hS _ _ hn h0 h4,
   fun _ hS _ _ hn h0 h4 => excludingTop80_lower hS _ _ hn h0 h4,
   fun _ _ hB => sizing80_refuted_of_budget80 hB,
   fun _ _ hB => excludingTop80_refuted_of_budget80 hB,
   fun _ _ hB => productCoin80_refuted_of_budget80 hB,
   fun _ h => productCoin77_of_productCoin80 h,
   fun _ h => productCoin76_of_productCoin80 h,
   fun _ h => onestep72_of_productCoin80 h,
   fun n hn x ε σ h hHi => corrected_window80 n hn x ε σ h hHi⟩

#print axioms top_window_admits80
#print axioms window_all_top80
#print axioms top_window_outside_interp80
#print axioms good_coin_couple80
#print axioms weight_single80
#print axioms weight_almost80
#print axioms sizing80_lower
#print axioms excludingTop80_lower
#print axioms degree_accounting80
#print axioms error_accounting80
#print axioms composed_degree_accounting80
#print axioms budget_beaten80
#print axioms sizing80_refuted_of_budget80
#print axioms excludingTop80_refuted_of_budget80
#print axioms productCoin80_couple_coin80
#print axioms productCoin80_lower80
#print axioms productCoin80_refuted_of_budget80
#print axioms productCoin80_of_sizing80
#print axioms productCoin77_of_productCoin80
#print axioms productCoin76_of_productCoin80
#print axioms onestep72_of_productCoin80
#print axioms sharp80_of_productCoin80
#print axioms corrected_window80
#print axioms corrected_window_degree80
#print axioms mint80_verdict

end Mint80

end FrontierB3bMint
