/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_131
  (`RestrictedGate130` attempt — the per-coin gate existence for
  middle thresholds `1≤j≤n`, `n≥10`, outside the two-level budget;
  the last direct-AW15 analytic residue):

  Mint130 isolated `RestrictedGate130` (≡ `PerCoinGate129` ≡
  `Pointwise126`) and discharged it at `j = 0`, at `j > n`,
  below `n = 10`, and in the explicit two-level budget regime
  `n ≤ dfunBound130 n ε`.  This mint attacks `RestrictedGate130`
  again, strengthens the explicit budget to a three-level bound,
  and re-isolates the exact minimal residue as one named field,
  `RestrictedGate131` (≡ `PerCoinGate130`):

  * THE THREE-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower131` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
    9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉` for `n ≥ 1000`,
    directly from `Mint89.Dfun89_eq_ge` twice plus
    `dfunLower129` at the sub-step `((n/10)/10, (ε/4)/4)`
    (with `(n/10)/10 = n/100`).  Below `n = 1000` the bound is
    Mint130's two-level `dfunBound130` (`dfunLower130`).
    Hence `perCoinGate131_of_budget`: wherever
    `n ≤ dfunBound131 n ε` the full-range gate (degree `≤ n`)
    witnesses the per-coin gate for every coin — a strictly
    stronger checkable sufficient condition than Mint130's
    two-level budget when `n ≥ 1000` (`dfunBound131_ge_130`).
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate131` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound131 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree `≤ Dfun89 n ε`
    reading `thrBit j x` on every window-good `x` for that
    coin (window at `ε/2`).  Proved below
    (`restrictedGate131_iff_perCoinGate131`) to be *exactly*
    `PerCoinGate131`: forward is specialization; backward is
    a case split over the discharged regimes (`j = 0`
    constant gate, `j > n` zero gate, the three-level
    budget regime, and `RestrictedGate131` itself) — so the
    residue is the middle thresholds at large `n`, outside
    the strengthened budget, no more and no less.  The
    monotone bridge `restrictedGate131_of_restrictedGate130`
    records that the three-level regime covers Mint130's.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate131 → PerCoinGate131 → Pointwise131 →
    OneStep131 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate131` (≡ `PerCoinGate130` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint130

namespace FrontierB3bMint

open Filter Classical

namespace Mint131

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint130's `OneStep130`. -/
def OneStep131 : Prop :=
  Mint130.OneStep130

/-- DISCHARGED: `OneStep131` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep131_iff :
    OneStep131 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint130.oneStep130_iff

/-- The pointwise field attempted here: Mint130's `Pointwise130`. -/
def Pointwise131 : Prop :=
  Mint130.Pointwise130

/-- DISCHARGED: `Pointwise131` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise131_iff :
    Pointwise131 ↔ Mint112.PointwiseOnWindow112 :=
  Mint130.pointwise130_iff

/-- The per-coin field attempted here: Mint130's `PerCoinGate130`. -/
def PerCoinGate131 : Prop :=
  Mint130.PerCoinGate130

/-- DISCHARGED: `PerCoinGate131` is definitionally
Mint130's `PerCoinGate130`. -/
theorem perCoinGate131_iff :
    PerCoinGate131 ↔ Mint130.PerCoinGate130 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate131` is Mint130's `PerCoinGate130`. -/
theorem perCoinGate131_eq_130 :
    PerCoinGate131 = Mint130.PerCoinGate130 :=
  rfl

/-! ## The three-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The three-level explicit lower bound on `Dfun89`: for
`n ≥ 1000`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉`; otherwise
Mint130's two-level `dfunBound130 n ε`.  The `3·`/`9·`
factors are `Dfun89`'s own recurrence coefficients, so this
is the best explicit bound obtained by unrolling two steps. -/
noncomputable def dfunBound131 (n : Nat) (ε : ℝ) : Nat :=
  if 1000 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30))) +
      9 * Nat.ceil (Real.sqrt (((n / 100 : Nat) : ℝ) * (Real.log (1 / ((ε / 4) / 4)) + 30)))
  else
    Mint130.dfunBound130 n ε

/-- DISCHARGED, NEW in this mint (three-level lower bound on
`Dfun89`): `dfunBound131 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 1000` both unrolling steps apply:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√…⌉` and
`Dfun89 (n/10) (ε/4) = 3·Dfun89 ((n/10)/10) ((ε/4)/4) +
⌈√((n/10)·(ln(1/(ε/4))+30))⌉`, with
`Dfun89 ((n/10)/10) ((ε/4)/4) ≥
⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉` (`dfunLower129` at
`((n/10)/10, (ε/4)/4)`, using `(n/10)/10 = n/100`);
below `1000` this is `dfunLower130` directly. -/
theorem dfunLower131 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound131 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h1000 : 1000 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h10sub2 : 10 ≤ (n / 10) / 10 := by omega
    have hdiv : (n / 10) / 10 = n / 100 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint89.Dfun89_eq_ge (n / 10) (ε / 4) h10sub
    have h3 := Mint129.dfunLower129 ((n / 10) / 10) ((ε / 4) / 4) h10sub2
    rw [hdiv] at h2 h3
    unfold dfunBound131
    split_ifs
    · omega
  · unfold dfunBound131
    split_ifs
    exact Mint130.dfunLower130 n ε hn

/-- DISCHARGED (the three-level bound dominates Mint130's
two-level bound): `dfunBound131 n ε ≥ dfunBound130 n ε` for
every `(n, ε)` — the extra `9·⌈√(…)⌉` summand is
nonnegative, strict improvement for `n ≥ 1000`. -/
theorem dfunBound131_ge_130 (n : Nat) (ε : ℝ) :
    Mint130.dfunBound130 n ε ≤ dfunBound131 n ε := by
  unfold dfunBound131 Mint130.dfunBound130
  split_ifs <;> omega

/-- DISCHARGED (the three-level bound dominates Mint129's
single-level `√` bound): `dfunBound131 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound131_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound131 n ε :=
  le_trans (Mint130.dfunBound130_ge_sqrt n ε) (dfunBound131_ge_130 n ε)

/-- DISCHARGED, NEW in this mint (the three-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound131 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound131 n ε ≤ Dfun89 n ε`
(`dfunLower131`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint130's two-level budget when `n ≥ 1000`. -/
theorem perCoinGate131_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound131 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint130.fullRangeGate130 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower131 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the three-level budget gives Mint130's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem budget131_le_Dfun (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound131 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower131 n ε hn)

/-- DISCHARGED, NEW in this mint (the three-level budget
recovers Mint130's two-level budget regime): wherever
`n ≤ dfunBound130 n ε`, the per-coin gate exists for
every coin — by `dfunBound131_ge_130` and
`perCoinGate131_of_budget`. -/
theorem perCoinGate131_of_budget130 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint130.dfunBound130 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate131_of_budget n hn ε (le_trans hD (dfunBound131_ge_130 n ε))

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the three-level bound since it dominates it). -/
theorem perCoinGate131_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate131_of_budget n hn ε (le_trans hD (dfunBound131_ge_sqrt n ε))

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate131` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
three-level budget (`dfunBound131 n ε < n`).  Shown below
to be exactly `PerCoinGate131`. -/
def RestrictedGate131 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound131 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (monotone bridge): Mint130's narrowed field
implies this mint's — the three-level outside-budget
hypothesis `dfunBound131 n ε < n` entails
`dfunBound130 n ε < n` (`dfunBound131_ge_130`), so
Mint130's field applies.  The three-level regime is a
strictly wider discharged region. -/
theorem restrictedGate131_of_restrictedGate130
    (h : Mint130.RestrictedGate130) :
    RestrictedGate131 := by
  intro n ε hn hε0 hε4 hB r j hj1 hjn
  apply h n ε hn hε0 hε4 _ r j hj1 hjn
  linarith [dfunBound131_ge_130 n ε]

/-- DISCHARGED (forward): `PerCoinGate131` implies the
restricted field — specialization. -/
theorem restrictedGate131_of_perCoinGate131 (h : PerCoinGate131) :
    RestrictedGate131 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint130's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound131 n ε` (three-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound131 n ε < n`
(the restricted field itself). -/
theorem perCoinGate131_of_restrictedGate131 (h : RestrictedGate131) :
    PerCoinGate131 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint130.perCoinGate_at_zero130 n r ε
  · by_cases hjn : n < j
    · exact Mint130.perCoinGate_at_gt130 hjn r ε
    · by_cases hB : n ≤ dfunBound131 n ε
      · exact perCoinGate131_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate131` is `PerCoinGate131`, no more and
no less. -/
theorem restrictedGate131_iff_perCoinGate131 :
    RestrictedGate131 ↔ PerCoinGate131 :=
  ⟨perCoinGate131_of_restrictedGate131,
   restrictedGate131_of_perCoinGate131⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint130's exact equivalence by application. -/
theorem pointwise131_iff_perCoinGate131 :
    Pointwise131 ↔ PerCoinGate131 :=
  Mint130.pointwise130_iff_perCoinGate130

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint130 by application. -/
theorem perCoinGate131_of_pointwise131 (h : Pointwise131) :
    PerCoinGate131 :=
  Mint130.perCoinGate130_of_pointwise130 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint130 by application. -/
theorem pointwise131_of_perCoinGate131 (h : PerCoinGate131) :
    Pointwise131 :=
  Mint130.pointwise130_of_perCoinGate130 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise131_of_restrictedGate131 (h : RestrictedGate131) :
    Pointwise131 :=
  pointwise131_of_perCoinGate131 (perCoinGate131_of_restrictedGate131 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED, NEW in Mint129 (the `j = 0` constant gate):
`thrBit 0 x = 1` on every `x`, read by the degree-`0`
constant-`1` gate.  Carried via Mint130. -/
theorem perCoinGate_at_zero131 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint130.perCoinGate_at_zero130 n r ε

/-- DISCHARGED (the `j > n` zero gate, via Mint130). -/
theorem perCoinGate_at_gt131 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint130.perCoinGate_at_gt130 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, via Mint130). -/
theorem perCoinGate131_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint130.perCoinGate130_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, via Mint130): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate131 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint130.fullRangeGate130 hn j

/-- DISCHARGED (degree absorption into `Dfun89`, Mint130). -/
theorem degreeAbsorption131 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint130.degreeAbsorption130 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint130). -/
theorem degreeBudget131 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint130.degreeBudget130 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint130): wrong shape
for the per-coin field — its window position moves with
`x` through the sampled mean. -/
theorem perXGate131 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint130.perXGate130 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint130). -/
theorem windowWeightBand131 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint130.windowWeightBand130 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical131_of_pointwise131 (h : Pointwise131) :
    Mint111.CanonicalComposed111 :=
  Mint130.canonical130_of_pointwise130 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction131 (hstep : OneStep131) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint130.construction130 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive131 (hstep : OneStep131) :
    Mint46.AW15_RecursiveConstruction :=
  Mint130.recursive130 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint130, via Mint73). -/
theorem sharp131_of_perCoinGate131 (h : PerCoinGate131) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint130.sharp130_of_perCoinGate130 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp131_of_restrictedGate131 (h : RestrictedGate131) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp131_of_perCoinGate131 (perCoinGate131_of_restrictedGate131 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_131 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep131) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint130.assemblyVia54_130 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep131_of_pointwise131 (h : Pointwise131) :
    OneStep131 :=
  Mint130.onestep130_of_pointwise130 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive131_of_pointwise131 (h : Pointwise131) :
    Mint46.AW15_RecursiveConstruction :=
  Mint130.recursive130_of_pointwise130 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly131_of_pointwise131 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise131) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint130.assembly130_of_pointwise130 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise131`). -/
theorem recursive131_of_perCoinGate131 (h : PerCoinGate131) :
    Mint46.AW15_RecursiveConstruction :=
  Mint130.recursive130_of_perCoinGate130 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise131`). -/
theorem assembly131_of_perCoinGate131 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate131) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint130.assembly130_of_perCoinGate130 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive131_of_restrictedGate131 (h : RestrictedGate131) :
    Mint46.AW15_RecursiveConstruction :=
  recursive131_of_perCoinGate131 (perCoinGate131_of_restrictedGate131 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly131_of_restrictedGate131 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate131) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly131_of_perCoinGate131 hI3 (perCoinGate131_of_restrictedGate131 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde131_of_perCoinGate131 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate131) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint130.tilde130_of_perCoinGate130 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde131_of_restrictedGate131 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate131) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint130.tilde130_of_perCoinGate130 hγ (perCoinGate131_of_restrictedGate131 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis131_of_perCoinGate131 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate131) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint130.synthesis130_of_perCoinGate130 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis131_of_restrictedGate131 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate131) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint130.synthesis130_of_perCoinGate130 hε0 hε1 hγ0 hγ W0
    (perCoinGate131_of_restrictedGate131 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector131 : ¬ Mint126.PerCoinSelector126 :=
  Mint130.not_perCoinSelector130

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange131 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint130.not_fullRange130

/-- Verdict record for Mint131 (content-carrying): the
three-level lower bound `dfunBound131 n ε ≤ Dfun89 n ε`
(`dfunLower131`) dominates Mint130's two-level bound;
the full-range gate reads `thrBit` on every `x` at degree
`≤ n` and closes the per-coin field wherever
`n ≤ dfunBound131 n ε` (`perCoinGate131_of_budget`);
the `j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate131` is exactly the
per-coin field `PerCoinGate131`
(`restrictedGate131_iff_perCoinGate131`), which implies
the pointwise field, the one-step field, Mint46 recursive
construction, the sharp AW15 bound, Mint42 whole-cube
assembly, the Mint27 Tilde engine, and Mint32 corrected
CAPP; the selector and full-range routes stay refuted.
The per-coin gate existence at `1 ≤ j ≤ n`, `n ≥ 10`,
outside the three-level budget regime is NOT discharged. -/
theorem mint131_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound131 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      Mint130.dfunBound130 n ε ≤ dfunBound131 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound131 n ε →
      ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
        ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
          ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
            P.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (ε : ℝ) (r : Fin (Mint111.RrCanon n)),
      ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit 0 x) ∧
    (∀ (n : Nat) (_hn : 0 < n) (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
        ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (RestrictedGate131 ↔ PerCoinGate131) ∧
    (Pointwise131 ↔ PerCoinGate131) ∧
    (Pointwise131 → OneStep131) ∧
    (Pointwise131 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise131 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate131 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate131 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate131 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate131 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate131 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn ε => dfunLower131 n ε hn,
   fun n _hn ε => dfunBound131_ge_130 n ε,
   fun n hn ε hD => perCoinGate131_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero131 n r ε,
   fun _n hn j => fullRangeGate131 hn j,
   not_perCoinSelector131, not_fullRange131,
   restrictedGate131_iff_perCoinGate131,
   pointwise131_iff_perCoinGate131,
   fun h => onestep131_of_pointwise131 h,
   fun h => recursive131_of_pointwise131 h,
   fun h => assembly131_of_pointwise131 hI3 h,
   fun h => recursive131_of_perCoinGate131 h,
   fun h => assembly131_of_perCoinGate131 hI3 h,
   fun h => sharp131_of_perCoinGate131 h,
   fun h => recursive131_of_restrictedGate131 h,
   fun h => sharp131_of_restrictedGate131 h⟩

#print axioms oneStep131_iff
#print axioms pointwise131_iff
#print axioms perCoinGate131_iff
#print axioms dfunLower131
#print axioms dfunBound131_ge_130
#print axioms dfunBound131_ge_sqrt
#print axioms perCoinGate131_of_budget
#print axioms budget131_le_Dfun
#print axioms perCoinGate131_of_budget130
#print axioms perCoinGate131_of_sqrtBudget
#print axioms restrictedGate131_of_restrictedGate130
#print axioms restrictedGate131_of_perCoinGate131
#print axioms perCoinGate131_of_restrictedGate131
#print axioms restrictedGate131_iff_perCoinGate131
#print axioms pointwise131_iff_perCoinGate131
#print axioms perCoinGate131_of_pointwise131
#print axioms pointwise131_of_perCoinGate131
#print axioms pointwise131_of_restrictedGate131
#print axioms perCoinGate_at_zero131
#print axioms perCoinGate_at_gt131
#print axioms perCoinGate131_base
#print axioms fullRangeGate131
#print axioms degreeAbsorption131
#print axioms degreeBudget131
#print axioms perXGate131
#print axioms windowWeightBand131
#print axioms canonical131_of_pointwise131
#print axioms construction131
#print axioms recursive131
#print axioms sharp131_of_perCoinGate131
#print axioms sharp131_of_restrictedGate131
#print axioms assemblyVia54_131
#print axioms onestep131_of_pointwise131
#print axioms recursive131_of_pointwise131
#print axioms assembly131_of_pointwise131
#print axioms recursive131_of_perCoinGate131
#print axioms assembly131_of_perCoinGate131
#print axioms recursive131_of_restrictedGate131
#print axioms assembly131_of_restrictedGate131
#print axioms tilde131_of_perCoinGate131
#print axioms tilde131_of_restrictedGate131
#print axioms synthesis131_of_perCoinGate131
#print axioms synthesis131_of_restrictedGate131
#print axioms not_perCoinSelector131
#print axioms not_fullRange131
#print axioms mint131_verdict

end Mint131

end FrontierB3bMint
