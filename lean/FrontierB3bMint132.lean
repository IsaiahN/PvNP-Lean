/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_132
  (`RestrictedGate131` attempt — the per-coin gate existence for
  middle thresholds `1≤j≤n`, `n≥10`, outside the three-level budget;
  the last direct-AW15 analytic residue):

  Mint131 isolated `RestrictedGate131` (≡ `PerCoinGate131` ≡
  `Pointwise126`) and discharged it at `j = 0`, at `j > n`,
  below `n = 10`, and in the explicit three-level budget regime
  `n ≤ dfunBound131 n ε`.  This mint attacks `RestrictedGate131`
  again, strengthens the explicit budget to a four-level bound,
  and re-isolates the exact minimal residue as one named field,
  `RestrictedGate132` (≡ `PerCoinGate132`):

  * THE FOUR-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower132` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
    9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
    27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉` for `n ≥ 10000`,
    directly from `Mint89.Dfun89_eq_ge` three times plus
    `dfunLower129` at the sub-step `(((n/10)/10)/10, ((ε/4)/4)/4)`
    (with `((n/10)/10)/10 = n/1000`).  Below `n = 10000` the
    bound is Mint131's three-level `dfunBound131`
    (`dfunLower131`).  Hence `perCoinGate132_of_budget`:
    wherever `n ≤ dfunBound132 n ε` the full-range gate
    (degree `≤ n`) witnesses the per-coin gate for every coin
    — a strictly stronger checkable sufficient condition than
    Mint131's three-level budget when `n ≥ 10000`
    (`dfunBound132_ge_131`).
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate132` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound132 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree `≤ Dfun89 n ε`
    reading `thrBit j x` on every window-good `x` for that
    coin (window at `ε/2`).  Proved below
    (`restrictedGate132_iff_perCoinGate132`) to be *exactly*
    `PerCoinGate132`: forward is specialization; backward is
    a case split over the discharged regimes (`j = 0`
    constant gate, `j > n` zero gate, the four-level
    budget regime, and `RestrictedGate132` itself) — so the
    residue is the middle thresholds at large `n`, outside
    the strengthened budget, no more and no less.  The
    monotone bridge `restrictedGate132_of_restrictedGate131`
    records that the four-level regime covers Mint131's.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate132 → PerCoinGate132 → Pointwise132 →
    OneStep132 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate132` (≡ `PerCoinGate131` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint131

namespace FrontierB3bMint

open Filter Classical

namespace Mint132

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint131's `OneStep131`. -/
def OneStep132 : Prop :=
  Mint131.OneStep131

/-- DISCHARGED: `OneStep132` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep132_iff :
    OneStep132 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint131.oneStep131_iff

/-- The pointwise field attempted here: Mint131's `Pointwise131`. -/
def Pointwise132 : Prop :=
  Mint131.Pointwise131

/-- DISCHARGED: `Pointwise132` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise132_iff :
    Pointwise132 ↔ Mint112.PointwiseOnWindow112 :=
  Mint131.pointwise131_iff

/-- The per-coin field attempted here: Mint131's `PerCoinGate131`. -/
def PerCoinGate132 : Prop :=
  Mint131.PerCoinGate131

/-- DISCHARGED: `PerCoinGate132` is definitionally
Mint131's `PerCoinGate131`. -/
theorem perCoinGate132_iff :
    PerCoinGate132 ↔ Mint131.PerCoinGate131 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate132` is Mint131's `PerCoinGate131`. -/
theorem perCoinGate132_eq_131 :
    PerCoinGate132 = Mint131.PerCoinGate131 :=
  rfl

/-! ## The four-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The four-level explicit lower bound on `Dfun89`: for
`n ≥ 10000`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉`; otherwise
Mint131's three-level `dfunBound131 n ε`.  The `3·`/`9·`/`27·`
factors are `Dfun89`'s own recurrence coefficients, so this
is the best explicit bound obtained by unrolling three steps. -/
noncomputable def dfunBound132 (n : Nat) (ε : ℝ) : Nat :=
  if 10000 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30))) +
      9 * Nat.ceil (Real.sqrt (((n / 100 : Nat) : ℝ) * (Real.log (1 / ((ε / 4) / 4)) + 30))) +
      27 * Nat.ceil (Real.sqrt (((n / 1000 : Nat) : ℝ) * (Real.log (1 / (((ε / 4) / 4) / 4)) + 30)))
  else
    Mint131.dfunBound131 n ε

/-- DISCHARGED, NEW in this mint (four-level lower bound on
`Dfun89`): `dfunBound132 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 10000` all unrolling steps apply:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√…⌉`,
`Dfun89 (n/10) (ε/4) = 3·Dfun89 ((n/10)/10) ((ε/4)/4) +
⌈√((n/10)·(ln(1/(ε/4))+30))⌉`,
`Dfun89 ((n/10)/10) ((ε/4)/4) =
3·Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) +
⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉`, with
`Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) ≥
⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉` (`dfunLower129` at
`(((n/10)/10)/10, ((ε/4)/4)/4)`, using
`((n/10)/10)/10 = n/1000`); below `10000` this is
`dfunLower131` directly. -/
theorem dfunLower132 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound132 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h10000 : 10000 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h10sub2 : 10 ≤ (n / 10) / 10 := by omega
    have h10sub3 : 10 ≤ ((n / 10) / 10) / 10 := by omega
    have hdiv : (n / 10) / 10 = n / 100 := by omega
    have hdiv2 : ((n / 10) / 10) / 10 = n / 1000 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint89.Dfun89_eq_ge (n / 10) (ε / 4) h10sub
    have h3 := Mint89.Dfun89_eq_ge ((n / 10) / 10) ((ε / 4) / 4) h10sub2
    have h4 := Mint129.dfunLower129 (((n / 10) / 10) / 10) (((ε / 4) / 4) / 4) h10sub3
    rw [hdiv2] at h3 h4
    rw [hdiv] at h2 h3
    unfold dfunBound132
    split_ifs
    · omega
  · unfold dfunBound132
    split_ifs
    exact Mint131.dfunLower131 n ε hn

/-- DISCHARGED (the four-level bound dominates Mint131's
three-level bound): `dfunBound132 n ε ≥ dfunBound131 n ε` for
every `(n, ε)` — the extra `27·⌈√(…)⌉` summand is
nonnegative, strict improvement for `n ≥ 10000`. -/
theorem dfunBound132_ge_131 (n : Nat) (ε : ℝ) :
    Mint131.dfunBound131 n ε ≤ dfunBound132 n ε := by
  unfold dfunBound132 Mint131.dfunBound131
  split_ifs <;> omega

/-- DISCHARGED (the four-level bound dominates Mint129's
single-level `√` bound): `dfunBound132 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound132_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound132 n ε :=
  le_trans (Mint131.dfunBound131_ge_sqrt n ε) (dfunBound132_ge_131 n ε)

/-- DISCHARGED, NEW in this mint (the four-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound132 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound132 n ε ≤ Dfun89 n ε`
(`dfunLower132`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint131's three-level budget when `n ≥ 10000`. -/
theorem perCoinGate132_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound132 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint131.fullRangeGate131 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower132 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the four-level budget gives Mint131's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem budget132_le_Dfun (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound132 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower132 n ε hn)

/-- DISCHARGED, NEW in this mint (the four-level budget
recovers Mint131's three-level budget regime): wherever
`n ≤ dfunBound131 n ε`, the per-coin gate exists for
every coin — by `dfunBound132_ge_131` and
`perCoinGate132_of_budget`. -/
theorem perCoinGate132_of_budget131 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint131.dfunBound131 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate132_of_budget n hn ε (le_trans hD (dfunBound132_ge_131 n ε))

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the four-level bound since it dominates it). -/
theorem perCoinGate132_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate132_of_budget n hn ε (le_trans hD (dfunBound132_ge_sqrt n ε))

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate132` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
four-level budget (`dfunBound132 n ε < n`).  Shown below
to be exactly `PerCoinGate132`. -/
def RestrictedGate132 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound132 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (monotone bridge): Mint131's narrowed field
implies this mint's — the four-level outside-budget
hypothesis `dfunBound132 n ε < n` entails
`dfunBound131 n ε < n` (`dfunBound132_ge_131`), so
Mint131's field applies.  The four-level regime is a
strictly wider discharged region. -/
theorem restrictedGate132_of_restrictedGate131
    (h : Mint131.RestrictedGate131) :
    RestrictedGate132 := by
  intro n ε hn hε0 hε4 hB r j hj1 hjn
  apply h n ε hn hε0 hε4 _ r j hj1 hjn
  linarith [dfunBound132_ge_131 n ε]

/-- DISCHARGED (forward): `PerCoinGate132` implies the
restricted field — specialization. -/
theorem restrictedGate132_of_perCoinGate132 (h : PerCoinGate132) :
    RestrictedGate132 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint131's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound132 n ε` (four-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound132 n ε < n`
(the restricted field itself). -/
theorem perCoinGate132_of_restrictedGate132 (h : RestrictedGate132) :
    PerCoinGate132 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint131.perCoinGate_at_zero131 n r ε
  · by_cases hjn : n < j
    · exact Mint131.perCoinGate_at_gt131 hjn r ε
    · by_cases hB : n ≤ dfunBound132 n ε
      · exact perCoinGate132_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate132` is `PerCoinGate132`, no more and
no less. -/
theorem restrictedGate132_iff_perCoinGate132 :
    RestrictedGate132 ↔ PerCoinGate132 :=
  ⟨perCoinGate132_of_restrictedGate132,
   restrictedGate132_of_perCoinGate132⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint131's exact equivalence by application. -/
theorem pointwise132_iff_perCoinGate132 :
    Pointwise132 ↔ PerCoinGate132 :=
  Mint131.pointwise131_iff_perCoinGate131

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint131 by application. -/
theorem perCoinGate132_of_pointwise132 (h : Pointwise132) :
    PerCoinGate132 :=
  Mint131.perCoinGate131_of_pointwise131 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint131 by application. -/
theorem pointwise132_of_perCoinGate132 (h : PerCoinGate132) :
    Pointwise132 :=
  Mint131.pointwise131_of_perCoinGate131 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise132_of_restrictedGate132 (h : RestrictedGate132) :
    Pointwise132 :=
  pointwise132_of_perCoinGate132 (perCoinGate132_of_restrictedGate132 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED (the `j = 0` constant gate, Mint131). -/
theorem perCoinGate_at_zero132 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint131.perCoinGate_at_zero131 n r ε

/-- DISCHARGED (the `j > n` zero gate, via Mint131). -/
theorem perCoinGate_at_gt132 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint131.perCoinGate_at_gt131 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, via Mint131). -/
theorem perCoinGate132_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint131.perCoinGate131_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, via Mint131): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate132 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint131.fullRangeGate131 hn j

/-- DISCHARGED (degree absorption into `Dfun89`, Mint131). -/
theorem degreeAbsorption132 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint131.degreeAbsorption131 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint131). -/
theorem degreeBudget132 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint131.degreeBudget131 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint131). -/
theorem perXGate132 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint131.perXGate131 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint131). -/
theorem windowWeightBand132 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint131.windowWeightBand131 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical132_of_pointwise132 (h : Pointwise132) :
    Mint111.CanonicalComposed111 :=
  Mint131.canonical131_of_pointwise131 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction132 (hstep : OneStep132) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint131.construction131 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive132 (hstep : OneStep132) :
    Mint46.AW15_RecursiveConstruction :=
  Mint131.recursive131 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint131, via Mint73). -/
theorem sharp132_of_perCoinGate132 (h : PerCoinGate132) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint131.sharp131_of_perCoinGate131 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp132_of_restrictedGate132 (h : RestrictedGate132) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp132_of_perCoinGate132 (perCoinGate132_of_restrictedGate132 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_132 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep132) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint131.assemblyVia54_131 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep132_of_pointwise132 (h : Pointwise132) :
    OneStep132 :=
  Mint131.onestep131_of_pointwise131 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive132_of_pointwise132 (h : Pointwise132) :
    Mint46.AW15_RecursiveConstruction :=
  Mint131.recursive131_of_pointwise131 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly132_of_pointwise132 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise132) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint131.assembly131_of_pointwise131 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise132`). -/
theorem recursive132_of_perCoinGate132 (h : PerCoinGate132) :
    Mint46.AW15_RecursiveConstruction :=
  Mint131.recursive131_of_perCoinGate131 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise132`). -/
theorem assembly132_of_perCoinGate132 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate132) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint131.assembly131_of_perCoinGate131 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive132_of_restrictedGate132 (h : RestrictedGate132) :
    Mint46.AW15_RecursiveConstruction :=
  recursive132_of_perCoinGate132 (perCoinGate132_of_restrictedGate132 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly132_of_restrictedGate132 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate132) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly132_of_perCoinGate132 hI3 (perCoinGate132_of_restrictedGate132 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde132_of_perCoinGate132 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate132) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint131.tilde131_of_perCoinGate131 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde132_of_restrictedGate132 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate132) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint131.tilde131_of_perCoinGate131 hγ (perCoinGate132_of_restrictedGate132 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis132_of_perCoinGate132 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate132) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint131.synthesis131_of_perCoinGate131 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis132_of_restrictedGate132 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate132) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint131.synthesis131_of_perCoinGate131 hε0 hε1 hγ0 hγ W0
    (perCoinGate132_of_restrictedGate132 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector132 : ¬ Mint126.PerCoinSelector126 :=
  Mint131.not_perCoinSelector131

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange132 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint131.not_fullRange131

/-- Verdict record for Mint132 (content-carrying): the
four-level lower bound `dfunBound132 n ε ≤ Dfun89 n ε`
(`dfunLower132`) dominates Mint131's three-level bound;
the full-range gate reads `thrBit` on every `x` at degree
`≤ n` and closes the per-coin field wherever
`n ≤ dfunBound132 n ε` (`perCoinGate132_of_budget`);
the `j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate132` is exactly the
per-coin field `PerCoinGate132`
(`restrictedGate132_iff_perCoinGate132`), which implies
the pointwise field, the one-step field, Mint46 recursive
construction, the sharp AW15 bound, Mint42 whole-cube
assembly, the Mint27 Tilde engine, and Mint32 corrected
CAPP; the selector and full-range routes stay refuted.
The per-coin gate existence at `1 ≤ j ≤ n`, `n ≥ 10`,
outside the four-level budget regime is NOT discharged. -/
theorem mint132_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound132 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      Mint131.dfunBound131 n ε ≤ dfunBound132 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound132 n ε →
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
    (RestrictedGate132 ↔ PerCoinGate132) ∧
    (Pointwise132 ↔ PerCoinGate132) ∧
    (Pointwise132 → OneStep132) ∧
    (Pointwise132 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise132 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate132 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate132 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate132 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate132 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate132 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn ε => dfunLower132 n ε hn,
   fun n _hn ε => dfunBound132_ge_131 n ε,
   fun n hn ε hD => perCoinGate132_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero132 n r ε,
   fun _n hn j => fullRangeGate132 hn j,
   not_perCoinSelector132, not_fullRange132,
   restrictedGate132_iff_perCoinGate132,
   pointwise132_iff_perCoinGate132,
   fun h => onestep132_of_pointwise132 h,
   fun h => recursive132_of_pointwise132 h,
   fun h => assembly132_of_pointwise132 hI3 h,
   fun h => recursive132_of_perCoinGate132 h,
   fun h => assembly132_of_perCoinGate132 hI3 h,
   fun h => sharp132_of_perCoinGate132 h,
   fun h => recursive132_of_restrictedGate132 h,
   fun h => sharp132_of_restrictedGate132 h⟩

#print axioms oneStep132_iff
#print axioms pointwise132_iff
#print axioms perCoinGate132_iff
#print axioms dfunLower132
#print axioms dfunBound132_ge_131
#print axioms dfunBound132_ge_sqrt
#print axioms perCoinGate132_of_budget
#print axioms budget132_le_Dfun
#print axioms perCoinGate132_of_budget131
#print axioms perCoinGate132_of_sqrtBudget
#print axioms restrictedGate132_of_restrictedGate131
#print axioms restrictedGate132_of_perCoinGate132
#print axioms perCoinGate132_of_restrictedGate132
#print axioms restrictedGate132_iff_perCoinGate132
#print axioms pointwise132_iff_perCoinGate132
#print axioms perCoinGate132_of_pointwise132
#print axioms pointwise132_of_perCoinGate132
#print axioms pointwise132_of_restrictedGate132
#print axioms perCoinGate_at_zero132
#print axioms perCoinGate_at_gt132
#print axioms perCoinGate132_base
#print axioms fullRangeGate132
#print axioms degreeAbsorption132
#print axioms degreeBudget132
#print axioms perXGate132
#print axioms windowWeightBand132
#print axioms canonical132_of_pointwise132
#print axioms construction132
#print axioms recursive132
#print axioms sharp132_of_perCoinGate132
#print axioms sharp132_of_restrictedGate132
#print axioms assemblyVia54_132
#print axioms onestep132_of_pointwise132
#print axioms recursive132_of_pointwise132
#print axioms assembly132_of_pointwise132
#print axioms recursive132_of_perCoinGate132
#print axioms assembly132_of_perCoinGate132
#print axioms recursive132_of_restrictedGate132
#print axioms assembly132_of_restrictedGate132
#print axioms tilde132_of_perCoinGate132
#print axioms tilde132_of_restrictedGate132
#print axioms synthesis132_of_perCoinGate132
#print axioms synthesis132_of_restrictedGate132
#print axioms not_perCoinSelector132
#print axioms not_fullRange132
#print axioms mint132_verdict

end Mint132

end FrontierB3bMint
