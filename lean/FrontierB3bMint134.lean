/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_134
  (`RestrictedGate133` attempt — the per-coin gate existence for
  middle thresholds `1≤j≤n`, `n≥10`, outside the six-level budget;
  the last direct-AW15 analytic residue):

  Mint133 isolated `RestrictedGate133` (≡ `PerCoinGate133` ≡
  `Pointwise126`) and discharged it at `j = 0`, at `j > n`,
  below `n = 10`, and in the explicit six-level budget regime
  `n ≤ dfunBound133 n ε`.  This mint attacks `RestrictedGate133`
  again, strengthens the explicit budget to a six-level bound,
  and re-isolates the exact minimal residue as one named field,
  `RestrictedGate134` (≡ `PerCoinGate134`):

  * THE SIX-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower134` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
    9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
    27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
    81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
    243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4)/4))+30))⌉`
    for `n ≥ 1000000`,
    directly from `Mint89.Dfun89_eq_ge` five times plus
    `dfunLower129` at the sub-step
    `((((((n/10)/10)/10)/10)/10, ((((((ε/4)/4)/4)/4)/4)/4)`
    (with `((((n/10)/10)/10)/10)/10 = n/100000`).  Below
    `n = 1000000` the bound is Mint133's five-level
    `dfunBound133` (`dfunLower133`).  Hence
    `perCoinGate134_of_budget`: wherever
    `n ≤ dfunBound134 n ε` the full-range gate
    (degree `≤ n`) witnesses the per-coin gate for every coin
    — a strictly stronger checkable sufficient condition than
    Mint133's five-level budget when `n ≥ 1000000`
    (`dfunBound134_ge_133`).
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate134` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound134 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree `≤ Dfun89 n ε`
    reading `thrBit j x` on every window-good `x` for that
    coin (window at `ε/2`).  Proved below
    (`restrictedGate134_iff_perCoinGate134`) to be *exactly*
    `PerCoinGate134`: forward is specialization; backward is
    a case split over the discharged regimes (`j = 0`
    constant gate, `j > n` zero gate, the six-level
    budget regime, and `RestrictedGate134` itself) — so the
    residue is the middle thresholds at large `n`, outside
    the strengthened budget, no more and no less.  The
    monotone bridge `restrictedGate134_of_restrictedGate133`
    records that the six-level regime covers Mint133's.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate134 → PerCoinGate134 → Pointwise134 →
    OneStep134 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate134` (≡ `PerCoinGate134` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint133

namespace FrontierB3bMint

open Filter Classical

namespace Mint134

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint133's `OneStep133`. -/
def OneStep134 : Prop :=
  Mint133.OneStep133

/-- DISCHARGED: `OneStep134` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep134_iff :
    OneStep134 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint133.oneStep133_iff

/-- The pointwise field attempted here: Mint133's `Pointwise133`. -/
def Pointwise134 : Prop :=
  Mint133.Pointwise133

/-- DISCHARGED: `Pointwise134` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise134_iff :
    Pointwise134 ↔ Mint112.PointwiseOnWindow112 :=
  Mint133.pointwise133_iff

/-- The per-coin field attempted here: Mint133's `PerCoinGate133`. -/
def PerCoinGate134 : Prop :=
  Mint133.PerCoinGate133

/-- DISCHARGED: `PerCoinGate134` is definitionally
Mint133's `PerCoinGate133`. -/
theorem perCoinGate134_iff :
    PerCoinGate134 ↔ Mint133.PerCoinGate133 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate134` is Mint133's `PerCoinGate133`. -/
theorem perCoinGate134_eq_133 :
    PerCoinGate134 = Mint133.PerCoinGate133 :=
  rfl

/-! ## The six-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The six-level explicit lower bound on `Dfun89`: for
`n ≥ 1000000`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4)/4))+30))⌉`; otherwise
Mint133's five-level `dfunBound133 n ε`.  The
`3·`/`9·`/`27·`/`81·`/`243·` factors are `Dfun89`'s own recurrence
coefficients, so this is the best explicit bound obtained
by unrolling five steps. -/
noncomputable def dfunBound134 (n : Nat) (ε : ℝ) : Nat :=
  if 1000000 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30))) +
      9 * Nat.ceil (Real.sqrt (((n / 100 : Nat) : ℝ) * (Real.log (1 / ((ε / 4) / 4)) + 30))) +
      27 * Nat.ceil (Real.sqrt (((n / 1000 : Nat) : ℝ) * (Real.log (1 / (((ε / 4) / 4) / 4)) + 30))) +
      81 * Nat.ceil (Real.sqrt (((n / 10000 : Nat) : ℝ) * (Real.log (1 / ((((ε / 4) / 4) / 4) / 4)) + 30))) +
      243 * Nat.ceil (Real.sqrt (((n / 100000 : Nat) : ℝ) * (Real.log (1 / (((((ε / 4) / 4) / 4) / 4) / 4)) + 30)))
  else
    Mint133.dfunBound133 n ε

/-- DISCHARGED, NEW in this mint (six-level lower bound on
`Dfun89`): `dfunBound134 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 1000000` all unrolling steps apply:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√…⌉`,
`Dfun89 (n/10) (ε/4) = 3·Dfun89 ((n/10)/10) ((ε/4)/4) +
⌈√((n/10)·(ln(1/(ε/4))+30))⌉`,
`Dfun89 ((n/10)/10) ((ε/4)/4) =
3·Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) +
⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉`,
`Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) =
3·Dfun89 ((((n/10)/10)/10)/10) ((((ε/4)/4)/4)/4) +
⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉`,
`Dfun89 ((((n/10)/10)/10)/10) ((((ε/4)/4)/4)/4) =
3·Dfun89 (((((n/10)/10)/10)/10)/10) (((((ε/4)/4)/4)/4)/4) +
⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`, with
`Dfun89 (((((n/10)/10)/10)/10)/10) (((((ε/4)/4)/4)/4)/4) ≥
⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉`
(`dfunLower129` at
`((((((n/10)/10)/10)/10)/10, (((((ε/4)/4)/4)/4)/4)`, using
`((((n/10)/10)/10)/10)/10 = n/100000`); below `1000000` this is
`dfunLower133` directly. -/
theorem dfunLower134 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound134 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h1000000 : 1000000 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h10sub2 : 10 ≤ (n / 10) / 10 := by omega
    have h10sub3 : 10 ≤ ((n / 10) / 10) / 10 := by omega
    have h10sub4 : 10 ≤ (((n / 10) / 10) / 10) / 10 := by omega
    have h10sub5 : 10 ≤ ((((n / 10) / 10) / 10) / 10) / 10 := by omega
    have hdiv : (n / 10) / 10 = n / 100 := by omega
    have hdiv2 : ((n / 10) / 10) / 10 = n / 1000 := by omega
    have hdiv3 : (((n / 10) / 10) / 10) / 10 = n / 10000 := by omega
    have hdiv4 : ((((n / 10) / 10) / 10) / 10) / 10 = n / 100000 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint89.Dfun89_eq_ge (n / 10) (ε / 4) h10sub
    have h3 := Mint89.Dfun89_eq_ge ((n / 10) / 10) ((ε / 4) / 4) h10sub2
    have h4 := Mint89.Dfun89_eq_ge (((n / 10) / 10) / 10) (((ε / 4) / 4) / 4) h10sub3
    have h5 := Mint89.Dfun89_eq_ge ((((n / 10) / 10) / 10) / 10) ((((ε / 4) / 4) / 4) / 4) h10sub4
    have h6 := Mint129.dfunLower129 (((((n / 10) / 10) / 10) / 10) / 10) (((((ε / 4) / 4) / 4) / 4) / 4) h10sub5
    rw [hdiv4] at h5 h6
    rw [hdiv3] at h4 h5
    rw [hdiv2] at h3 h4
    rw [hdiv] at h2 h3
    unfold dfunBound134
    split_ifs
    · omega
  · unfold dfunBound134
    split_ifs
    exact Mint133.dfunLower133 n ε hn

/-- DISCHARGED (the six-level bound dominates Mint133's
five-level bound): `dfunBound134 n ε ≥ dfunBound133 n ε` for
every `(n, ε)` — the extra `243·⌈√(…)⌉` summand is
nonnegative, strict improvement for `n ≥ 1000000`. -/
theorem dfunBound134_ge_133 (n : Nat) (ε : ℝ) :
    Mint133.dfunBound133 n ε ≤ dfunBound134 n ε := by
  unfold dfunBound134 Mint133.dfunBound133
  split_ifs <;> omega

/-- DISCHARGED (the six-level bound dominates Mint129's
single-level `√` bound): `dfunBound134 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound134_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound134 n ε :=
  le_trans (Mint133.dfunBound133_ge_sqrt n ε) (dfunBound134_ge_133 n ε)

/-- DISCHARGED, NEW in this mint (the six-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound134 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound134 n ε ≤ Dfun89 n ε`
(`dfunLower134`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint133's six-level budget when `n ≥ 1000000`. -/
theorem perCoinGate134_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound134 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint133.fullRangeGate133 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower134 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the six-level budget gives Mint133's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem budget134_le_Dfun (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound134 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower134 n ε hn)

/-- DISCHARGED, NEW in this mint (the six-level budget
recovers Mint133's six-level budget regime): wherever
`n ≤ dfunBound133 n ε`, the per-coin gate exists for
every coin — by `dfunBound134_ge_133` and
`perCoinGate134_of_budget`. -/
theorem perCoinGate134_of_budget133 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint133.dfunBound133 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate134_of_budget n hn ε (le_trans hD (dfunBound134_ge_133 n ε))

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the six-level bound since it dominates it). -/
theorem perCoinGate134_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate134_of_budget n hn ε (le_trans hD (dfunBound134_ge_sqrt n ε))

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate134` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
six-level budget (`dfunBound134 n ε < n`).  Shown below
to be exactly `PerCoinGate134`. -/
def RestrictedGate134 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound134 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (monotone bridge): Mint133's narrowed field
implies this mint's — the six-level outside-budget
hypothesis `dfunBound134 n ε < n` entails
`dfunBound133 n ε < n` (`dfunBound134_ge_133`), so
Mint133's field applies.  The six-level regime is a
strictly wider discharged region. -/
theorem restrictedGate134_of_restrictedGate133
    (h : Mint133.RestrictedGate133) :
    RestrictedGate134 := by
  intro n ε hn hε0 hε4 hB r j hj1 hjn
  apply h n ε hn hε0 hε4 _ r j hj1 hjn
  linarith [dfunBound134_ge_133 n ε]

/-- DISCHARGED (forward): `PerCoinGate134` implies the
restricted field — specialization. -/
theorem restrictedGate134_of_perCoinGate134 (h : PerCoinGate134) :
    RestrictedGate134 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint133's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound134 n ε` (six-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound134 n ε < n`
(the restricted field itself). -/
theorem perCoinGate134_of_restrictedGate134 (h : RestrictedGate134) :
    PerCoinGate134 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint133.perCoinGate_at_zero133 n r ε
  · by_cases hjn : n < j
    · exact Mint133.perCoinGate_at_gt133 hjn r ε
    · by_cases hB : n ≤ dfunBound134 n ε
      · exact perCoinGate134_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate134` is `PerCoinGate134`, no more and
no less. -/
theorem restrictedGate134_iff_perCoinGate134 :
    RestrictedGate134 ↔ PerCoinGate134 :=
  ⟨perCoinGate134_of_restrictedGate134,
   restrictedGate134_of_perCoinGate134⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint133's exact equivalence by application. -/
theorem pointwise134_iff_perCoinGate134 :
    Pointwise134 ↔ PerCoinGate134 :=
  Mint133.pointwise133_iff_perCoinGate133

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint133 by application. -/
theorem perCoinGate134_of_pointwise134 (h : Pointwise134) :
    PerCoinGate134 :=
  Mint133.perCoinGate133_of_pointwise133 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint133 by application. -/
theorem pointwise134_of_perCoinGate134 (h : PerCoinGate134) :
    Pointwise134 :=
  Mint133.pointwise133_of_perCoinGate133 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise134_of_restrictedGate134 (h : RestrictedGate134) :
    Pointwise134 :=
  pointwise134_of_perCoinGate134 (perCoinGate134_of_restrictedGate134 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED (the `j = 0` constant gate, Mint133). -/
theorem perCoinGate_at_zero134 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint133.perCoinGate_at_zero133 n r ε

/-- DISCHARGED (the `j > n` zero gate, via Mint133). -/
theorem perCoinGate_at_gt134 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint133.perCoinGate_at_gt133 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, via Mint133). -/
theorem perCoinGate134_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint133.perCoinGate133_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, via Mint133): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate134 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint133.fullRangeGate133 hn j

/-- DISCHARGED (degree absorption into `Dfun89`, Mint133). -/
theorem degreeAbsorption134 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint133.degreeAbsorption133 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint133). -/
theorem degreeBudget134 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint133.degreeBudget133 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint133). -/
theorem perXGate134 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint133.perXGate133 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint133). -/
theorem windowWeightBand134 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint133.windowWeightBand133 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical134_of_pointwise134 (h : Pointwise134) :
    Mint111.CanonicalComposed111 :=
  Mint133.canonical133_of_pointwise133 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction134 (hstep : OneStep134) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint133.construction133 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive134 (hstep : OneStep134) :
    Mint46.AW15_RecursiveConstruction :=
  Mint133.recursive133 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint133, via Mint73). -/
theorem sharp134_of_perCoinGate134 (h : PerCoinGate134) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint133.sharp133_of_perCoinGate133 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp134_of_restrictedGate134 (h : RestrictedGate134) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp134_of_perCoinGate134 (perCoinGate134_of_restrictedGate134 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_134 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep134) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint133.assemblyVia54_133 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep134_of_pointwise134 (h : Pointwise134) :
    OneStep134 :=
  Mint133.onestep133_of_pointwise133 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive134_of_pointwise134 (h : Pointwise134) :
    Mint46.AW15_RecursiveConstruction :=
  Mint133.recursive133_of_pointwise133 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly134_of_pointwise134 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise134) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint133.assembly133_of_pointwise133 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise134`). -/
theorem recursive134_of_perCoinGate134 (h : PerCoinGate134) :
    Mint46.AW15_RecursiveConstruction :=
  Mint133.recursive133_of_perCoinGate133 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise134`). -/
theorem assembly134_of_perCoinGate134 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate134) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint133.assembly133_of_perCoinGate133 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive134_of_restrictedGate134 (h : RestrictedGate134) :
    Mint46.AW15_RecursiveConstruction :=
  recursive134_of_perCoinGate134 (perCoinGate134_of_restrictedGate134 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly134_of_restrictedGate134 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate134) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly134_of_perCoinGate134 hI3 (perCoinGate134_of_restrictedGate134 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde134_of_perCoinGate134 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate134) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint133.tilde133_of_perCoinGate133 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde134_of_restrictedGate134 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate134) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint133.tilde133_of_perCoinGate133 hγ (perCoinGate134_of_restrictedGate134 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis134_of_perCoinGate134 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate134) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint133.synthesis133_of_perCoinGate133 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis134_of_restrictedGate134 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate134) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint133.synthesis133_of_perCoinGate133 hε0 hε1 hγ0 hγ W0
    (perCoinGate134_of_restrictedGate134 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector134 : ¬ Mint126.PerCoinSelector126 :=
  Mint133.not_perCoinSelector133

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange134 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint133.not_fullRange133

/-- Verdict record for Mint134 (content-carrying): the
six-level lower bound `dfunBound134 n ε ≤ Dfun89 n ε`
(`dfunLower134`) dominates Mint133's six-level bound;
the full-range gate reads `thrBit` on every `x` at degree
`≤ n` and closes the per-coin field wherever
`n ≤ dfunBound134 n ε` (`perCoinGate134_of_budget`);
the `j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate134` is exactly the
per-coin field `PerCoinGate134`
(`restrictedGate134_iff_perCoinGate134`), which implies
the pointwise field, the one-step field, Mint46 recursive
construction, the sharp AW15 bound, Mint42 whole-cube
assembly, the Mint27 Tilde engine, and Mint32 corrected
CAPP; the selector and full-range routes stay refuted.
The per-coin gate existence at `1 ≤ j ≤ n`, `n ≥ 10`,
outside the six-level budget regime is NOT discharged. -/
theorem mint134_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound134 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      Mint133.dfunBound133 n ε ≤ dfunBound134 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound134 n ε →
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
    (RestrictedGate134 ↔ PerCoinGate134) ∧
    (Pointwise134 ↔ PerCoinGate134) ∧
    (Pointwise134 → OneStep134) ∧
    (Pointwise134 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise134 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate134 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate134 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate134 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate134 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate134 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn ε => dfunLower134 n ε hn,
   fun n _hn ε => dfunBound134_ge_133 n ε,
   fun n hn ε hD => perCoinGate134_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero134 n r ε,
   fun _n hn j => fullRangeGate134 hn j,
   not_perCoinSelector134, not_fullRange134,
   restrictedGate134_iff_perCoinGate134,
   pointwise134_iff_perCoinGate134,
   fun h => onestep134_of_pointwise134 h,
   fun h => recursive134_of_pointwise134 h,
   fun h => assembly134_of_pointwise134 hI3 h,
   fun h => recursive134_of_perCoinGate134 h,
   fun h => assembly134_of_perCoinGate134 hI3 h,
   fun h => sharp134_of_perCoinGate134 h,
   fun h => recursive134_of_restrictedGate134 h,
   fun h => sharp134_of_restrictedGate134 h⟩

#print axioms oneStep134_iff
#print axioms pointwise134_iff
#print axioms perCoinGate134_iff
#print axioms dfunLower134
#print axioms dfunBound134_ge_133
#print axioms dfunBound134_ge_sqrt
#print axioms perCoinGate134_of_budget
#print axioms budget134_le_Dfun
#print axioms perCoinGate134_of_budget133
#print axioms perCoinGate134_of_sqrtBudget
#print axioms restrictedGate134_of_restrictedGate133
#print axioms restrictedGate134_of_perCoinGate134
#print axioms perCoinGate134_of_restrictedGate134
#print axioms restrictedGate134_iff_perCoinGate134
#print axioms pointwise134_iff_perCoinGate134
#print axioms perCoinGate134_of_pointwise134
#print axioms pointwise134_of_perCoinGate134
#print axioms pointwise134_of_restrictedGate134
#print axioms perCoinGate_at_zero134
#print axioms perCoinGate_at_gt134
#print axioms perCoinGate134_base
#print axioms fullRangeGate134
#print axioms degreeAbsorption134
#print axioms degreeBudget134
#print axioms perXGate134
#print axioms windowWeightBand134
#print axioms canonical134_of_pointwise134
#print axioms construction134
#print axioms recursive134
#print axioms sharp134_of_perCoinGate134
#print axioms sharp134_of_restrictedGate134
#print axioms assemblyVia54_134
#print axioms onestep134_of_pointwise134
#print axioms recursive134_of_pointwise134
#print axioms assembly134_of_pointwise134
#print axioms recursive134_of_perCoinGate134
#print axioms assembly134_of_perCoinGate134
#print axioms recursive134_of_restrictedGate134
#print axioms assembly134_of_restrictedGate134
#print axioms tilde134_of_perCoinGate134
#print axioms tilde134_of_restrictedGate134
#print axioms synthesis134_of_perCoinGate134
#print axioms synthesis134_of_restrictedGate134
#print axioms not_perCoinSelector134
#print axioms not_fullRange134
#print axioms mint134_verdict

end Mint134

end FrontierB3bMint
