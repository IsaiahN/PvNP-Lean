/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_133
  (`RestrictedGate132` attempt — the per-coin gate existence for
  middle thresholds `1≤j≤n`, `n≥10`, outside the four-level budget;
  the last direct-AW15 analytic residue):

  Mint132 isolated `RestrictedGate132` (≡ `PerCoinGate132` ≡
  `Pointwise126`) and discharged it at `j = 0`, at `j > n`,
  below `n = 10`, and in the explicit four-level budget regime
  `n ≤ dfunBound132 n ε`.  This mint attacks `RestrictedGate132`
  again, strengthens the explicit budget to a five-level bound,
  and re-isolates the exact minimal residue as one named field,
  `RestrictedGate133` (≡ `PerCoinGate133`):

  * THE FIVE-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower133` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
    9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
    27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
    81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`
    for `n ≥ 100000`,
    directly from `Mint89.Dfun89_eq_ge` four times plus
    `dfunLower129` at the sub-step
    `((((n/10)/10)/10)/10, (((ε/4)/4)/4)/4)`
    (with `(((n/10)/10)/10)/10 = n/10000`).  Below
    `n = 100000` the bound is Mint132's four-level
    `dfunBound132` (`dfunLower132`).  Hence
    `perCoinGate133_of_budget`: wherever
    `n ≤ dfunBound133 n ε` the full-range gate
    (degree `≤ n`) witnesses the per-coin gate for every coin
    — a strictly stronger checkable sufficient condition than
    Mint132's four-level budget when `n ≥ 100000`
    (`dfunBound133_ge_132`).
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate133` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound133 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree `≤ Dfun89 n ε`
    reading `thrBit j x` on every window-good `x` for that
    coin (window at `ε/2`).  Proved below
    (`restrictedGate133_iff_perCoinGate133`) to be *exactly*
    `PerCoinGate133`: forward is specialization; backward is
    a case split over the discharged regimes (`j = 0`
    constant gate, `j > n` zero gate, the five-level
    budget regime, and `RestrictedGate133` itself) — so the
    residue is the middle thresholds at large `n`, outside
    the strengthened budget, no more and no less.  The
    monotone bridge `restrictedGate133_of_restrictedGate132`
    records that the five-level regime covers Mint132's.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate133 → PerCoinGate133 → Pointwise133 →
    OneStep133 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate133` (≡ `PerCoinGate133` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint132

namespace FrontierB3bMint

open Filter Classical

namespace Mint133

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint132's `OneStep132`. -/
def OneStep133 : Prop :=
  Mint132.OneStep132

/-- DISCHARGED: `OneStep133` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep133_iff :
    OneStep133 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint132.oneStep132_iff

/-- The pointwise field attempted here: Mint132's `Pointwise132`. -/
def Pointwise133 : Prop :=
  Mint132.Pointwise132

/-- DISCHARGED: `Pointwise133` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise133_iff :
    Pointwise133 ↔ Mint112.PointwiseOnWindow112 :=
  Mint132.pointwise132_iff

/-- The per-coin field attempted here: Mint132's `PerCoinGate132`. -/
def PerCoinGate133 : Prop :=
  Mint132.PerCoinGate132

/-- DISCHARGED: `PerCoinGate133` is definitionally
Mint132's `PerCoinGate132`. -/
theorem perCoinGate133_iff :
    PerCoinGate133 ↔ Mint132.PerCoinGate132 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate133` is Mint132's `PerCoinGate132`. -/
theorem perCoinGate133_eq_132 :
    PerCoinGate133 = Mint132.PerCoinGate132 :=
  rfl

/-! ## The five-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The five-level explicit lower bound on `Dfun89`: for
`n ≥ 100000`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`; otherwise
Mint132's four-level `dfunBound132 n ε`.  The
`3·`/`9·`/`27·`/`81·` factors are `Dfun89`'s own recurrence
coefficients, so this is the best explicit bound obtained
by unrolling four steps. -/
noncomputable def dfunBound133 (n : Nat) (ε : ℝ) : Nat :=
  if 100000 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30))) +
      9 * Nat.ceil (Real.sqrt (((n / 100 : Nat) : ℝ) * (Real.log (1 / ((ε / 4) / 4)) + 30))) +
      27 * Nat.ceil (Real.sqrt (((n / 1000 : Nat) : ℝ) * (Real.log (1 / (((ε / 4) / 4) / 4)) + 30))) +
      81 * Nat.ceil (Real.sqrt (((n / 10000 : Nat) : ℝ) * (Real.log (1 / ((((ε / 4) / 4) / 4) / 4)) + 30)))
  else
    Mint132.dfunBound132 n ε

/-- DISCHARGED, NEW in this mint (five-level lower bound on
`Dfun89`): `dfunBound133 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 100000` all unrolling steps apply:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√…⌉`,
`Dfun89 (n/10) (ε/4) = 3·Dfun89 ((n/10)/10) ((ε/4)/4) +
⌈√((n/10)·(ln(1/(ε/4))+30))⌉`,
`Dfun89 ((n/10)/10) ((ε/4)/4) =
3·Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) +
⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉`,
`Dfun89 (((n/10)/10)/10) (((ε/4)/4)/4) =
3·Dfun89 ((((n/10)/10)/10)/10) ((((ε/4)/4)/4)/4) +
⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉`, with
`Dfun89 ((((n/10)/10)/10)/10) ((((ε/4)/4)/4)/4) ≥
⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`
(`dfunLower129` at
`((((n/10)/10)/10)/10, (((ε/4)/4)/4)/4)`, using
`(((n/10)/10)/10)/10 = n/10000`); below `100000` this is
`dfunLower132` directly. -/
theorem dfunLower133 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound133 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h100000 : 100000 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h10sub2 : 10 ≤ (n / 10) / 10 := by omega
    have h10sub3 : 10 ≤ ((n / 10) / 10) / 10 := by omega
    have h10sub4 : 10 ≤ (((n / 10) / 10) / 10) / 10 := by omega
    have hdiv : (n / 10) / 10 = n / 100 := by omega
    have hdiv2 : ((n / 10) / 10) / 10 = n / 1000 := by omega
    have hdiv3 : (((n / 10) / 10) / 10) / 10 = n / 10000 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint89.Dfun89_eq_ge (n / 10) (ε / 4) h10sub
    have h3 := Mint89.Dfun89_eq_ge ((n / 10) / 10) ((ε / 4) / 4) h10sub2
    have h4 := Mint89.Dfun89_eq_ge (((n / 10) / 10) / 10) (((ε / 4) / 4) / 4) h10sub3
    have h5 := Mint129.dfunLower129 ((((n / 10) / 10) / 10) / 10) ((((ε / 4) / 4) / 4) / 4) h10sub4
    rw [hdiv3] at h4 h5
    rw [hdiv2] at h3 h4
    rw [hdiv] at h2 h3
    unfold dfunBound133
    split_ifs
    · omega
  · unfold dfunBound133
    split_ifs
    exact Mint132.dfunLower132 n ε hn

/-- DISCHARGED (the five-level bound dominates Mint132's
four-level bound): `dfunBound133 n ε ≥ dfunBound132 n ε` for
every `(n, ε)` — the extra `27·⌈√(…)⌉` summand is
nonnegative, strict improvement for `n ≥ 100000`. -/
theorem dfunBound133_ge_132 (n : Nat) (ε : ℝ) :
    Mint132.dfunBound132 n ε ≤ dfunBound133 n ε := by
  unfold dfunBound133 Mint132.dfunBound132
  split_ifs <;> omega

/-- DISCHARGED (the five-level bound dominates Mint129's
single-level `√` bound): `dfunBound133 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound133_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound133 n ε :=
  le_trans (Mint132.dfunBound132_ge_sqrt n ε) (dfunBound133_ge_132 n ε)

/-- DISCHARGED, NEW in this mint (the five-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound133 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound133 n ε ≤ Dfun89 n ε`
(`dfunLower133`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint132's four-level budget when `n ≥ 100000`. -/
theorem perCoinGate133_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound133 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint132.fullRangeGate132 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower133 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the five-level budget gives Mint132's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem budget133_le_Dfun (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound133 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower133 n ε hn)

/-- DISCHARGED, NEW in this mint (the five-level budget
recovers Mint132's four-level budget regime): wherever
`n ≤ dfunBound132 n ε`, the per-coin gate exists for
every coin — by `dfunBound133_ge_132` and
`perCoinGate133_of_budget`. -/
theorem perCoinGate133_of_budget132 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint132.dfunBound132 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate133_of_budget n hn ε (le_trans hD (dfunBound133_ge_132 n ε))

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the five-level bound since it dominates it). -/
theorem perCoinGate133_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate133_of_budget n hn ε (le_trans hD (dfunBound133_ge_sqrt n ε))

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate133` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
five-level budget (`dfunBound133 n ε < n`).  Shown below
to be exactly `PerCoinGate133`. -/
def RestrictedGate133 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound133 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (monotone bridge): Mint132's narrowed field
implies this mint's — the five-level outside-budget
hypothesis `dfunBound133 n ε < n` entails
`dfunBound132 n ε < n` (`dfunBound133_ge_132`), so
Mint132's field applies.  The five-level regime is a
strictly wider discharged region. -/
theorem restrictedGate133_of_restrictedGate132
    (h : Mint132.RestrictedGate132) :
    RestrictedGate133 := by
  intro n ε hn hε0 hε4 hB r j hj1 hjn
  apply h n ε hn hε0 hε4 _ r j hj1 hjn
  linarith [dfunBound133_ge_132 n ε]

/-- DISCHARGED (forward): `PerCoinGate133` implies the
restricted field — specialization. -/
theorem restrictedGate133_of_perCoinGate133 (h : PerCoinGate133) :
    RestrictedGate133 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint132's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound133 n ε` (five-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound133 n ε < n`
(the restricted field itself). -/
theorem perCoinGate133_of_restrictedGate133 (h : RestrictedGate133) :
    PerCoinGate133 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint132.perCoinGate_at_zero132 n r ε
  · by_cases hjn : n < j
    · exact Mint132.perCoinGate_at_gt132 hjn r ε
    · by_cases hB : n ≤ dfunBound133 n ε
      · exact perCoinGate133_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate133` is `PerCoinGate133`, no more and
no less. -/
theorem restrictedGate133_iff_perCoinGate133 :
    RestrictedGate133 ↔ PerCoinGate133 :=
  ⟨perCoinGate133_of_restrictedGate133,
   restrictedGate133_of_perCoinGate133⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint132's exact equivalence by application. -/
theorem pointwise133_iff_perCoinGate133 :
    Pointwise133 ↔ PerCoinGate133 :=
  Mint132.pointwise132_iff_perCoinGate132

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint132 by application. -/
theorem perCoinGate133_of_pointwise133 (h : Pointwise133) :
    PerCoinGate133 :=
  Mint132.perCoinGate132_of_pointwise132 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint132 by application. -/
theorem pointwise133_of_perCoinGate133 (h : PerCoinGate133) :
    Pointwise133 :=
  Mint132.pointwise132_of_perCoinGate132 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise133_of_restrictedGate133 (h : RestrictedGate133) :
    Pointwise133 :=
  pointwise133_of_perCoinGate133 (perCoinGate133_of_restrictedGate133 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED (the `j = 0` constant gate, Mint132). -/
theorem perCoinGate_at_zero133 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint132.perCoinGate_at_zero132 n r ε

/-- DISCHARGED (the `j > n` zero gate, via Mint132). -/
theorem perCoinGate_at_gt133 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint132.perCoinGate_at_gt132 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, via Mint132). -/
theorem perCoinGate133_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint132.perCoinGate132_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, via Mint132): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate133 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint132.fullRangeGate132 hn j

/-- DISCHARGED (degree absorption into `Dfun89`, Mint132). -/
theorem degreeAbsorption133 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint132.degreeAbsorption132 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint132). -/
theorem degreeBudget133 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint132.degreeBudget132 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint132). -/
theorem perXGate133 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint132.perXGate132 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint132). -/
theorem windowWeightBand133 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint132.windowWeightBand132 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical133_of_pointwise133 (h : Pointwise133) :
    Mint111.CanonicalComposed111 :=
  Mint132.canonical132_of_pointwise132 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction133 (hstep : OneStep133) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint132.construction132 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive133 (hstep : OneStep133) :
    Mint46.AW15_RecursiveConstruction :=
  Mint132.recursive132 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint132, via Mint73). -/
theorem sharp133_of_perCoinGate133 (h : PerCoinGate133) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint132.sharp132_of_perCoinGate132 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp133_of_restrictedGate133 (h : RestrictedGate133) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp133_of_perCoinGate133 (perCoinGate133_of_restrictedGate133 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_133 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep133) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint132.assemblyVia54_132 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep133_of_pointwise133 (h : Pointwise133) :
    OneStep133 :=
  Mint132.onestep132_of_pointwise132 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive133_of_pointwise133 (h : Pointwise133) :
    Mint46.AW15_RecursiveConstruction :=
  Mint132.recursive132_of_pointwise132 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly133_of_pointwise133 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise133) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint132.assembly132_of_pointwise132 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise133`). -/
theorem recursive133_of_perCoinGate133 (h : PerCoinGate133) :
    Mint46.AW15_RecursiveConstruction :=
  Mint132.recursive132_of_perCoinGate132 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise133`). -/
theorem assembly133_of_perCoinGate133 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate133) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint132.assembly132_of_perCoinGate132 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive133_of_restrictedGate133 (h : RestrictedGate133) :
    Mint46.AW15_RecursiveConstruction :=
  recursive133_of_perCoinGate133 (perCoinGate133_of_restrictedGate133 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly133_of_restrictedGate133 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate133) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly133_of_perCoinGate133 hI3 (perCoinGate133_of_restrictedGate133 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde133_of_perCoinGate133 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate133) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint132.tilde132_of_perCoinGate132 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde133_of_restrictedGate133 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate133) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint132.tilde132_of_perCoinGate132 hγ (perCoinGate133_of_restrictedGate133 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis133_of_perCoinGate133 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate133) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint132.synthesis132_of_perCoinGate132 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis133_of_restrictedGate133 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate133) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint132.synthesis132_of_perCoinGate132 hε0 hε1 hγ0 hγ W0
    (perCoinGate133_of_restrictedGate133 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector133 : ¬ Mint126.PerCoinSelector126 :=
  Mint132.not_perCoinSelector132

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange133 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint132.not_fullRange132

/-- Verdict record for Mint133 (content-carrying): the
five-level lower bound `dfunBound133 n ε ≤ Dfun89 n ε`
(`dfunLower133`) dominates Mint132's four-level bound;
the full-range gate reads `thrBit` on every `x` at degree
`≤ n` and closes the per-coin field wherever
`n ≤ dfunBound133 n ε` (`perCoinGate133_of_budget`);
the `j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate133` is exactly the
per-coin field `PerCoinGate133`
(`restrictedGate133_iff_perCoinGate133`), which implies
the pointwise field, the one-step field, Mint46 recursive
construction, the sharp AW15 bound, Mint42 whole-cube
assembly, the Mint27 Tilde engine, and Mint32 corrected
CAPP; the selector and full-range routes stay refuted.
The per-coin gate existence at `1 ≤ j ≤ n`, `n ≥ 10`,
outside the five-level budget regime is NOT discharged. -/
theorem mint133_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound133 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      Mint132.dfunBound132 n ε ≤ dfunBound133 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound133 n ε →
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
    (RestrictedGate133 ↔ PerCoinGate133) ∧
    (Pointwise133 ↔ PerCoinGate133) ∧
    (Pointwise133 → OneStep133) ∧
    (Pointwise133 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise133 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate133 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate133 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate133 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate133 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate133 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn ε => dfunLower133 n ε hn,
   fun n _hn ε => dfunBound133_ge_132 n ε,
   fun n hn ε hD => perCoinGate133_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero133 n r ε,
   fun _n hn j => fullRangeGate133 hn j,
   not_perCoinSelector133, not_fullRange133,
   restrictedGate133_iff_perCoinGate133,
   pointwise133_iff_perCoinGate133,
   fun h => onestep133_of_pointwise133 h,
   fun h => recursive133_of_pointwise133 h,
   fun h => assembly133_of_pointwise133 hI3 h,
   fun h => recursive133_of_perCoinGate133 h,
   fun h => assembly133_of_perCoinGate133 hI3 h,
   fun h => sharp133_of_perCoinGate133 h,
   fun h => recursive133_of_restrictedGate133 h,
   fun h => sharp133_of_restrictedGate133 h⟩

#print axioms oneStep133_iff
#print axioms pointwise133_iff
#print axioms perCoinGate133_iff
#print axioms dfunLower133
#print axioms dfunBound133_ge_132
#print axioms dfunBound133_ge_sqrt
#print axioms perCoinGate133_of_budget
#print axioms budget133_le_Dfun
#print axioms perCoinGate133_of_budget132
#print axioms perCoinGate133_of_sqrtBudget
#print axioms restrictedGate133_of_restrictedGate132
#print axioms restrictedGate133_of_perCoinGate133
#print axioms perCoinGate133_of_restrictedGate133
#print axioms restrictedGate133_iff_perCoinGate133
#print axioms pointwise133_iff_perCoinGate133
#print axioms perCoinGate133_of_pointwise133
#print axioms pointwise133_of_perCoinGate133
#print axioms pointwise133_of_restrictedGate133
#print axioms perCoinGate_at_zero133
#print axioms perCoinGate_at_gt133
#print axioms perCoinGate133_base
#print axioms fullRangeGate133
#print axioms degreeAbsorption133
#print axioms degreeBudget133
#print axioms perXGate133
#print axioms windowWeightBand133
#print axioms canonical133_of_pointwise133
#print axioms construction133
#print axioms recursive133
#print axioms sharp133_of_perCoinGate133
#print axioms sharp133_of_restrictedGate133
#print axioms assemblyVia54_133
#print axioms onestep133_of_pointwise133
#print axioms recursive133_of_pointwise133
#print axioms assembly133_of_pointwise133
#print axioms recursive133_of_perCoinGate133
#print axioms assembly133_of_perCoinGate133
#print axioms recursive133_of_restrictedGate133
#print axioms assembly133_of_restrictedGate133
#print axioms tilde133_of_perCoinGate133
#print axioms tilde133_of_restrictedGate133
#print axioms synthesis133_of_perCoinGate133
#print axioms synthesis133_of_restrictedGate133
#print axioms not_perCoinSelector133
#print axioms not_fullRange133
#print axioms mint133_verdict

end Mint133

end FrontierB3bMint
