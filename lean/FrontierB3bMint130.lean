/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_130
  (`PerCoinGate129` attempt — the per-coin gate existence, the
  last direct-AW15 analytic residue):

  Mint129 isolated `PerCoinGate129` (≡ `PerCoinGate128` ≡
  `Pointwise129` ≡ `Pointwise126`) and discharged it at
  `j = 0`, at `j > n`, below `n = 10`, and in the explicit
  `√`-budget regime `n ≤ ⌈√(n·(ln(1/ε)+30))⌉`.  This mint
  attacks `PerCoinGate129` again, strengthens the explicit
  budget to a two-level bound, and narrows the residue to
  its exact minimal form — one named field,
  `RestrictedGate130` (≡ `PerCoinGate129`):

  * THE TWO-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower130` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉` for `n ≥ 100`, directly
    from `Mint89.Dfun89_eq_ge` plus `dfunLower129` at the
    sub-step `(n/10, ε/4)`.  Below `n = 100` the bound is
    Mint129's single-level `⌈√(n·(ln(1/ε)+30))⌉`
    (`dfunBound130`).  Hence `perCoinGate130_of_budget`:
    wherever `n ≤ dfunBound130 n ε` the full-range gate
    (degree `≤ n`) witnesses the per-coin gate for every
    coin — a strictly stronger checkable sufficient
    condition than Mint129's `√`-budget when `n ≥ 100`.
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate130` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound130 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree
    `≤ Dfun89 n ε` reading `thrBit j x` on every
    window-good `x` for that coin (window at `ε/2`).
    Proved below (`restrictedGate130_iff_perCoinGate130`)
    to be *exactly* `PerCoinGate129`: the forward
    direction is specialization; the backward direction
    is a case split over the discharged regimes
    (`j = 0` constant gate, `j > n` zero gate, the
    two-level budget regime, and `RestrictedGate130`
    itself) — so the residue is the middle thresholds
    at large `n`, outside the strengthened budget, no
    more and no less.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate130 → PerCoinGate129 → Pointwise130 →
    OneStep130 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate130` (≡ `PerCoinGate129` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint129

namespace FrontierB3bMint

open Filter Classical

namespace Mint130

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint129's `OneStep129`. -/
def OneStep130 : Prop :=
  Mint129.OneStep129

/-- DISCHARGED: `OneStep130` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep130_iff :
    OneStep130 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint129.oneStep129_iff

/-- The pointwise field attempted here: Mint129's `Pointwise129`. -/
def Pointwise130 : Prop :=
  Mint129.Pointwise129

/-- DISCHARGED: `Pointwise130` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise130_iff :
    Pointwise130 ↔ Mint112.PointwiseOnWindow112 :=
  Mint129.pointwise129_iff

/-- The per-coin field attempted here: Mint129's `PerCoinGate129`. -/
def PerCoinGate130 : Prop :=
  Mint129.PerCoinGate129

/-- DISCHARGED: `PerCoinGate130` is definitionally
Mint129's `PerCoinGate129`. -/
theorem perCoinGate130_iff :
    PerCoinGate130 ↔ Mint129.PerCoinGate129 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate130` is Mint129's `PerCoinGate129`. -/
theorem perCoinGate130_eq_129 :
    PerCoinGate130 = Mint129.PerCoinGate129 :=
  rfl

/-! ## The two-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The two-level explicit lower bound on `Dfun89`: for
`n ≥ 100`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉`; otherwise the
single-level `⌈√(n·(ln(1/ε)+30))⌉`.  The `3·` factor is
`Dfun89`'s own recurrence coefficient, so this is the
best explicit bound obtained by unrolling one step. -/
noncomputable def dfunBound130 (n : Nat) (ε : ℝ) : Nat :=
  if 100 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30)))
  else
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))

/-- DISCHARGED, NEW in this mint (two-level lower bound on
`Dfun89`): `dfunBound130 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 100` both unrolling steps apply:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√…⌉` and
`Dfun89 (n/10) (ε/4) ≥ ⌈√((n/10)·(ln(1/(ε/4))+30))⌉`
(`dfunLower129` at `(n/10, ε/4)`); below `100` this is
`dfunLower129` directly. -/
theorem dfunLower130 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound130 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h100 : 100 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint129.dfunLower129 (n / 10) (ε / 4) h10sub
    unfold dfunBound130
    split_ifs
    · omega
  · have h1 := Mint129.dfunLower129 n ε hn
    unfold dfunBound130
    split_ifs
    · omega

/-- DISCHARGED, NEW in this mint (the two-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound130 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound130 n ε ≤ Dfun89 n ε`
(`dfunLower130`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint129's `√`-budget when `n ≥ 100` (the extra
`3·⌈√((n/10)·…)⌉` summand is nonnegative). -/
theorem perCoinGate130_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound130 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint129.fullRangeGate129 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower130 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the two-level budget implies Mint129's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem fullRangeBudget130_of_bound (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound130 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower130 n ε hn)

/-- DISCHARGED (the two-level bound dominates Mint129's
single-level bound): `dfunBound130 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound130_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound130 n ε := by
  unfold dfunBound130
  split_ifs
  · omega
  · omega

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate130` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
two-level budget (`dfunBound130 n ε < n`).  Shown below
to be exactly `PerCoinGate129`. -/
def RestrictedGate130 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound130 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (forward): `PerCoinGate130` implies the
restricted field — specialization. -/
theorem restrictedGate130_of_perCoinGate130 (h : PerCoinGate130) :
    RestrictedGate130 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint129's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound130 n ε` (two-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound130 n ε < n`
(the restricted field itself). -/
theorem perCoinGate130_of_restrictedGate130 (h : RestrictedGate130) :
    PerCoinGate130 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint129.perCoinGate_at_zero129 n r ε
  · by_cases hjn : n < j
    · exact Mint129.perCoinGate_at_gt129 hjn r ε
    · by_cases hB : n ≤ dfunBound130 n ε
      · exact perCoinGate130_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate130` is `PerCoinGate129`, no more and
no less. -/
theorem restrictedGate130_iff_perCoinGate130 :
    RestrictedGate130 ↔ PerCoinGate130 :=
  ⟨perCoinGate130_of_restrictedGate130,
   restrictedGate130_of_perCoinGate130⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint129's exact equivalence by application. -/
theorem pointwise130_iff_perCoinGate130 :
    Pointwise130 ↔ PerCoinGate130 :=
  Mint129.pointwise129_iff_perCoinGate129

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint129 by application. -/
theorem perCoinGate130_of_pointwise130 (h : Pointwise130) :
    PerCoinGate130 :=
  Mint129.perCoinGate129_of_pointwise129 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint129 by application. -/
theorem pointwise130_of_perCoinGate130 (h : PerCoinGate130) :
    Pointwise130 :=
  Mint129.pointwise129_of_perCoinGate129 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise130_of_restrictedGate130 (h : RestrictedGate130) :
    Pointwise130 :=
  pointwise130_of_perCoinGate130 (perCoinGate130_of_restrictedGate130 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED, NEW in Mint129 (the `j = 0` constant gate):
`thrBit 0 x = 1` on every `x`, read by the degree-`0`
constant-`1` gate. -/
theorem perCoinGate_at_zero130 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint129.perCoinGate_at_zero129 n r ε

/-- DISCHARGED (the `j > n` zero gate, Mint129). -/
theorem perCoinGate_at_gt130 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint129.perCoinGate_at_gt129 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, Mint129). -/
theorem perCoinGate130_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint129.perCoinGate129_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, Mint129): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate130 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint129.fullRangeGate129 hn j

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the two-level bound since it dominates it). -/
theorem perCoinGate130_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate130_of_budget n hn ε (le_trans hD (dfunBound130_ge_sqrt n ε))

/-- DISCHARGED (degree absorption into `Dfun89`, Mint129). -/
theorem degreeAbsorption130 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint129.degreeAbsorption129 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint129). -/
theorem degreeBudget130 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint129.degreeBudget129 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint129): wrong shape
for the per-coin field — its window position moves with
`x` through the sampled mean. -/
theorem perXGate130 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint129.perXGate129 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint129). -/
theorem windowWeightBand130 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint129.windowWeightBand129 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical130_of_pointwise130 (h : Pointwise130) :
    Mint111.CanonicalComposed111 :=
  Mint129.canonical129_of_pointwise129 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction130 (hstep : OneStep130) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint129.construction129 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive130 (hstep : OneStep130) :
    Mint46.AW15_RecursiveConstruction :=
  Mint129.recursive129 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint129, via Mint73). -/
theorem sharp130_of_perCoinGate130 (h : PerCoinGate130) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint129.sharp129_of_perCoinGate129 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp130_of_restrictedGate130 (h : RestrictedGate130) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp130_of_perCoinGate130 (perCoinGate130_of_restrictedGate130 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_130 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep130) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint129.assemblyVia54_129 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep130_of_pointwise130 (h : Pointwise130) :
    OneStep130 :=
  Mint129.onestep129_of_pointwise129 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive130_of_pointwise130 (h : Pointwise130) :
    Mint46.AW15_RecursiveConstruction :=
  Mint129.recursive129_of_pointwise129 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly130_of_pointwise130 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise130) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint129.assembly129_of_pointwise129 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise130`). -/
theorem recursive130_of_perCoinGate130 (h : PerCoinGate130) :
    Mint46.AW15_RecursiveConstruction :=
  Mint129.recursive129_of_perCoinGate129 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise130`). -/
theorem assembly130_of_perCoinGate130 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate130) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint129.assembly129_of_perCoinGate129 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive130_of_restrictedGate130 (h : RestrictedGate130) :
    Mint46.AW15_RecursiveConstruction :=
  recursive130_of_perCoinGate130 (perCoinGate130_of_restrictedGate130 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly130_of_restrictedGate130 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate130) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly130_of_perCoinGate130 hI3 (perCoinGate130_of_restrictedGate130 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde130_of_perCoinGate130 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate130) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint129.tilde129_of_perCoinGate129 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde130_of_restrictedGate130 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate130) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (recursive130_of_restrictedGate130 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis130_of_perCoinGate130 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate130) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint129.synthesis129_of_perCoinGate129 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis130_of_restrictedGate130 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate130) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (recursive130_of_restrictedGate130 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector130 : ¬ Mint126.PerCoinSelector126 :=
  Mint129.not_perCoinSelector129

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange130 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint129.not_fullRange129

/-- Verdict record for Mint130 (content-carrying): the
two-level lower bound `dfunBound130 n ε ≤ Dfun89 n ε`
(`dfunLower130`) dominates the `√` bound; the full-range
gate reads `thrBit` on every `x` at degree `≤ n` and
closes the per-coin field wherever
`n ≤ dfunBound130 n ε` (`perCoinGate130_of_budget`);
the `j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate130` is exactly the
per-coin field `PerCoinGate130` (`restrictedGate130_iff_perCoinGate130`),
which implies the pointwise field, the one-step field,
Mint46 recursive construction, the sharp AW15 bound,
Mint42 whole-cube assembly, the Mint27 Tilde engine,
and Mint32 corrected CAPP; the selector and full-range
routes stay refuted.  The per-coin gate existence at
`1 ≤ j ≤ n`, `n ≥ 10`, outside the two-level budget
regime is NOT discharged. -/
theorem mint130_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound130 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound130 n ε →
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
    (RestrictedGate130 ↔ PerCoinGate130) ∧
    (Pointwise130 ↔ PerCoinGate130) ∧
    (Pointwise130 → OneStep130) ∧
    (Pointwise130 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise130 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate130 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate130 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate130 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate130 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate130 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn ε => dfunLower130 n ε hn,
   fun n hn ε hD => perCoinGate130_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero130 n r ε,
   fun _n hn j => fullRangeGate130 hn j,
   not_perCoinSelector130, not_fullRange130,
   restrictedGate130_iff_perCoinGate130,
   pointwise130_iff_perCoinGate130,
   fun h => onestep130_of_pointwise130 h,
   fun h => recursive130_of_pointwise130 h,
   fun h => assembly130_of_pointwise130 hI3 h,
   fun h => recursive130_of_perCoinGate130 h,
   fun h => assembly130_of_perCoinGate130 hI3 h,
   fun h => sharp130_of_perCoinGate130 h,
   fun h => recursive130_of_restrictedGate130 h,
   fun h => sharp130_of_restrictedGate130 h⟩

#print axioms oneStep130_iff
#print axioms pointwise130_iff
#print axioms perCoinGate130_iff
#print axioms dfunLower130
#print axioms perCoinGate130_of_budget
#print axioms fullRangeBudget130_of_bound
#print axioms dfunBound130_ge_sqrt
#print axioms restrictedGate130_of_perCoinGate130
#print axioms perCoinGate130_of_restrictedGate130
#print axioms restrictedGate130_iff_perCoinGate130
#print axioms pointwise130_iff_perCoinGate130
#print axioms perCoinGate130_of_pointwise130
#print axioms pointwise130_of_perCoinGate130
#print axioms pointwise130_of_restrictedGate130
#print axioms perCoinGate_at_zero130
#print axioms perCoinGate_at_gt130
#print axioms perCoinGate130_base
#print axioms fullRangeGate130
#print axioms perCoinGate130_of_sqrtBudget
#print axioms degreeAbsorption130
#print axioms degreeBudget130
#print axioms perXGate130
#print axioms windowWeightBand130
#print axioms canonical130_of_pointwise130
#print axioms construction130
#print axioms recursive130
#print axioms sharp130_of_perCoinGate130
#print axioms sharp130_of_restrictedGate130
#print axioms assemblyVia54_130
#print axioms onestep130_of_pointwise130
#print axioms recursive130_of_pointwise130
#print axioms assembly130_of_pointwise130
#print axioms recursive130_of_perCoinGate130
#print axioms assembly130_of_perCoinGate130
#print axioms recursive130_of_restrictedGate130
#print axioms assembly130_of_restrictedGate130
#print axioms tilde130_of_perCoinGate130
#print axioms tilde130_of_restrictedGate130
#print axioms synthesis130_of_perCoinGate130
#print axioms synthesis130_of_restrictedGate130
#print axioms not_perCoinSelector130
#print axioms not_fullRange130
#print axioms mint130_verdict

end Mint130

end FrontierB3bMint
