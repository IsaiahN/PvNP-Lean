/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_129
  (`PerCoinGate128` attempt — the per-coin gate existence, the
  last direct-AW15 analytic residue):

  Mint128 exhibited the full-range gate (Mint88's unrestricted
  engine over `[0, n+1)`, degree `≤ n`, reading `thrBit` on
  every `x`) and closed the per-coin field wherever the
  budget hypothesis `n ≤ Dfun89 n ε` is given.  This mint
  attacks `PerCoinGate128` again and discharges three more
  unconditional regimes plus the explicit numeric form of
  the full-range close, then isolates the exact remaining
  step as a single named field, `PerCoinGate129`
  (≡ `PerCoinGate128` ≡ `PerCoinGate127` ≡ `Pointwise126`):

  * THE `j = 0` CONSTANT GATE (DISCHARGED, NEW in-file):
    `thrBit 0 x = 1` on every `x` (`0 ≤ weight x`), read by
    the degree-`0` constant-`1` gate `⟨{∅}⟩` — one gate per
    coin, degree `0 ≤ Dfun89`, on every window-good `x`
    (indeed every `x`), for every `(n, ε)`, no budget
    hypothesis at all.  Dual to Mint128's `j > n` zero gate.
  * THE `j > n` ZERO GATE (DISCHARGED, carried shape):
    `thrBit j x = 0` for `n < j`, read by the zero gate of
    degree `≤ Dfun89` — one gate per coin on every
    window-good `x`.
  * THE EXPLICIT `√`-BUDGET REGIME (DISCHARGED, NEW in-file):
    `dfunLower129` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉` for
    `n ≥ 10`, directly from `Dfun89`'s defining equation
    (the recursion adds a nonnegative multiple).  Hence
    `perCoinGate129_of_sqrtBudget`: wherever the *explicit*
    inequality `n ≤ ⌈√(n·(ln(1/ε)+30))⌉` holds, the
    full-range gate (degree `≤ n`) has degree
    `≤ Dfun89 n ε` and witnesses the per-coin gate for
    every coin `r` — the budget hypothesis of Mint128
    with a concrete, checkable sufficient condition.
  * THE BASE REGIME `n < 10` (DISCHARGED, NEW in-file):
    `perCoinGate129_base` — for `0 < n < 10`,
    `Dfun89 n ε = n` (`Mint89.Dfun89_eq_lt`), so the
    full-range gate of degree `≤ n` is `Dfun89`-bounded
    and reads `thrBit` on every (hence every window-good)
    `x` for every coin.  The per-coin gate is fully
    discharged below `n = 10`.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (the field quantifies over `10 ≤ n`); the
    base/full-range gates need `0 < n` for the window.

  * THE NAMED MINIMAL REMAINDER (`PerCoinGate129`, NOT
    discharged): the per-coin gate existence — for every
    canonical coin `r` and threshold `j`, a gate of degree
    `≤ Dfun89 n ε` reading `thrBit j x` on every
    window-good `x` for that coin (window at `ε/2`).  It is
    exactly `Pointwise129` (Mint127/128's equivalence,
    carried in both directions), so the remaining step is
    the pointwise per-coin existence, no more and no less.
    The Mint54 composition (recursive → sharp bound →
    whole-cube assembly / Tilde / corrected CAPP) is
    discharged as a conditional on it, including the
    sharp bound and corrected CAPP for the first time
    at the per-coin field (Mint54 chain via Mint73).

  Verdict: PARTIAL with the single minimal named sub-field
  `PerCoinGate129` (≡ `PerCoinGate128` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint128

namespace FrontierB3bMint

open Filter Classical

namespace Mint129

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint128's `OneStep128`. -/
def OneStep129 : Prop :=
  Mint128.OneStep128

/-- DISCHARGED: `OneStep129` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep129_iff :
    OneStep129 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint128.oneStep128_iff

/-- The pointwise field attempted here: Mint128's `Pointwise128`. -/
def Pointwise129 : Prop :=
  Mint128.Pointwise128

/-- DISCHARGED: `Pointwise129` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise129_iff :
    Pointwise129 ↔ Mint112.PointwiseOnWindow112 :=
  Mint128.pointwise128_iff

/-- NAMED MINIMAL SUB-FIELD `PerCoinGate129` (NOT discharged):
the per-coin gate existence — Mint128's `PerCoinGate128`:
for every canonical coin `r` and threshold index `j`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Shown below
to be exactly `Pointwise129`. -/
def PerCoinGate129 : Prop :=
  Mint128.PerCoinGate128

/-- DISCHARGED: `PerCoinGate129` is definitionally
Mint128's `PerCoinGate128`. -/
theorem perCoinGate129_iff :
    PerCoinGate129 ↔ Mint128.PerCoinGate128 :=
  Iff.rfl

/-- DISCHARGED (the pointwise field equals the per-coin field):
Mint128's exact equivalence by application. -/
theorem pointwise129_iff_perCoinGate129 :
    Pointwise129 ↔ PerCoinGate129 :=
  Mint128.pointwise128_iff_perCoinGate128

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint128 by application. -/
theorem perCoinGate129_of_pointwise129 (h : Pointwise129) :
    PerCoinGate129 :=
  Mint128.perCoinGate128_of_pointwise128 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint128 by application. -/
theorem pointwise129_of_perCoinGate129 (h : PerCoinGate129) :
    Pointwise129 :=
  Mint128.pointwise128_of_perCoinGate128 h

/-! ## The `j = 0` constant gate (DISCHARGED, NEW in-file) -/

/-- DISCHARGED, NEW in this mint (the `j = 0` constant gate):
`thrBit 0 x = 1` on every `x` since `0 ≤ weight x`
(`Mint43.thrBit` unfolds to `if 0 ≤ weight x then 1 else 0`),
and the constant-`1` gate `⟨{∅}⟩` evaluates to `1` on
`oneHotVec x` (its sole monomial is `∅`) at degree `0`.
Hence the per-coin gate at `j = 0` exists unconditionally,
for every coin `r`, every `(n, ε)`, on every `x` — in
particular on every window-good `x` — with degree
`0 ≤ Dfun89 n ε`.  Dual to Mint128's `j > n` zero gate. -/
theorem perCoinGate_at_zero129 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x := by
  refine ⟨⟨{∅}⟩, fun s hs => ?_, fun x _ => ?_⟩
  · have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  · have hthr : Mint43.thrBit 0 x = 1 := by
      unfold Mint43.thrBit
      split_ifs
      · rfl
      · exfalso; omega
    have hev : (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) = 1 := by
      simp [PolyF2Gate.eval]
    rw [hev, hthr]

/-! ## The `j > n` zero gate (DISCHARGED, by application) -/

/-- DISCHARGED (the `j > n` zero gate, Mint128 by application):
`thrBit j x = 0` for `n < j`, read by the zero gate,
`Dfun89`-bounded for every coin. -/
theorem perCoinGate_at_gt129 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  ⟨⟨∅⟩, Mint128.zeroGateDeg128, fun x _ => Mint128.zeroGateReads128 hnj x⟩

/-! ## The full-range gate (DISCHARGED, by application) -/

/-- DISCHARGED (the full-range gate, Mint128 by application):
degree `≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate129 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint128.fullRangeGate128 hn j

/-- DISCHARGED (the conditional close, Mint128): wherever
`n ≤ Dfun89 n ε` the full-range gate witnesses the
per-coin gate for every coin `r`. -/
theorem perCoinGate129_of_fullRange (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint89.Dfun89 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint128.perCoinGate128_of_fullRange n hn ε hD

/-! ## The `Dfun89` lower bound + explicit `√`-budget regime
    (DISCHARGED, NEW in-file) -/

/-- DISCHARGED, NEW in this mint (lower bound on `Dfun89`):
for `n ≥ 10`, `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉`.  From the
defining equation `Mint89.Dfun89_eq_ge`:
`Dfun89 n ε = 3·Dfun89 (n/10) (ε/4) + ⌈√(n·(ln(1/ε)+30))⌉`,
and the first summand is a natural number, hence `≥ 0`.
(The library previously had only the *upper* closed form
`degreeBudget128`; this is the matching lower bound.) -/
theorem dfunLower129 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      Mint89.Dfun89 n ε := by
  have h := Mint89.Dfun89_eq_ge n ε hn
  omega

/-- DISCHARGED, NEW in this mint (the explicit `√`-budget
regime): wherever the concrete inequality
`n ≤ ⌈√(n·(ln(1/ε)+30))⌉` holds, the per-coin gate
exists for every coin `r` and threshold `j` — the
full-range gate has degree `≤ n ≤ ⌈√…⌉ ≤ Dfun89 n ε`
(`dfunLower129`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This replaces Mint128's
abstract budget hypothesis `n ≤ Dfun89 n ε` with a
checkable sufficient condition (e.g. in the regime where
`ln(1/ε) + 30` is large compared with `n`). -/
theorem perCoinGate129_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := fullRangeGate129 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower129 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the `√`-budget regime is the full-range
regime: `n ≤ ⌈√…⌉` is sufficient for Mint128's abstract
hypothesis `n ≤ Dfun89 n ε`). -/
theorem fullRangeBudget129_of_sqrt (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower129 n ε hn)

/-! ## The base regime `n < 10` (DISCHARGED, NEW in-file) -/

/-- DISCHARGED, NEW in this mint (the base regime): for
`0 < n < 10` the per-coin gate exists for every coin `r`
and threshold `j` — `Dfun89 n ε = n` (`Mint89.Dfun89_eq_lt`),
so the full-range gate of degree `≤ n` is `Dfun89`-bounded
and reads `thrBit` on every `x`, hence on every
window-good `x`.  (The per-coin field itself quantifies
over `10 ≤ n`; this discharges the same gate shape below
that cutoff, where the budget is exact rather than
asymptotic.) -/
theorem perCoinGate129_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := fullRangeGate129 hn0 j
  rw [Mint89.Dfun89_eq_lt n ε hn]
  exact ⟨G, hdeg, fun x _ => hread x⟩

/-- DISCHARGED (degree absorption into `Dfun89`, Mint128). -/
theorem degreeAbsorption129 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint128.degreeAbsorption128 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint128). -/
theorem degreeBudget129 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint128.degreeBudget128 n ε hε0 hε4

/-- DISCHARGED: the per-`x` gate (Mint128), wrong shape for
the per-coin field — its window position moves with `x`
through the sampled mean (`windowWeightBand129`). -/
theorem perXGate129 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint128.perXGate128 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint128): the sampled
mean lies strictly inside the two-sided band on a
window-good canonical coin, pinning why no per-coin-fixed
interpolated window is available in this loop. -/
theorem windowWeightBand129 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint128.windowWeightBand128 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical129_of_pointwise129 (h : Pointwise129) :
    Mint111.CanonicalComposed111 :=
  Mint128.canonical128_of_pointwise128 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction129 (hstep : OneStep129) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint128.construction128 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive129 (hstep : OneStep129) :
    Mint46.AW15_RecursiveConstruction :=
  Mint128.recursive128 hstep

/-- DISCHARGED (NEW at the per-coin field): the sharp AW15
`O(√(m ln 1/ε))` bound from the per-coin field (via the
Mint72 construction, Mint73). -/
theorem sharp129_of_perCoinGate129 (h : PerCoinGate129) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint73.sharp73_of_construction (construction129 (Mint128.onestep128_of_pointwise128 (pointwise129_of_perCoinGate129 h)))

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_129 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep129) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint128.assemblyVia54_128 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep129_of_pointwise129 (h : Pointwise129) :
    OneStep129 :=
  Mint128.onestep128_of_pointwise128 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive129_of_pointwise129 (h : Pointwise129) :
    Mint46.AW15_RecursiveConstruction :=
  Mint128.recursive128_of_pointwise128 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly129_of_pointwise129 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise129) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint128.assembly128_of_pointwise128 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise129`). -/
theorem recursive129_of_perCoinGate129 (h : PerCoinGate129) :
    Mint46.AW15_RecursiveConstruction :=
  Mint128.recursive128_of_perCoinGate128 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise129`). -/
theorem assembly129_of_perCoinGate129 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate129) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint128.assembly128_of_perCoinGate128 hI3 h

/-- DISCHARGED (NEW at the per-coin field): the Mint27 Tilde
engine from the per-coin field (Mint54 chain). -/
theorem tilde129_of_perCoinGate129 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate129) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (recursive129_of_perCoinGate129 h)

/-- DISCHARGED (NEW at the per-coin field): Mint32 corrected
CAPP from the per-coin field (Mint54 chain). -/
theorem synthesis129_of_perCoinGate129 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate129) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (recursive129_of_perCoinGate129 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector129 : ¬ Mint126.PerCoinSelector126 :=
  Mint128.not_perCoinSelector128

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange129 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint128.not_fullRange128

/-- Verdict record for Mint129 (content-carrying): the
`j = 0` constant gate reads `thrBit` on every `x` at
degree `0` (`perCoinGate_at_zero129`); the `j > n` zero
gate reads `thrBit` at degree `≤ Dfun89`; the full-range
gate reads `thrBit` on every `x` at degree `≤ n` and
closes the per-coin field wherever `n ≤ ⌈√(n·(ln(1/ε)+30))⌉`
(`perCoinGate129_of_sqrtBudget`, via the new lower bound
`dfunLower129`) and below `n = 10` (`perCoinGate129_base`);
the window-weight band holds unconditionally; `Pointwise129`
is exactly the per-coin field `PerCoinGate129`, which
implies the one-step field, Mint46 recursive construction,
the sharp AW15 bound, Mint42 whole-cube assembly, the
Mint27 Tilde engine, and Mint32 corrected CAPP; the
selector and full-range routes stay refuted.  The per-coin
gate existence at `1 ≤ j ≤ n`, `n ≥ 10`, outside the
`√`-budget regime is NOT discharged. -/
theorem mint129_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (ε : ℝ) (r : Fin (Mint111.RrCanon n)),
      ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit 0 x) ∧
    (∀ (n : Nat) (ε : ℝ) (_hn : 10 ≤ n),
      Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
        Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) →
      ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
        ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
          ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
            P.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn0 : 0 < n) (_hn : n < 10) (ε : ℝ),
      ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
        ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
          ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
            P.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 0 < n) (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
        ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (Pointwise129 ↔ PerCoinGate129) ∧
    (Pointwise129 → OneStep129) ∧
    (Pointwise129 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise129 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate129 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate129 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate129 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n ε r => perCoinGate_at_zero129 n r ε,
   fun n ε hn => dfunLower129 n ε hn,
   fun n hn ε hD => perCoinGate129_of_sqrtBudget n hn ε hD,
   fun n h0 hn ε => perCoinGate129_base n h0 hn ε,
   fun _n hn j => fullRangeGate129 hn j,
   not_perCoinSelector129, not_fullRange129,
   pointwise129_iff_perCoinGate129,
   fun h => onestep129_of_pointwise129 h,
   fun h => recursive129_of_pointwise129 h,
   fun h => assembly129_of_pointwise129 hI3 h,
   fun h => recursive129_of_perCoinGate129 h,
   fun h => assembly129_of_perCoinGate129 hI3 h,
   fun h => sharp129_of_perCoinGate129 h⟩

#print axioms oneStep129_iff
#print axioms pointwise129_iff
#print axioms perCoinGate129_iff
#print axioms pointwise129_iff_perCoinGate129
#print axioms perCoinGate129_of_pointwise129
#print axioms pointwise129_of_perCoinGate129
#print axioms perCoinGate_at_zero129
#print axioms perCoinGate_at_gt129
#print axioms fullRangeGate129
#print axioms perCoinGate129_of_fullRange
#print axioms dfunLower129
#print axioms perCoinGate129_of_sqrtBudget
#print axioms fullRangeBudget129_of_sqrt
#print axioms perCoinGate129_base
#print axioms degreeAbsorption129
#print axioms degreeBudget129
#print axioms perXGate129
#print axioms windowWeightBand129
#print axioms canonical129_of_pointwise129
#print axioms construction129
#print axioms recursive129
#print axioms sharp129_of_perCoinGate129
#print axioms assemblyVia54_129
#print axioms onestep129_of_pointwise129
#print axioms recursive129_of_pointwise129
#print axioms assembly129_of_pointwise129
#print axioms recursive129_of_perCoinGate129
#print axioms assembly129_of_perCoinGate129
#print axioms tilde129_of_perCoinGate129
#print axioms synthesis129_of_perCoinGate129
#print axioms not_perCoinSelector129
#print axioms not_fullRange129
#print axioms mint129_verdict

end Mint129

end FrontierB3bMint
