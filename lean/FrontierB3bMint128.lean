/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_128
  (`PerCoinGate127` attempt — the per-coin gate existence, the
  last direct-AW15 analytic residue):

  Mint127 reduced Mint126's single field `Pointwise126` to the
  exact equivalent `PerCoinGate127` — one `Dfun89`-bounded gate
  per canonical coin reading `thrBit` on every window-good `x`
  (window at `ε/2`).  This mint attacks the per-coin existence
  directly.  It discharges the full-range interpolation
  (a genuine per-coin-shaped gate: one gate reading `thrBit`
  on *every* `x`, hence on every window-good `x`) together with
  its degree obstruction, and isolates the exact remaining step
  as a single named field, `PerCoinGate128` (≡ `PerCoinGate127`
  ≡ `Pointwise128` ≡ `Pointwise127` ≡ `Pointwise126`):

  * THE FULL-RANGE GATE (DISCHARGED, NEW in this mint):
    `fullRangeGate128` — for every `n > 0` and threshold `j`,
    Mint88's unrestricted engine (`interpUnrestricted88`) over
    the full window `[0, n+1)` yields a gate of degree `≤ n`
    reading `thrBit j x` on *every* `x` (the window contains
    every weight since `weight x ≤ n` — `Mint78.weight_le78`).
    In particular the same gate serves every canonical coin
    `r`: it is a per-coin gate, and even a per-cube gate.
  * THE DEGREE OBSTRUCTION (DISCHARGED): the full-range gate
    has degree bound `n`, so it meets `PerCoinGate128` only
    where `n ≤ Dfun89 n ε`.  `fullRangeCloses128` discharges
    the conditional: at any `(n, ε)` with `n ≤ Dfun89 n ε`
    the full-range gate closes the per-coin field.  But
    `not_fullRange128` (Mint123) refutes
    `∀ n ε, n ≤ Dfun89 n ε` — so the full-range route in
    general overshoots the `Dfun89` budget, and the per-`x`
    gate (`perXGate128`, the Mint83 raw window + Mint88
    engine) cannot fix this: its window position depends on
    `x` through the sampled mean (`windowWeightBand128`).
    The residue therefore survives only via an `x`-independent
    gate per coin of degree `≤ Dfun89` — exhibited nowhere
    in this loop.  The selector route is refuted (Mint116),
    every `x`-independent mixture is `≤ 1/2` (Mint119/123/124).

  * THE NAMED MINIMAL REMAINDER (`PerCoinGate128`, NOT
    discharged): the per-coin gate existence — for every
    canonical coin `r` and threshold index `j`, a gate of
    degree `≤ Dfun89 n ε` reading `thrBit j x` on every
    window-good `x` for that coin.  Mint127's equivalence
    `Pointwise ≃ PerCoinGate` is carried here in both
    directions, so the remaining step is exactly the pointwise
    per-coin existence, no more and no less.

  * DEGREE ABSORPTION + MINT54 COMPOSITION (DISCHARGED, by
    application): Mint126/127's absorption/budget chain and
    the full `PerCoinGate → Pointwise → OneStep →` Mint72
    construction, Mint46 recursive, Mint42 assembly.

  Verdict: PARTIAL with the single minimal named sub-field
  `PerCoinGate128` (≡ `PerCoinGate127` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint127

namespace FrontierB3bMint

open Filter Classical

namespace Mint128

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint127's `OneStep127`. -/
def OneStep128 : Prop :=
  Mint127.OneStep127

/-- DISCHARGED: `OneStep128` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep128_iff :
    OneStep128 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint127.oneStep127_iff

/-- The pointwise field attempted here: Mint127's `Pointwise127`. -/
def Pointwise128 : Prop :=
  Mint127.Pointwise127

/-- DISCHARGED: `Pointwise128` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise128_iff :
    Pointwise128 ↔ Mint112.PointwiseOnWindow112 :=
  Mint127.pointwise127_iff

/-- NAMED MINIMAL SUB-FIELD `PerCoinGate128` (NOT discharged):
the per-coin gate existence — Mint127's `PerCoinGate127`:
for every canonical coin `r` and threshold index `j`, a gate
of degree `≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` for that coin (window at `ε/2`).  Shown below
to be exactly `Pointwise128`. -/
def PerCoinGate128 : Prop :=
  Mint127.PerCoinGate127

/-- DISCHARGED: `PerCoinGate128` is definitionally
Mint127's `PerCoinGate127`. -/
theorem perCoinGate128_iff :
    PerCoinGate128 ↔ Mint127.PerCoinGate127 :=
  Iff.rfl

/-- DISCHARGED (the pointwise field equals the per-coin field):
Mint127's exact equivalence by application. -/
theorem pointwise128_iff_perCoinGate128 :
    Pointwise128 ↔ PerCoinGate128 :=
  Mint127.pointwise127_iff_perCoinGate127

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint127 by application. -/
theorem perCoinGate128_of_pointwise128 (h : Pointwise128) :
    PerCoinGate128 :=
  Mint127.perCoinGate127_of_pointwise127 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint127 by application. -/
theorem pointwise128_of_perCoinGate128 (h : PerCoinGate128) :
    Pointwise128 :=
  Mint127.pointwise127_of_perCoinGate127 h

/-! ## The window-weight band (DISCHARGED, by application) -/

/-- DISCHARGED (the window-weight band, Mint127 by application):
on a window-good canonical coin the sampled mean lies strictly
inside the two-sided band; the position depends on `x` via
`(sampleWeight x σ)/s`, pinning why no per-coin-fixed window
exists. -/
theorem windowWeightBand128 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint127.windowWeightBand127 n x ε r h

/-! ## The per-`x` gate (DISCHARGED, by application) -/

/-- DISCHARGED (the per-`x` gate, Mint127 by application): for
each fixed window-good `(x, r)`, a gate of degree `< w` with
`(w:ℝ) < 2·δ·n + 2` reading `thrBit j x` on `x`.  Wrong shape
for the per-coin field: its window moves with `x`. -/
theorem perXGate128 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint127.perXGate127 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the conditional degree step, Mint127 by
application): if the window width bound
`2·δ·n + 2 ≤ Dfun89 n ε` holds, the per-`x` gate is
`Dfun89`-bounded. -/
theorem perXGateDegree128 {n : Nat} {ε : ℝ} {G : PolyF2Gate (Fin n × Fin 2)}
    {w : Nat}
    (hdeg : ∀ s ∈ G.mons, s.card < w)
    (hw : (w : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2)
    (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤ (Mint89.Dfun89 n ε : ℝ)) :
    G.DegreeBound (Mint89.Dfun89 n ε) :=
  Mint127.perXGateDegree127 hdeg hw hD

/-! ## The full-range gate (DISCHARGED in this mint — the attempt) -/

/-- DISCHARGED, NEW in this mint (the full-range gate): for
every `n > 0` and threshold `j`, Mint88's unrestricted engine
over the full window `[0, n+1)` gives a gate of degree `≤ n`
reading `thrBit j x` on *every* `x` — hence the same gate
serves every canonical coin `r` (it is a fortiori a per-coin
gate, with no window-good hypothesis needed).  The weight
lies in `[0, n+1)` by `Mint78.weight_le78`. -/
theorem fullRangeGate128 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ :=
    Mint88.interpUnrestricted88 (n := n) (r := n + 1) (k := 0)
      (by omega : 0 < n + 1)
      (fun i => if j ≤ i.val then (1 : ZMod 2) else 0)
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    have h := hdeg s hs
    omega
  · intro x
    have hle := Mint78.weight_le78 x
    have hi : Mint43.weight x < n + 1 := by omega
    have h := hval x ⟨Mint43.weight x, hi⟩ (by simp)
    simpa [Mint43.thrBit] using h

/-- DISCHARGED (degree bookkeeping for the full-range gate):
the Mint88 engine gives monomial degree `< n + 1`, i.e.
`DegreeBound n`. -/
theorem fullRangeDegree128 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  fullRangeGate128 hn j

/-- DISCHARGED (the conditional close of the per-coin field by
the full-range gate): at any `(n, ε)` with `n ≤ Dfun89 n ε`,
the full-range gate (which reads `thrBit` on every `x`, in
particular on every window-good `x`) has degree `≤ Dfun89 n ε`,
i.e. it witnesses the per-coin gate at that `(n, ε)` for every
coin `r`. -/
theorem perCoinGate128_of_fullRange (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint89.Dfun89 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := fullRangeGate128 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) hD,
    fun x _ => hread x⟩

/-- DISCHARGED (the degree obstruction): the full-range gate
has degree bound `n`; `not_fullRange128` (Mint123) refutes
`∀ n ε, n ≤ Dfun89 n ε`, so the full-range route cannot in
general meet the `Dfun89` budget — the conditional above is
non-vacuous only where `n ≤ Dfun89 n ε` happens to hold. -/
theorem not_fullRange128 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint127.not_fullRange127

/-! ## The `j > n` zero gate (DISCHARGED, by application) -/

/-- DISCHARGED (the `j > n` zero gate, Mint127 by application):
`thrBit j x = 0` for `n < j`, read by the zero gate. -/
theorem zeroGateReads128 {n j : Nat} (hnj : n < j) (x : Fin n → Bool) :
    (⟨∅⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) =
      Mint43.thrBit j x :=
  Mint127.zeroGateReads127 hnj x

/-- DISCHARGED: the zero gate has degree `≤ D` for every `D`
(Mint127 by application). -/
theorem zeroGateDeg128 {n D : Nat} :
    (⟨∅⟩ : PolyF2Gate (Fin n × Fin 2)).DegreeBound D :=
  Mint127.zeroGateDeg127

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`, Mint127). -/
theorem degreeAbsorption128 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint127.degreeAbsorption127 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint127). -/
theorem degreeBudget128 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint127.degreeBudget127 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget,
Mint127). -/
theorem degreeAbsorptionChain128 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint127.degreeAbsorptionChain127 hn hε0 hε4 hD hr

/-- DISCHARGED (Mint88 by application): the unrestricted
AW15 interpolation engine. -/
theorem interpEngine128 : Mint46.AW15_InterpEngine :=
  Mint127.interpEngine127

/-! ## Cover / fraction content (DISCHARGED, by application) -/

/-- DISCHARGED (the explicit canonical Bset-cover subfamily,
Mint127 by application). -/
theorem canonCover128 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint127.canonCover127 n hn x ε hε0 hε4

/-- DISCHARGED (the two-sided window-good fraction over the
canonical coins, Mint127 by application). -/
theorem canonicalWindowGood128 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint127.canonicalWindowGood127 n hn x ε hε0 hε4

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical128_of_pointwise128 (h : Pointwise128) :
    Mint111.CanonicalComposed111 :=
  Mint127.canonical127_of_pointwise127 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction128 (hstep : OneStep128) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint127.construction127 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive128 (hstep : OneStep128) :
    Mint46.AW15_RecursiveConstruction :=
  Mint127.recursive127 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_128 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep128) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint127.assemblyVia54_127 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep128_of_pointwise128 (h : Pointwise128) :
    OneStep128 :=
  Mint127.onestep127_of_pointwise127 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive128_of_pointwise128 (h : Pointwise128) :
    Mint46.AW15_RecursiveConstruction :=
  Mint127.recursive127_of_pointwise127 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly128_of_pointwise128 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise128) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint127.assembly127_of_pointwise127 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise128`). -/
theorem recursive128_of_perCoinGate128 (h : PerCoinGate128) :
    Mint46.AW15_RecursiveConstruction :=
  Mint127.recursive127_of_perCoinGate127 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise128`). -/
theorem assembly128_of_perCoinGate128 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate128) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint127.assembly127_of_perCoinGate127 hI3 h

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector128 : ¬ Mint126.PerCoinSelector126 :=
  Mint127.not_perCoinSelector127

/-- DISCHARGED (Mint119/124 by application): every
x-independent mixture over the t-quotient is `≤ 1/2`. -/
theorem mixture_noGo128 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint127.mixture_noGo127 n hn ε hε0 hε4 μ hμ

/-- Verdict record for Mint128 (content-carrying): the
full-range gate reads `thrBit` on every `x` at degree `≤ n`
(`fullRangeGate128`) and closes the per-coin field wherever
`n ≤ Dfun89 n ε` (`perCoinGate128_of_fullRange`); the
window-weight band holds unconditionally; for each
window-good `(x, r)` a degree-`< r` gate reading `thrBit`
exists (`perXGate128`); the canonical cover and window-good
fraction hold unconditionally; `Pointwise128` is exactly the
per-coin gate field `PerCoinGate128`, which implies the
one-step field, Mint46 recursive construction, and Mint42
whole-cube assembly; the selector, full-range and mixture
routes stay refuted.  The per-coin gate existence itself is
NOT discharged. -/
theorem mint128_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 0 < n) (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
        ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (x : Fin n → Bool) (ε : ℝ) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x ε r →
      (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
        (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) <
        (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
      (∀ r : Fin (Mint111.RrCanon n),
        Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
      ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4)) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (Pointwise128 ↔ PerCoinGate128) ∧
    (Pointwise128 → OneStep128) ∧
    (Pointwise128 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise128 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate128 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate128 → Mint42.RemainingField_WholeCubeAssembly I3) :=
  ⟨fun _n hn j => fullRangeGate128 hn j,
   fun n x ε r h => windowWeightBand128 n x ε r h,
   fun n hn x ε h0 h4 => canonCover128 n hn x ε h0 h4,
   not_perCoinSelector128, not_fullRange128,
   pointwise128_iff_perCoinGate128,
   fun h => onestep128_of_pointwise128 h,
   fun h => recursive128_of_pointwise128 h,
   fun h => assembly128_of_pointwise128 hI3 h,
   fun h => recursive128_of_perCoinGate128 h,
   fun h => assembly128_of_perCoinGate128 hI3 h⟩

#print axioms oneStep128_iff
#print axioms pointwise128_iff
#print axioms perCoinGate128_iff
#print axioms pointwise128_iff_perCoinGate128
#print axioms perCoinGate128_of_pointwise128
#print axioms pointwise128_of_perCoinGate128
#print axioms windowWeightBand128
#print axioms perXGate128
#print axioms perXGateDegree128
#print axioms fullRangeGate128
#print axioms fullRangeDegree128
#print axioms perCoinGate128_of_fullRange
#print axioms not_fullRange128
#print axioms zeroGateReads128
#print axioms zeroGateDeg128
#print axioms degreeAbsorption128
#print axioms degreeBudget128
#print axioms degreeAbsorptionChain128
#print axioms interpEngine128
#print axioms canonCover128
#print axioms canonicalWindowGood128
#print axioms canonical128_of_pointwise128
#print axioms construction128
#print axioms recursive128
#print axioms assemblyVia54_128
#print axioms onestep128_of_pointwise128
#print axioms recursive128_of_pointwise128
#print axioms assembly128_of_pointwise128
#print axioms recursive128_of_perCoinGate128
#print axioms assembly128_of_perCoinGate128
#print axioms not_perCoinSelector128
#print axioms mixture_noGo128
#print axioms mint128_verdict

end Mint128

end FrontierB3bMint
