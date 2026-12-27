/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_127
  (`Pointwise126` attempt — the pointwise gate existence alone,
  the last direct-AW15 analytic residue):

  Mint126 reduced Mint125's two-field residue to the single field
  `Pointwise126` (≡ `BsetCover126` ≡ `Mint112.PointwiseOnWindow112`):
  with the canonical coin family, the Bset cover
  (`canonCoverSet126`, bad fraction `≤ ε/4`), the band–window
  identities and both sampling tails all discharged, the residue
  is exactly the pointwise reading — a degree-`≤ Dfun89 n ε`
  family `P` over the canonical coins reading `thrBit j x` on
  every window-good coin.  This mint attacks that gate directly.
  It discharges everything around it and isolates the exact
  remaining step as a single named field, `PerCoinGate127`:

  * THE WINDOW-WEIGHT BAND (DISCHARGED, NEW in this mint):
    `windowWeightBand127` — on a window-good canonical coin the
    sampled mean lies strictly inside the two-sided band around
    the true mean, directly from the definitions of
    `SampleBad73` / `UpperBad112`.  The band's position is
    governed by the sampled mean `(sampleWeight x σ)/s`, which
    depends on `x`.  Hence there is no per-coin-fixed weight
    window: the window that Mint88's engine interpolates for a
    given `x` moves with `x`, and no `x`-independent weight
    window of width below the full range is exhibited in this
    loop.  (This pins the obstruction: the selector route is
    refuted — Mint116 — the full-range route is refuted —
    Mint123 — and every x-independent mixture is `≤ 1/2` —
    Mint119/123/124.)

  * THE PER-`x` GATE (DISCHARGED, by application):
    `perXGate127` — for each fixed window-good `(x, r)`,
    Mint83's raw window + Mint88's unrestricted engine give a
    gate of degree `< r` reading `thrBit j x` on `x`
    (`overshootGoodPair88`).  `perXGateDegree127` discharges
    the conditional degree step: if the window width bound
    `2·δ·n + 2 ≤ Dfun89 n ε` holds, the gate is
    `Dfun89`-bounded.  This per-`x` gate exists, but it is
    the wrong shape for `Pointwise126`: the field needs one
    gate per `(r, j)` working for *all* window-good `x`.

  * THE NAMED MINIMAL REMAINDER (`PerCoinGate127`, NOT
    discharged): the per-coin gate existence — for every
    canonical coin `r` and threshold index `j`, a gate
    `P` of degree `≤ Dfun89 n ε` reading `thrBit j x` on
    every window-good `x` for that coin.  This mint proves
    the exact equivalence `Pointwise127 ↔ PerCoinGate127`
    (`pointwise127_iff_perCoinGate127`, both directions
    discharged — forward by specialization, backward by
    classical choice assembling the family) — so the
    remaining step is the pointwise gate existence, exactly,
    no more and no less.  Neither the degree absorption
    into `Dfun89` nor the Mint54 composition closes a field
    that needs an `x`-independent gate per coin.

  * DEGREE ABSORPTION + MINT54 COMPOSITION (DISCHARGED, by
    application): Mint126's absorption/budget chain and the
    full `Pointwise → OneStep →` Mint72 construction,
    Mint46 recursive, Mint42 assembly chain.

  Verdict: PARTIAL with the single minimal named sub-field
  `PerCoinGate127` (≡ `Pointwise127` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint126

namespace FrontierB3bMint

open Filter Classical

namespace Mint127

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint126's `OneStep126`. -/
def OneStep127 : Prop :=
  Mint126.OneStep126

/-- DISCHARGED: `OneStep127` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep127_iff :
    OneStep127 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint126.oneStep126_iff

/-- The pointwise field attempted here: Mint126's `Pointwise126`
(= Mint112's `PointwiseOnWindow112`). -/
def Pointwise127 : Prop :=
  Mint126.Pointwise126

/-- DISCHARGED: `Pointwise127` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise127_iff :
    Pointwise127 ↔ Mint112.PointwiseOnWindow112 :=
  Mint126.pointwise126_iff

/-! ## The window-weight band (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint (the window-weight band):
on a window-good canonical coin, the sampled mean lies
strictly on both sides of the true mean by the window
deviation — directly from `SampleBad73` / `UpperBad112`.
Note the position: the sampled mean
`(sampleWeight x σ)/s` depends on `x`, so this band does not
yield a per-coin-fixed weight window. -/
theorem windowWeightBand127 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε := by
  obtain ⟨hlo, hhi⟩ := h
  unfold Mint73.SampleBad73 at hlo
  unfold Mint112.UpperBad112 at hhi
  refine ⟨?_, not_le.mp hhi⟩
  have hdev : Mint65.windowDev n ε =
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n := rfl
  rw [hdev]
  exact not_le.mp hlo

/-! ## The per-`x` gate (DISCHARGED, by application) -/

/-- DISCHARGED (the per-`x` gate): for every fixed window-good
`(x, r)`, Mint83's raw window + Mint88's unrestricted engine
give a gate of degree `< r` (with `(r:ℝ) < 2·δ·n + 2`) reading
`thrBit j x` on `x` — Mint88 `overshootGoodPair88` via the
band–window identity `windowGood_iff126`. -/
theorem perXGate127 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  have hband : ¬ Mint75.BandBad75 n x (ε / 2) (Mint111.σOfCanon n r) :=
    (Mint126.windowGood_iff126 n x (ε / 2) r).mp h
  obtain ⟨k, w, hr0, hcont, hw, htop, G, hdeg, hval⟩ :=
    Mint88.overshootGoodPair88 n hn x (ε / 2) (Mint111.σOfCanon n r) hband j
  exact ⟨w, hw, G, hdeg, hval⟩

/-- DISCHARGED (the conditional degree step): if the window
width bound `2·δ·n + 2 ≤ Dfun89 n ε` holds, the per-`x` gate
is `Dfun89`-bounded. -/
theorem perXGateDegree127 {n : Nat} {ε : ℝ} {G : PolyF2Gate (Fin n × Fin 2)}
    {w : Nat}
    (hdeg : ∀ s ∈ G.mons, s.card < w)
    (hw : (w : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2)
    (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤ (Mint89.Dfun89 n ε : ℝ)) :
    G.DegreeBound (Mint89.Dfun89 n ε) := by
  intro s hs
  have h1 := hdeg s hs
  have h2 : (w : ℝ) < (Mint89.Dfun89 n ε : ℝ) := lt_of_lt_of_le hw hD
  have h3 : w ≤ Mint89.Dfun89 n ε := by exact_mod_cast le_of_lt h2
  omega

/-! ## The `j > n` zero gate (DISCHARGED) -/

/-- DISCHARGED (the `j > n` zero gate): for `n < j`,
`thrBit j x = 0` (weight `≤ n < j`), read by the zero gate. -/
theorem zeroGateReads127 {n j : Nat} (hnj : n < j) (x : Fin n → Bool) :
    (⟨∅⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) =
      Mint43.thrBit j x := by
  have hthr : Mint43.thrBit j x = 0 := by
    unfold Mint43.thrBit
    split_ifs with h
    · have hle := Mint78.weight_le78 x
      omega
    · rfl
  rw [hthr]
  simp [PolyF2Gate.eval]

/-- DISCHARGED: the zero gate has degree `≤ D` for every `D`. -/
theorem zeroGateDeg127 {n D : Nat} :
    (⟨∅⟩ : PolyF2Gate (Fin n × Fin 2)).DegreeBound D := by
  intro s hs
  exact absurd hs (by simp)

/-! ## The named minimal remainder (NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `PerCoinGate127` (NOT discharged):
the per-coin gate existence — for every canonical coin `r`
and threshold index `j`, a gate of degree `≤ Dfun89 n ε`
reading `thrBit j x` on every window-good `x` for that coin
(window at `ε/2`).  Shown below to be exactly `Pointwise127`:
the pointwise field's family exists iff each coin's gate
exists, so this is the minimal exact remaining step.  The
per-`x` gate (`perXGate127`) does not meet it: its window
position depends on `x` through the sampled mean
(`windowWeightBand127`). -/
def PerCoinGate127 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (the per-coin gate from the pointwise field):
specialize the family; for `j > n` use the zero gate. -/
theorem perCoinGate127_of_pointwise127 (h : Pointwise127) :
    PerCoinGate127 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj : j ≤ n
  · obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
    exact ⟨P r j, hdeg r j, fun x hx => hper j hj x r hx⟩
  · push Not at hj
    exact ⟨⟨∅⟩, zeroGateDeg127, fun x _ => zeroGateReads127 hj x⟩

/-- DISCHARGED (the pointwise field from the per-coin gate):
assemble the family by classical choice over `(r, j)`. -/
theorem pointwise127_of_perCoinGate127 (h : PerCoinGate127) :
    Pointwise127 := by
  intro n ε hn hε0 hε4
  have hex : ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2), P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ x, Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
    fun r j => h n ε hn hε0 hε4 r j
  choose P hP using hex
  exact ⟨P, fun r j => (hP r j).1, fun j _ x r hx => (hP r j).2 x hx⟩

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the pointwise field and the per-coin gate field are the
same claim — the remaining step is the pointwise gate
existence, per coin. -/
theorem pointwise127_iff_perCoinGate127 :
    Pointwise127 ↔ PerCoinGate127 := by
  constructor
  · exact perCoinGate127_of_pointwise127
  · exact pointwise127_of_perCoinGate127

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption127 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint126.degreeAbsorption126 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget127 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint126.degreeBudget126 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain127 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint126.degreeAbsorptionChain126 hn hε0 hε4 hD hr

/-- DISCHARGED (Mint88 by application): the unrestricted
AW15 interpolation engine. -/
theorem interpEngine127 : Mint46.AW15_InterpEngine :=
  Mint126.interpEngine126

/-! ## Cover / fraction content (DISCHARGED, by application) -/

/-- DISCHARGED (the explicit canonical Bset-cover subfamily):
Mint126 `canonCover126` by application. -/
theorem canonCover127 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint126.canonCover126 n hn x ε hε0 hε4

/-- DISCHARGED (the two-sided window-good fraction over the
canonical coins): Mint126 by application. -/
theorem canonicalWindowGood127 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint126.canonicalWindowGood126 n hn x ε hε0 hε4

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical127_of_pointwise127 (h : Pointwise127) :
    Mint111.CanonicalComposed111 :=
  Mint126.canonical126_of_pointwise126 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction127 (hstep : OneStep127) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint126.construction126 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive127 (hstep : OneStep127) :
    Mint46.AW15_RecursiveConstruction :=
  Mint126.recursive126 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_127 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep127) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint126.assemblyVia54_126 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep127_of_pointwise127 (h : Pointwise127) :
    OneStep127 :=
  Mint126.onestep126_of_pointwise126 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive127_of_pointwise127 (h : Pointwise127) :
    Mint46.AW15_RecursiveConstruction :=
  Mint126.recursive126_of_pointwise126 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly127_of_pointwise127 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise127) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint126.assembly126_of_pointwise126 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise127`). -/
theorem recursive127_of_perCoinGate127 (h : PerCoinGate127) :
    Mint46.AW15_RecursiveConstruction :=
  recursive127_of_pointwise127 (pointwise127_of_perCoinGate127 h)

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise127`). -/
theorem assembly127_of_perCoinGate127 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate127) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly127_of_pointwise127 hI3 (pointwise127_of_perCoinGate127 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector127 : ¬ Mint126.PerCoinSelector126 :=
  Mint126.not_perCoinSelector126

/-- DISCHARGED (Mint123 by application): the full-range
sufficient condition stays FALSE. -/
theorem not_fullRange127 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint126.not_fullRange126

/-- DISCHARGED (Mint119/124 by application): every
x-independent mixture over the t-quotient is `≤ 1/2`. -/
theorem mixture_noGo127 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint126.mixture_noGo126 n hn ε hε0 hε4 μ hμ

/-- Verdict record for Mint127 (content-carrying): the
window-weight band holds unconditionally
(`windowWeightBand127`); for each window-good `(x, r)` a
degree-`< r` gate reading `thrBit` exists
(`perXGate127`) and is `Dfun89`-bounded whenever the
window width bound holds (`perXGateDegree127`); the
canonical cover and window-good fraction hold
unconditionally; `Pointwise127` is exactly the per-coin
gate field `PerCoinGate127`, which implies the one-step
field, Mint46 recursive construction, and Mint42
whole-cube assembly; the selector and full-range routes
stay refuted.  The per-coin gate existence itself is NOT
discharged. -/
theorem mint127_verdict {I3 : ℝ} (hI3 : 0 < I3) :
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
    (Pointwise127 ↔ PerCoinGate127) ∧
    (Pointwise127 → OneStep127) ∧
    (Pointwise127 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise127 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate127 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate127 → Mint42.RemainingField_WholeCubeAssembly I3) :=
  ⟨fun n x ε r h => windowWeightBand127 n x ε r h,
   fun n hn x ε h0 h4 => canonCover127 n hn x ε h0 h4,
   not_perCoinSelector127, not_fullRange127,
   pointwise127_iff_perCoinGate127,
   fun h => onestep127_of_pointwise127 h,
   fun h => recursive127_of_pointwise127 h,
   fun h => assembly127_of_pointwise127 hI3 h,
   fun h => recursive127_of_perCoinGate127 h,
   fun h => assembly127_of_perCoinGate127 hI3 h⟩

#print axioms oneStep127_iff
#print axioms pointwise127_iff
#print axioms windowWeightBand127
#print axioms perXGate127
#print axioms perXGateDegree127
#print axioms zeroGateReads127
#print axioms zeroGateDeg127
#print axioms perCoinGate127_of_pointwise127
#print axioms pointwise127_of_perCoinGate127
#print axioms pointwise127_iff_perCoinGate127
#print axioms degreeAbsorption127
#print axioms degreeBudget127
#print axioms degreeAbsorptionChain127
#print axioms interpEngine127
#print axioms canonCover127
#print axioms canonicalWindowGood127
#print axioms canonical127_of_pointwise127
#print axioms construction127
#print axioms recursive127
#print axioms assemblyVia54_127
#print axioms onestep127_of_pointwise127
#print axioms recursive127_of_pointwise127
#print axioms assembly127_of_pointwise127
#print axioms recursive127_of_perCoinGate127
#print axioms assembly127_of_perCoinGate127
#print axioms not_perCoinSelector127
#print axioms not_fullRange127
#print axioms mixture_noGo127
#print axioms mint127_verdict

end Mint127

end FrontierB3bMint
