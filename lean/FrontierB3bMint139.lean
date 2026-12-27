/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_139
  (UNBUNDLE the residue: `WindowWidth` vs `Pointwise` — prove
  `WindowWidth134` assumes a DIFFERENT structural fact than
  `RestrictedGate134` / `Pointwise126`):

  Mint134 (`RestrictedGate134` = `PerCoinGate134` = `Pointwise126`)
  names the compound residue over the per-coin gate, and the
  `WindowWidth113` numeric bound (`2·δ(n,ε/2)·n+2 ≤ Dfun89 n ε`)
  sits alongside it in the Mint113 chain.  This mint shows the
  two fields are structurally different — different vocabularies,
  different error_named, different truth value at one explicit
  instance — and unbundles them:

  * NUMERIC LANE (`WindowWidth139` = `Mint113.WindowWidth113`):
    REFUTED in this mint.  The single closed real inequality
    `2·δ79(n,ε/2)·n+2 ≤ Dfun89 n ε` (no gates, no window-good
    predicate, no selector) fails at `(n,ε) = (10,1/8)`:
    `δ79(10,1/16)·10 = 10·√(ln16) > 19`, so the left side
    exceeds `21 = Dfun89 10 (1/8)` — proved as
    `numericFailure139`, hence `¬ WindowWidth139`.  The only
    discharged use of the numeric bound anywhere in the chain
    is the conditional per-`x` degree step
    (`Mint127.perXGateDegree127`, discharged below as
    `perXGateDegree139`) — it never yields the per-coin gate,
    because the per-`x` gate's window position moves with `x`
    (the band is centred on `sampleWeight x σ / s`,
    `windowWeightBand127`).  Error named:
    `NumericBoundFailure139` (the false inequality at
    `(10,1/8)`).

  * SELECTOR/PER-COIN-GATE LANE (`RestrictedGate139` =
    `Mint134.RestrictedGate134` = `PerCoinGate134` =
    `Pointwise126`): still OPEN as a named field, but at the
    same instance `(10,1/8)` the per-coin gate conclusion
    HOLDS (the `√`-budget regime:
    `10 ≤ ⌈√(10·(ln8+30))⌉ = 18`, so the full-range gate
    witnesses it — `perCoinGate139_at_instance`).  Hence at
    `(10,1/8)` the numeric inequality and the per-coin gate
    differ in truth value (`instance_separation139`): neither
    field implies the other there — the numeric bound is not
    even necessary for the per-coin gate at an instance, and
    the per-coin gate's degree cap `≤ Dfun89` constrains no
    lower bound on `Dfun89` (it mentions no `δ79`).  Error
    named: `SelectorGateFailure139` (the selector route
    refuted — `¬ PerCoinSelector126`, carried — and the open
    per-coin gate itself; the x-uniformity gap is carried by
    the mixture no-go `Mint127.mixture_noGo127`).

  * MINT54 WIRING (each lane separately): the selector lane
    feeds `RestrictedGate139 → PerCoinGate139 → Pointwise139
    → OneStep139` and the full Mint54 chain (Mint72
    construction, Mint46 recursive, Mint42 assembly, sharp
    AW15, Mint27 Tilde, Mint32 corrected CAPP); the numeric
    lane feeds nothing beyond the discharged conditional
    degree step.

  Verdict: PARTIAL with the single open named sub-field
  `RestrictedGate139` (≡ `PerCoinGate139` ≡ `Pointwise126`),
  numeric lane REFUTED (`¬ WindowWidth139`).  The compound
  residue is unbundled into two independently named fields
  with different error_named.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint134

namespace FrontierB3bMint

open Filter Classical

namespace Mint139

/-! ## The two unbundled fields -/

/-- The per-coin-gate lane, attempted here: Mint134's
`RestrictedGate134` (= `PerCoinGate134` = `Pointwise126`). -/
def RestrictedGate139 : Prop :=
  Mint134.RestrictedGate134

/-- The pointwise lane, attempted here: Mint134's
`Pointwise134`. -/
def Pointwise139 : Prop :=
  Mint134.Pointwise134

/-- The per-coin lane, attempted here: Mint134's
`PerCoinGate134`. -/
def PerCoinGate139 : Prop :=
  Mint134.PerCoinGate134

/-- The one-step lane, attempted here: Mint134's `OneStep134`. -/
def OneStep139 : Prop :=
  Mint134.OneStep134

/-- The numeric lane: the `WindowWidth` numeric bound
`2·δ(n,ε/2)·n+2 ≤ Dfun89 n ε` — Mint113's `WindowWidth113`
(no gate vocabulary whatsoever). -/
def WindowWidth139 : Prop :=
  Mint113.WindowWidth113

/-- DISCHARGED (the numeric field is Mint113's, definitionally). -/
theorem windowWidth139_eq_113 :
    WindowWidth139 = Mint113.WindowWidth113 :=
  rfl

/-- DISCHARGED (the selector field is Mint134's, definitionally). -/
theorem restrictedGate139_eq_134 :
    RestrictedGate139 = Mint134.RestrictedGate134 :=
  rfl

/-- DISCHARGED (forward): `PerCoinGate139` is Mint134's per-coin
field, definitionally. -/
theorem perCoinGate139_iff : PerCoinGate139 ↔ Mint134.PerCoinGate134 :=
  Iff.rfl

/-- DISCHARGED (forward): `Pointwise139` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise139_iff : Pointwise139 ↔ Mint112.PointwiseOnWindow112 :=
  Mint134.pointwise134_iff

/-- DISCHARGED (forward): `OneStep139` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep139_iff : OneStep139 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint134.oneStep134_iff

/-! ## Elementary log bounds (DISCHARGED, NEW in this mint) -/

/-- DISCHARGED (`ln(1/2) < (1/2)−1` via `ln x < x−1` for
`x ≠ 1`): `ln 2 > 1/2`. -/
theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≠ 1 by norm_num)
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  linarith

/-- DISCHARGED (`ln 2 = 16·ln(2^(1/16))` and `ln y ≤ y−1` with
`2^(1/16) ≤ 67/64`, checked by `(67/64)^16 ≥ 2`): `ln 2 ≤ 3/4`. -/
theorem log_two_le_threequarters : Real.log 2 ≤ 3 / 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  have hexp18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    have h := Real.add_one_le_exp (1 / 8 : ℝ)
    linarith
  have h14 : (81 / 64 : ℝ) ≤ Real.exp (1 / 4) := by
    have h2 : Real.exp (1 / 4) = (Real.exp (1 / 8)) ^ 2 := by
      rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.exp_add]
      ring
    rw [h2]
    nlinarith [hexp18, Real.exp_pos (1 / 8)]
  have h34 : Real.exp (3 / 4) = (Real.exp (1 / 4)) ^ 3 := by
    rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 4 + 1 / 4 by norm_num, Real.exp_add,
      Real.exp_add]
    ring
  have hge : (531441 / 262144 : ℝ) ≤ Real.exp (3 / 4) := by
    rw [h34]
    have hepos : (0 : ℝ) ≤ Real.exp (1 / 4) := le_of_lt (Real.exp_pos (1 / 4))
    have hsq : (81 / 64 : ℝ) ^ 2 ≤ (Real.exp (1 / 4)) ^ 2 := by
      have h := mul_le_mul h14 h14 (by norm_num : (0 : ℝ) ≤ 81 / 64) hepos
      ring_nf
      ring_nf at h
      exact h
    have hcube : (81 / 64 : ℝ) ^ 3 ≤ (Real.exp (1 / 4)) ^ 3 := by
      have h := mul_le_mul hsq h14 (by norm_num : (0 : ℝ) ≤ 81 / 64)
        (sq_nonneg _)
      ring_nf
      ring_nf at h
      exact h
    norm_num at hcube
    exact hcube
  linarith [hge]

/-- DISCHARGED (`ln 8 = 3·ln 2`): `ln 8 ≤ 9/4`. -/
theorem log_eight_le : Real.log 8 ≤ 9 / 4 := by
  have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  have h := log_two_le_threequarters
  norm_num
  linarith

/-- DISCHARGED (`ln 16 = 4·ln 2`): `ln 16 > 2`. -/
theorem log_sixteen_gt : (2 : ℝ) < Real.log 16 := by
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h16, Real.log_pow]
  have h := log_two_gt_half
  norm_num
  linarith

/-! ## The instance computation (DISCHARGED, NEW in this mint) -/

/-- DISCHARGED, NEW in this mint (the `√`-budget ceiling is
`18` since `17 < √(10·(ln 8 + 30)) ≤ 18`): the Mint129
`√`-budget at `(10,1/8)` is `18`). -/
theorem ceil_sqrt_18 :
    Nat.ceil (Real.sqrt (((10 : ℕ) : ℝ) * (Real.log 8 + 30))) = 18 := by
  have hcast : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [hcast]
  have hle : Real.sqrt ((10 : ℝ) * (Real.log 8 + 30)) ≤ 18 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [log_eight_le]
  have hlt : (17 : ℝ) < Real.sqrt ((10 : ℝ) * (Real.log 8 + 30)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.log_pos (show (1 : ℝ) < 8 by norm_num)]
  have h1 : Nat.ceil (Real.sqrt ((10 : ℝ) * (Real.log 8 + 30))) ≤ 18 :=
    Nat.ceil_le.mpr hle
  have h2 : Real.sqrt ((10 : ℝ) * (Real.log 8 + 30)) ≤
      ((Nat.ceil (Real.sqrt ((10 : ℝ) * (Real.log 8 + 30))) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have h3 : (17 : ℝ) <
      ((Nat.ceil (Real.sqrt ((10 : ℝ) * (Real.log 8 + 30))) : ℕ) : ℝ) :=
    lt_of_lt_of_le hlt h2
  have h4 : 17 < Nat.ceil (Real.sqrt ((10 : ℝ) * (Real.log 8 + 30))) := by
    exact_mod_cast h3
  omega

/-- DISCHARGED, NEW in this mint (`Dfun89 10 (1/8) =
3·Dfun89 1 (1/32) + ⌈√(10·(ln 8 + 30))⌉ = 3 + 18 = 21`,
from `Dfun89_eq_ge`/`Dfun89_eq_lt`). -/
theorem Dfun89_10 : Mint89.Dfun89 10 (1 / 8) = 21 := by
  rw [Mint89.Dfun89_eq_ge 10 (1 / 8) (by norm_num)]
  rw [show (10 / 10 : ℕ) = 1 by norm_num,
    show ((1 / 8 : ℝ) / 4) = 1 / 32 by norm_num,
    Mint89.Dfun89_eq_lt 1 (1 / 32) (by norm_num)]
  rw [show (1 / (1 / 8 : ℝ)) = 8 by norm_num, ceil_sqrt_18]

/-- NAMED NUMERIC ERROR `NumericBoundFailure139` (DISCHARGED):
the `WindowWidth` inequality fails at `(n,ε) = (10,1/8)` —
`δ79(10,1/16)·10 = 10·√(ln 16) > 19`, so the left side
`2·δ·n + 2` exceeds `21 = Dfun89 10 (1/8)`. -/
theorem numericFailure139 :
    ¬ (2 * (Mint79.delta79 10 ((1 / 8 : ℝ) / 2) * ((10 : ℕ) : ℝ)) + 2 ≤
      (Mint89.Dfun89 10 (1 / 8) : ℝ)) := by
  have hcast : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [Dfun89_10,
    Mint79.delta_mul_n79 (show (0 : ℕ) < 10 by norm_num) ((1 / 8 : ℝ) / 2),
    hcast, show (1 / ((1 / 8 : ℝ) / 2)) = 16 by norm_num]
  have h3 : Real.sqrt 10 * Real.sqrt (Real.log 16) * Real.sqrt 10 =
      10 * Real.sqrt (Real.log 16) := by
    have h4 : Real.sqrt 10 * Real.sqrt (Real.log 16) * Real.sqrt 10 =
        (Real.sqrt 10 * Real.sqrt 10) * Real.sqrt (Real.log 16) := by ring
    rw [h4, Real.mul_self_sqrt (by norm_num)]
  rw [h3]
  have hsqrt : (19 / 20 : ℝ) < Real.sqrt (Real.log 16) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [log_sixteen_gt]
  intro hle
  push_cast at hle
  nlinarith

/-- DISCHARGED (the numeric lane closes by refutation):
`¬ WindowWidth139`, from `numericFailure139` — the numeric
bound is false already at `(10,1/8)`, so it is not merely
unproved, it is wrong. -/
theorem not_windowWidth139 : ¬ WindowWidth139 := by
  intro h
  exact numericFailure139 (h 10 (1 / 8) (by norm_num) (by norm_num) (by norm_num))

/-! ## The separation instance (DISCHARGED, NEW in this mint) -/

/-- DISCHARGED, NEW in this mint (the per-coin gate at the
same instance `(10,1/8)`, via the `√`-budget regime:
`10 ≤ ⌈√(10·(ln 8 + 30))⌉ = 18`, so the full-range gate of
degree `≤ 10` reads `thrBit` on every window-good `x`). -/
theorem perCoinGate139_at_instance :
    ∀ (r : Fin (Mint111.RrCanon 10)) (j : Nat),
      ∃ P : PolyF2Gate (Fin 10 × Fin 2),
        P.DegreeBound (Mint89.Dfun89 10 (1 / 8)) ∧
        ∀ (x : Fin 10 → Bool),
          Mint112.WindowGood112 10 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  apply Mint134.perCoinGate134_of_sqrtBudget 10 (by norm_num) (1 / 8)
  rw [show (1 / (1 / 8 : ℝ)) = 8 by norm_num, ceil_sqrt_18]
  norm_num

/-- DISCHARGED, NEW in this mint (the separation instance):
at `(n,ε) = (10,1/8)` the `WindowWidth` numeric inequality
is FALSE while the per-coin gate conclusion is TRUE.  The
two fields differ in truth value at one explicit instance —
the numeric bound is not necessary for the per-coin gate
there, and (the per-coin cap mentioning no `δ79`) the gate
constrains no lower bound on `Dfun89`.  Neither field
implies the other at the instance. -/
theorem instance_separation139 :
    ¬ (2 * (Mint79.delta79 10 ((1 / 8 : ℝ) / 2) * ((10 : ℕ) : ℝ)) + 2 ≤
      (Mint89.Dfun89 10 (1 / 8) : ℝ)) ∧
    (∀ (r : Fin (Mint111.RrCanon 10)) (j : Nat),
      ∃ P : PolyF2Gate (Fin 10 × Fin 2),
        P.DegreeBound (Mint89.Dfun89 10 (1 / 8)) ∧
        ∀ (x : Fin 10 → Bool),
          Mint112.WindowGood112 10 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x) :=
  ⟨numericFailure139, perCoinGate139_at_instance⟩

/-! ## The per-`x` conditional bridge (numeric lane's only use
of the bound — DISCHARGED by application) -/

/-- DISCHARGED (the numeric lane's only discharged use):
under the numeric bound, every per-`x` gate of degree `< w`
with `w < 2·δ·n + 2` is `Dfun89`-bounded — Mint127's
conditional degree step.  This yields per-`x` gates (for
each fixed window-good `(x,r)`), never the per-coin gate:
the window position depends on `x` through
`sampleWeight x σ / s` (`windowWeightBand139` below), so
the uniform gate over the coin is not obtained. -/
theorem perXGateDegree139 {n : Nat} {ε : ℝ} {G : PolyF2Gate (Fin n × Fin 2)}
    {w : Nat}
    (hdeg : ∀ s ∈ G.mons, s.card < w)
    (hw : (w : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2)
    (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤
      (Mint89.Dfun89 n ε : ℝ)) :
    G.DegreeBound (Mint89.Dfun89 n ε) :=
  Mint127.perXGateDegree127 hdeg hw hD

/-- DISCHARGED (the per-`x` gate exists, Mint134): for each
fixed window-good `(x,r)` a degree-`< w` gate reads `thrBit`
on `x`.  Contrast `RestrictedGate139` (∃ gate ∀ window-good
`x`): `∀ x ∃ G` does not give `∃ G ∀ x`. -/
theorem perXGate139 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint134.perXGate134 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the band's `x`-dependence, Mint127): the
sampled mean lies in the two-sided band around the true
mean, and the band's position is the `x`-dependent sampled
mean — hence no `x`-independent weight window of width
below the full range. -/
theorem windowWeightBand139 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint127.windowWeightBand127 n x ε r h

/-- DISCHARGED (Mint119/124 by application): every
`x`-independent mixture over the `t`-quotient is `≤ 1/2` —
the x-uniformity route stays closed. -/
theorem mixture_noGo139 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint127.mixture_noGo127 n hn ε hε0 hε4 μ hμ

/-! ## The selector/per-coin-gate lane (wired into Mint54) -/

/-- DISCHARGED (the exact equivalence): the narrowed
residue is the full per-coin field, no more and no less. -/
theorem restrictedGate139_iff_perCoinGate139 :
    RestrictedGate139 ↔ PerCoinGate139 :=
  Mint134.restrictedGate134_iff_perCoinGate134

/-- DISCHARGED (the restricted field gives the per-coin
field, Mint134 by application). -/
theorem perCoinGate139_of_restrictedGate139 (h : RestrictedGate139) :
    PerCoinGate139 :=
  Mint134.perCoinGate134_of_restrictedGate134 h

/-- DISCHARGED (the per-coin field gives the restricted
field — specialization). -/
theorem restrictedGate139_of_perCoinGate139 (h : PerCoinGate139) :
    RestrictedGate139 :=
  Mint134.restrictedGate134_of_perCoinGate134 h

/-- DISCHARGED (the pointwise field equals the per-coin
field). -/
theorem pointwise139_iff_perCoinGate139 :
    Pointwise139 ↔ PerCoinGate139 :=
  Mint134.pointwise134_iff_perCoinGate134

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise139_of_restrictedGate139 (h : RestrictedGate139) :
    Pointwise139 :=
  Mint134.pointwise134_of_restrictedGate134 h

/-- DISCHARGED (reduction): the restricted field implies
`OneStep139` (via `Pointwise139`). -/
theorem onestep139_of_restrictedGate139 (h : RestrictedGate139) :
    OneStep139 :=
  Mint134.onestep134_of_pointwise134 (pointwise139_of_restrictedGate139 h)

/-- DISCHARGED (reduction): the restricted field implies
the Mint46 recursive construction. -/
theorem recursive139_of_restrictedGate139 (h : RestrictedGate139) :
    Mint46.AW15_RecursiveConstruction :=
  Mint134.recursive134_of_restrictedGate134 h

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly139_of_restrictedGate139 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate139) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint134.assembly134_of_restrictedGate134 hI3 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field. -/
theorem sharp139_of_restrictedGate139 (h : RestrictedGate139) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint134.sharp134_of_restrictedGate134 h

/-- DISCHARGED: the Mint27 Tilde engine from the restricted
field. -/
theorem tilde139_of_restrictedGate139 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate139) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint134.tilde134_of_restrictedGate134 hγ h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field. -/
theorem synthesis139_of_restrictedGate139 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate139) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint134.synthesis134_of_restrictedGate134 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical139_of_pointwise139 (h : Pointwise139) :
    Mint111.CanonicalComposed111 :=
  Mint134.canonical134_of_pointwise134 h

/-- NAMED SELECTOR ERROR `SelectorGateFailure139`
(DISCHARGED, carried): the catalog-route per-coin selector
is FALSE (Mint116) — the per-coin gate cannot be routed
through a selector. -/
theorem not_perCoinSelector139 : ¬ Mint126.PerCoinSelector126 :=
  Mint134.not_perCoinSelector134

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange139 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint134.not_fullRange134

/-- Verdict record for Mint139 (content-carrying): the two
split fields are exact — the numeric `WindowWidth139` is
refuted at `(10,1/8)` (`not_windowWidth139`) while the
per-coin gate conclusion holds at the same instance
(`perCoinGate139_at_instance`), so the fields assume
different structural facts (`instance_separation139`); the
numeric bound's only discharged use is the conditional
per-`x` degree step (`perXGateDegree139`); the restricted
field is exactly the per-coin field and implies the
pointwise/one-step fields, the Mint46 recursive
construction, Mint42 whole-cube assembly, the sharp AW15
bound, the Mint27 Tilde engine and Mint32 corrected CAPP;
the selector and full-range routes stay refuted; the
per-coin gate existence outside the budget regime is NOT
discharged. -/
theorem mint139_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ WindowWidth139) ∧
    (WindowWidth139 = Mint113.WindowWidth113) ∧
    (¬ (2 * (Mint79.delta79 10 ((1 / 8 : ℝ) / 2) * ((10 : ℕ) : ℝ)) + 2 ≤
      (Mint89.Dfun89 10 (1 / 8) : ℝ))) ∧
    (∀ (r : Fin (Mint111.RrCanon 10)) (j : Nat),
      ∃ P : PolyF2Gate (Fin 10 × Fin 2),
        P.DegreeBound (Mint89.Dfun89 10 (1 / 8)) ∧
        ∀ (x : Fin 10 → Bool),
          Mint112.WindowGood112 10 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (RestrictedGate139 ↔ PerCoinGate139) ∧
    (Pointwise139 ↔ PerCoinGate139) ∧
    (RestrictedGate139 → OneStep139) ∧
    (RestrictedGate139 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate139 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (RestrictedGate139 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨not_windowWidth139, windowWidth139_eq_113, numericFailure139,
    perCoinGate139_at_instance, not_perCoinSelector139,
    restrictedGate139_iff_perCoinGate139, pointwise139_iff_perCoinGate139,
    onestep139_of_restrictedGate139, recursive139_of_restrictedGate139,
    assembly139_of_restrictedGate139 hI3, sharp139_of_restrictedGate139⟩

#print axioms windowWidth139_eq_113
#print axioms restrictedGate139_eq_134
#print axioms perCoinGate139_iff
#print axioms pointwise139_iff
#print axioms oneStep139_iff
#print axioms log_two_gt_half
#print axioms log_two_le_threequarters
#print axioms log_eight_le
#print axioms log_sixteen_gt
#print axioms ceil_sqrt_18
#print axioms Dfun89_10
#print axioms numericFailure139
#print axioms not_windowWidth139
#print axioms perCoinGate139_at_instance
#print axioms instance_separation139
#print axioms perXGateDegree139
#print axioms perXGate139
#print axioms windowWeightBand139
#print axioms mixture_noGo139
#print axioms restrictedGate139_iff_perCoinGate139
#print axioms perCoinGate139_of_restrictedGate139
#print axioms restrictedGate139_of_perCoinGate139
#print axioms pointwise139_iff_perCoinGate139
#print axioms pointwise139_of_restrictedGate139
#print axioms onestep139_of_restrictedGate139
#print axioms recursive139_of_restrictedGate139
#print axioms assembly139_of_restrictedGate139
#print axioms sharp139_of_restrictedGate139
#print axioms tilde139_of_restrictedGate139
#print axioms synthesis139_of_restrictedGate139
#print axioms canonical139_of_pointwise139
#print axioms not_perCoinSelector139
#print axioms not_fullRange139
#print axioms mint139_verdict

end Mint139

end FrontierB3bMint
