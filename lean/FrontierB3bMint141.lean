/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_141
  (`RestrictedGate134` attempt — the per-coin gate existence for
  middle thresholds `1≤j≤n`, `n≥10`, outside the seven-level budget;
  the last direct-AW15 analytic residue):

  Mint134 isolated `RestrictedGate134` (≡ `PerCoinGate134` ≡
  `Pointwise126`) and discharged it at `j = 0`, at `j > n`,
  below `n = 10`, and in the explicit six-level budget regime
  `n ≤ dfunBound134 n ε`.  Mint126 meanwhile exhibited the canonical
  coin coverage (`canonCoverSet126 : WindowGood112 · (ε/2)`) and the
  exact equivalence `BsetCover126 ↔ Pointwise126`, so the panel
  exactness upgrade of Mint124/125 is, by now, exactly the pointwise
  per-coin gate existence.  This mint attacks `RestrictedGate134`
  again, strengthens the explicit budget to a seven-level bound,
  and re-isolates the exact minimal residue as one named field,
  `RestrictedGate141` (≡ `PerCoinGate141`):

  * THE SEVEN-LEVEL `Dfun89` LOWER BOUND (DISCHARGED, NEW in-file):
    `dfunLower141` — `Dfun89 n ε ≥ ⌈√(n·(ln(1/ε)+30))⌉ +
    3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
    9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
    27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
    81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
    243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉ +
    729·⌈√((n/1000000)·(ln(1/(((((((ε/4)/4)/4)/4)/4)/4))+30))⌉`
    for `n ≥ 10000000`,
    directly from `Mint89.Dfun89_eq_ge` six times plus
    `dfunLower129` at the sub-step
    `(((((((n/10)/10)/10)/10)/10)/10, (((((((ε/4)/4)/4)/4)/4)/4/4))`
    (with `((((((n/10)/10)/10)/10)/10)/10 = n/1000000`).  Below
    `n = 10000000` the bound is Mint134's six-level
    `dfunBound134 n ε` (`dfunLower134`).  Hence
    `perCoinGate141_of_budget`: wherever
    `n ≤ dfunBound141 n ε` the full-range gate
    (degree `≤ n`) witnesses the per-coin gate for every coin
    — a strictly stronger checkable sufficient condition than
    Mint134's six-level budget when `n ≥ 10000000`
    (`dfunBound141_ge_134`).
  * THE CANONICAL COIN COVERAGE (DISCHARGED, carried from Mint126):
    `canonicalCoverage141` (window-good fraction `≥ 1 − ε/2`),
    `canonCover141` (cover `WindowGood112 · (ε/2)`, bad fraction
    `≤ ε/4`, cover definitional), and `coinCanonFractions141`
    (all three `CoinCanon125` fraction bounds: Bset `≤ ε/4`, both
    tails at `ε/2` `≤ (ε/2)/4`).  Also `panelFamily141` /
    `panelFamily_degree141` carry Mint124's selector-free panel
    family (`P r j = ComposedGate74 (A r j) (B r j) (G r j)`,
    degree `≤ Dfun89`) as the fractional precursor; the upgrade
    to exact pointwise reading at `Dfun89` budget is exactly
    `Pointwise141` (≡ `BsetCover141` by Mint126's exact
    equivalence, carried here).
  * THE NARROWED RESIDUE (NAMED, NOT discharged):
    `RestrictedGate141` — for `10 ≤ n`, `0 < ε < 1/4`,
    `dfunBound141 n ε < n`, every canonical coin `r` and
    every `1 ≤ j ≤ n` admits a gate of degree `≤ Dfun89 n ε`
    reading `thrBit j x` on every window-good `x` for that
    coin (window at `ε/2`).  Proved below
    (`restrictedGate141_iff_perCoinGate141`) to be *exactly*
    `PerCoinGate141`: forward is specialization; backward is
    a case split over the discharged regimes (`j = 0`
    constant gate, `j > n` zero gate, the seven-level
    budget regime, and `RestrictedGate141` itself) — so the
    residue is the middle thresholds at large `n`, outside
    the strengthened budget, no more and no less.  The
    monotone bridge `restrictedGate141_of_restrictedGate134`
    records that the seven-level regime covers Mint134's.
  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `RestrictedGate141 → PerCoinGate141 → Pointwise141 →
    OneStep141 →` Mint72 construction, Mint46 recursive,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP — including sharp/Tilde/CAPP at the
    narrowed field.
  * Degenerate `n = 0` is excluded from the per-coin
    statement (`10 ≤ n`); the full-range gate needs
    `0 < n` for the weight window.

  Verdict: PARTIAL with the single minimal named sub-field
  `RestrictedGate141` (≡ `PerCoinGate141` ≡ `Pointwise126`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint134

namespace FrontierB3bMint

open Filter Classical

namespace Mint141

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint134's `OneStep134`. -/
def OneStep141 : Prop :=
  Mint134.OneStep134

/-- DISCHARGED: `OneStep141` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep141_iff :
    OneStep141 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint134.oneStep134_iff

/-- The pointwise field attempted here: Mint134's `Pointwise134`. -/
def Pointwise141 : Prop :=
  Mint134.Pointwise134

/-- DISCHARGED: `Pointwise141` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise141_iff :
    Pointwise141 ↔ Mint112.PointwiseOnWindow112 :=
  Mint134.pointwise134_iff

/-- The per-coin field attempted here: Mint134's `PerCoinGate134`. -/
def PerCoinGate141 : Prop :=
  Mint134.PerCoinGate134

/-- DISCHARGED: `PerCoinGate141` is definitionally
Mint134's `PerCoinGate134`. -/
theorem perCoinGate141_iff :
    PerCoinGate141 ↔ Mint134.PerCoinGate134 :=
  Iff.rfl

/-- DISCHARGED: `PerCoinGate141` is Mint134's `PerCoinGate134`. -/
theorem perCoinGate141_eq_134 :
    PerCoinGate141 = Mint134.PerCoinGate134 :=
  rfl

/-- The panel alias (Mint126's `ProductCoin126`): the selector-free
panel of Mint124/125/126. -/
def ProductCoin141 : Prop :=
  Mint126.ProductCoin126

/-! ## The canonical coin coverage (DISCHARGED, carried from Mint126) -/

/-- DISCHARGED (Mint126 by application): the window-good
fraction over the canonical coins is `≥ 1 − ε/2`
unconditionally. -/
theorem canonicalCoverage141 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint126.canonicalWindowGood126 n hn x ε hε0 hε4

/-- DISCHARGED (Mint126 by application): the exhibited canonical
Bset-cover `canonCoverSet126 := WindowGood112 · (ε/2)` covers
every window-good canonical coin (definitionally) and its bad
fraction is `≤ ε/4` unconditionally. -/
theorem canonCover141 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint126.canonCover126 n hn x ε hε0 hε4

/-- DISCHARGED (Mint126 by application): the three
`CoinCanon125` fraction bounds on the canonical data — Bset
`≤ ε/4`, lower and upper tails at `ε/2` `≤ (ε/2)/4`. -/
theorem coinCanonFractions141 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ((((Finset.univ.filter
      (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint75.UpperBad75 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) :=
  Mint126.coinCanonFractions126 n hn x ε hε0 hε4

/-! ## The selector-free panel family (DISCHARGED, carried) -/

/-- DISCHARGED, carried from Mint126 (Mint124's panel): the
selector-free uniform panel family, conditional on the panel
alias — single family `P r j = ComposedGate74 (A r j) (B r j) (G r j)`,
degree `≤ Dfun89 n ε`, reading `thrBit j x` on `(¬BandBad75) ∩ Bset`
over its existential `σOf`. -/
theorem panelFamily141 (hP : ProductCoin141)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint75.UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint126.panelFamily126 hP n ε hn hε0 hε4

/-- DISCHARGED (the panel family is `Dfun89`-bounded):
Mint126 by application. -/
theorem panelFamily_degree141 (hP : ProductCoin141)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint126.panelFamily_degree126 hP n ε hn hε0 hε4

/-! ## The seven-level `Dfun89` lower bound (DISCHARGED, NEW in-file) -/

/-- The seven-level explicit lower bound on `Dfun89`: for
`n ≥ 10000000`, `⌈√(n·(ln(1/ε)+30))⌉ +
3·⌈√((n/10)·(ln(1/(ε/4))+30))⌉ +
9·⌈√((n/100)·(ln(1/((ε/4)/4))+30))⌉ +
27·⌈√((n/1000)·(ln(1/(((ε/4)/4)/4))+30))⌉ +
81·⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉ +
243·⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉ +
729·⌈√((n/1000000)·(ln(1/(((((((ε/4)/4)/4)/4)/4))+30))⌉`; otherwise
Mint134's six-level `dfunBound134 n ε`.  The
`3·`/`9·`/`27·`/`81·`/`243·`/`729·` factors are `Dfun89`'s own
recurrence coefficients, so this is the best explicit bound
obtained by unrolling six steps. -/
noncomputable def dfunBound141 (n : Nat) (ε : ℝ) : Nat :=
  if 10000000 ≤ n then
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) +
      3 * Nat.ceil (Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / (ε / 4)) + 30))) +
      9 * Nat.ceil (Real.sqrt (((n / 100 : Nat) : ℝ) * (Real.log (1 / ((ε / 4) / 4)) + 30))) +
      27 * Nat.ceil (Real.sqrt (((n / 1000 : Nat) : ℝ) * (Real.log (1 / (((ε / 4) / 4) / 4)) + 30))) +
      81 * Nat.ceil (Real.sqrt (((n / 10000 : Nat) : ℝ) * (Real.log (1 / ((((ε / 4) / 4) / 4) / 4)) + 30))) +
      243 * Nat.ceil (Real.sqrt (((n / 100000 : Nat) : ℝ) * (Real.log (1 / (((((ε / 4) / 4) / 4) / 4) / 4)) + 30))) +
      729 * Nat.ceil (Real.sqrt (((n / 1000000 : Nat) : ℝ) * (Real.log (1 / ((((((ε / 4) / 4) / 4) / 4) / 4) / 4)) + 30)))
  else
    Mint134.dfunBound134 n ε

/-- DISCHARGED, NEW in this mint (seven-level lower bound on
`Dfun89`): `dfunBound141 n ε ≤ Dfun89 n ε` for `n ≥ 10`.
For `n ≥ 10000000` all unrolling steps apply:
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
⌈√((n/10000)·(ln(1/((((ε/4)/4)/4)/4))+30))⌉`,
`Dfun89 (((((n/10)/10)/10)/10)/10) ((((ε/4)/4)/4)/4) =
3·Dfun89 ((((((n/10)/10)/10)/10)/10)/10) ((((((ε/4)/4)/4)/4)/4)/4) +
⌈√((n/100000)·(ln(1/((((((ε/4)/4)/4)/4)/4))+30))⌉`,
with `Dfun89 (((((((n/10)/10)/10)/10)/10)/10) ((((((ε/4)/4)/4)/4)/4)/4) ≥
⌈√((n/1000000)·(ln(1/(((((((ε/4)/4)/4)/4)/4)/4))+30))⌉`
(`dfunLower129` at
`((((((n/10)/10)/10)/10)/10)/10, (((((((ε/4)/4)/4)/4)/4)/4)`, using
`((((((n/10)/10)/10)/10)/10)/10 = n/1000000`); below `10000000`
this is `dfunLower134` directly. -/
theorem dfunLower141 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    dfunBound141 n ε ≤ Mint89.Dfun89 n ε := by
  by_cases h10000000 : 10000000 ≤ n
  · have h10sub : 10 ≤ n / 10 := by omega
    have h10sub2 : 10 ≤ (n / 10) / 10 := by omega
    have h10sub3 : 10 ≤ ((n / 10) / 10) / 10 := by omega
    have h10sub4 : 10 ≤ (((n / 10) / 10) / 10) / 10 := by omega
    have h10sub5 : 10 ≤ ((((n / 10) / 10) / 10) / 10) / 10 := by omega
    have h10sub6 : 10 ≤ (((((n / 10) / 10) / 10) / 10) / 10) / 10 := by omega
    have hdiv : (n / 10) / 10 = n / 100 := by omega
    have hdiv2 : ((n / 10) / 10) / 10 = n / 1000 := by omega
    have hdiv3 : (((n / 10) / 10) / 10) / 10 = n / 10000 := by omega
    have hdiv4 : ((((n / 10) / 10) / 10) / 10) / 10 = n / 100000 := by omega
    have hdiv5 : (((((n / 10) / 10) / 10) / 10) / 10) / 10 = n / 1000000 := by omega
    have h1 := Mint89.Dfun89_eq_ge n ε hn
    have h2 := Mint89.Dfun89_eq_ge (n / 10) (ε / 4) h10sub
    have h3 := Mint89.Dfun89_eq_ge ((n / 10) / 10) ((ε / 4) / 4) h10sub2
    have h4 := Mint89.Dfun89_eq_ge (((n / 10) / 10) / 10) (((ε / 4) / 4) / 4) h10sub3
    have h5 := Mint89.Dfun89_eq_ge ((((n / 10) / 10) / 10) / 10) ((((ε / 4) / 4) / 4) / 4) h10sub4
    have h6 := Mint89.Dfun89_eq_ge (((((n / 10) / 10) / 10) / 10) / 10) (((((ε / 4) / 4) / 4) / 4) / 4) h10sub5
    have h7 := Mint129.dfunLower129 ((((((n / 10) / 10) / 10) / 10) / 10) / 10) (((((((ε / 4) / 4) / 4) / 4) / 4) / 4)) h10sub6
    rw [hdiv5] at h6 h7
    rw [hdiv4] at h5 h6
    rw [hdiv3] at h4 h5
    rw [hdiv2] at h3 h4
    rw [hdiv] at h2 h3
    unfold dfunBound141
    split_ifs
    · omega
  · unfold dfunBound141
    split_ifs
    exact Mint134.dfunLower134 n ε hn

/-- DISCHARGED (the seven-level bound dominates Mint134's
six-level bound): `dfunBound141 n ε ≥ dfunBound134 n ε` for
every `(n, ε)` — the extra `729·⌈√(…)⌉` summand is
nonnegative, strict improvement for `n ≥ 10000000`. -/
theorem dfunBound141_ge_134 (n : Nat) (ε : ℝ) :
    Mint134.dfunBound134 n ε ≤ dfunBound141 n ε := by
  unfold dfunBound141 Mint134.dfunBound134
  split_ifs <;> omega

/-- DISCHARGED (the seven-level bound dominates Mint129's
single-level `√` bound): `dfunBound141 n ε` is at least
`⌈√(n·(ln(1/ε)+30))⌉` for every `(n, ε)`. -/
theorem dfunBound141_ge_sqrt (n : Nat) (ε : ℝ) :
    Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ≤
      dfunBound141 n ε :=
  le_trans (Mint134.dfunBound134_ge_sqrt n ε) (dfunBound141_ge_134 n ε)

/-- DISCHARGED, NEW in this mint (the seven-level budget
regime): wherever the concrete inequality
`n ≤ dfunBound141 n ε` holds, the per-coin gate exists
for every coin `r` and threshold `j` — the full-range
gate has degree `≤ n ≤ dfunBound141 n ε ≤ Dfun89 n ε`
(`dfunLower141`) and reads `thrBit` on every `x`, hence
on every window-good `x`.  This strictly strengthens
Mint134's six-level budget when `n ≥ 10000000`. -/
theorem perCoinGate141_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x := by
  intro r j
  obtain ⟨G, hdeg, hread⟩ := Mint134.fullRangeGate134 (by omega : 0 < n) j
  exact ⟨G, fun s hs => le_trans (hdeg s hs) (le_trans hD (dfunLower141 n ε hn)),
    fun x _ => hread x⟩

/-- DISCHARGED (the seven-level budget gives Mint134's
abstract budget `n ≤ Dfun89 n ε`). -/
theorem budget141_le_Dfun (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hD : n ≤ dfunBound141 n ε) :
    n ≤ Mint89.Dfun89 n ε :=
  le_trans hD (dfunLower141 n ε hn)

/-- DISCHARGED, NEW in this mint (the seven-level budget
recovers Mint134's six-level budget regime): wherever
`n ≤ dfunBound134 n ε`, the per-coin gate exists for
every coin — by `dfunBound141_ge_134` and
`perCoinGate141_of_budget`. -/
theorem perCoinGate141_of_budget134 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint134.dfunBound134 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate141_of_budget n hn ε (le_trans hD (dfunBound141_ge_134 n ε))

/-- DISCHARGED (the `√`-budget regime, Mint129, recovered
from the seven-level bound since it dominates it). -/
theorem perCoinGate141_of_sqrtBudget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ)
    (hD : n ≤ Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  perCoinGate141_of_budget n hn ε (le_trans hD (dfunBound141_ge_sqrt n ε))

/-! ## The narrowed residue (NAMED, NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `RestrictedGate141` (NOT
discharged): the per-coin gate existence restricted to
the genuinely open regime — middle thresholds
`1 ≤ j ≤ n`, `10 ≤ n`, `0 < ε < 1/4`, and outside the
seven-level budget (`dfunBound141 n ε < n`).  Shown below
to be exactly `PerCoinGate141`. -/
def RestrictedGate141 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    dfunBound141 n ε < n →
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat), 1 ≤ j → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (monotone bridge): Mint134's narrowed field
implies this mint's — the seven-level outside-budget
hypothesis `dfunBound141 n ε < n` entails
`dfunBound134 n ε < n` (`dfunBound141_ge_134`), so
Mint134's field applies.  The seven-level regime is a
strictly wider discharged region. -/
theorem restrictedGate141_of_restrictedGate134
    (h : Mint134.RestrictedGate134) :
    RestrictedGate141 := by
  intro n ε hn hε0 hε4 hB r j hj1 hjn
  apply h n ε hn hε0 hε4 _ r j hj1 hjn
  linarith [dfunBound141_ge_134 n ε]

/-- DISCHARGED (forward): `PerCoinGate141` implies the
restricted field — specialization. -/
theorem restrictedGate141_of_perCoinGate141 (h : PerCoinGate141) :
    RestrictedGate141 := by
  intro n ε hn hε0 hε4 _hB r j _hj1 _hjn
  exact h n ε hn hε0 hε4 r j

/-- DISCHARGED (backward): the restricted field plus
Mint134's discharged regimes give the full per-coin
field.  Case split: `j = 0` (constant-`1` gate, degree
`0`), `n < j` (zero gate), `1 ≤ j ≤ n` with
`n ≤ dfunBound141 n ε` (seven-level budget, full-range
gate), and `1 ≤ j ≤ n` with `dfunBound141 n ε < n`
(the restricted field itself). -/
theorem perCoinGate141_of_restrictedGate141 (h : RestrictedGate141) :
    PerCoinGate141 := by
  intro n ε hn hε0 hε4 r j
  by_cases hj0 : j = 0
  · subst hj0
    exact Mint134.perCoinGate_at_zero134 n r ε
  · by_cases hjn : n < j
    · exact Mint134.perCoinGate_at_gt134 hjn r ε
    · by_cases hB : n ≤ dfunBound141 n ε
      · exact perCoinGate141_of_budget n hn ε hB r j
      · push Not at hB
        have hj1 : 1 ≤ j := by omega
        have hjn' : j ≤ n := by omega
        exact h n ε hn hε0 hε4 hB r j hj1 hjn'

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the narrowed residue is the full per-coin field —
`RestrictedGate141` is `PerCoinGate141`, no more and
no less. -/
theorem restrictedGate141_iff_perCoinGate141 :
    RestrictedGate141 ↔ PerCoinGate141 :=
  ⟨perCoinGate141_of_restrictedGate141,
   restrictedGate141_of_perCoinGate141⟩

/-- DISCHARGED (the pointwise field equals the per-coin
field): Mint134's exact equivalence by application. -/
theorem pointwise141_iff_perCoinGate141 :
    Pointwise141 ↔ PerCoinGate141 :=
  Mint134.pointwise134_iff_perCoinGate134

/-- DISCHARGED (forward): the pointwise field gives the
per-coin gate — Mint134 by application. -/
theorem perCoinGate141_of_pointwise141 (h : Pointwise141) :
    PerCoinGate141 :=
  Mint134.perCoinGate134_of_pointwise134 h

/-- DISCHARGED (backward): the per-coin gate gives the
pointwise field — Mint134 by application. -/
theorem pointwise141_of_perCoinGate141 (h : PerCoinGate141) :
    Pointwise141 :=
  Mint134.pointwise134_of_perCoinGate134 h

/-- DISCHARGED (the restricted field gives the pointwise
field, via the exact equivalence). -/
theorem pointwise141_of_restrictedGate141 (h : RestrictedGate141) :
    Pointwise141 :=
  pointwise141_of_perCoinGate141 (perCoinGate141_of_restrictedGate141 h)

/-! ## The `j = 0` / `j > n` / base regimes (DISCHARGED, by application) -/

/-- DISCHARGED (the `j = 0` constant gate, Mint134). -/
theorem perCoinGate_at_zero141 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit 0 x :=
  Mint134.perCoinGate_at_zero134 n r ε

/-- DISCHARGED (the `j > n` zero gate, via Mint134). -/
theorem perCoinGate_at_gt141 {n j : Nat} (hnj : n < j)
    (r : Fin (Mint111.RrCanon n)) (ε : ℝ) :
    ∃ P : PolyF2Gate (Fin n × Fin 2),
      P.DegreeBound (Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
        P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint134.perCoinGate_at_gt134 hnj r ε

/-- DISCHARGED (the base regime `n < 10`, via Mint134). -/
theorem perCoinGate141_base (n : Nat) (hn0 : 0 < n) (hn : n < 10)
    (ε : ℝ) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint134.perCoinGate134_base n hn0 hn ε

/-- DISCHARGED (the full-range gate, via Mint134): degree
`≤ n`, reads `thrBit` on every `x`. -/
theorem fullRangeGate141 {n : Nat} (hn : 0 < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint134.fullRangeGate134 hn j

/-- DISCHARGED (degree absorption into `Dfun89`, Mint134). -/
theorem degreeAbsorption141 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint134.degreeAbsorption134 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint134). -/
theorem degreeBudget141 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint134.degreeBudget134 n ε hε0 hε4

/-- DISCHARGED (the per-`x` gate, Mint134). -/
theorem perXGate141 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (w : Nat), (w : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < w) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint134.perXGate134 n hn ε _hε0 _hε4 x r h j

/-- DISCHARGED (the window-weight band, Mint134). -/
theorem windowWeightBand141 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε :=
  Mint134.windowWeightBand134 n x ε r h

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical141_of_pointwise141 (h : Pointwise141) :
    Mint111.CanonicalComposed111 :=
  Mint134.canonical134_of_pointwise134 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction141 (hstep : OneStep141) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint134.construction134 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive141 (hstep : OneStep141) :
    Mint46.AW15_RecursiveConstruction :=
  Mint134.recursive134 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint134, via Mint73). -/
theorem sharp141_of_perCoinGate141 (h : PerCoinGate141) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint134.sharp134_of_perCoinGate134 h

/-- DISCHARGED: the sharp AW15 bound from the restricted
field (via the exact equivalence). -/
theorem sharp141_of_restrictedGate141 (h : RestrictedGate141) :
    Mint46.AW15_ThresholdPolySharp :=
  sharp141_of_perCoinGate141 (perCoinGate141_of_restrictedGate141 h)

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_141 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep141) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint134.assemblyVia54_134 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the one-step field. -/
theorem onestep141_of_pointwise141 (h : Pointwise141) :
    OneStep141 :=
  Mint134.onestep134_of_pointwise134 h

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive141_of_pointwise141 (h : Pointwise141) :
    Mint46.AW15_RecursiveConstruction :=
  Mint134.recursive134_of_pointwise134 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly141_of_pointwise141 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise141) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint134.assembly134_of_pointwise134 hI3 h

/-- DISCHARGED (reduction): the per-coin field implies the
recursive construction (via `Pointwise141`). -/
theorem recursive141_of_perCoinGate141 (h : PerCoinGate141) :
    Mint46.AW15_RecursiveConstruction :=
  Mint134.recursive134_of_perCoinGate134 h

/-- DISCHARGED (reduction): the per-coin field implies Mint42
whole-cube assembly (via `Pointwise141`). -/
theorem assembly141_of_perCoinGate141 {I3 : ℝ} (hI3 : 0 < I3)
    (h : PerCoinGate141) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint134.assembly134_of_perCoinGate134 hI3 h

/-- DISCHARGED (reduction): the restricted field implies
the recursive construction. -/
theorem recursive141_of_restrictedGate141 (h : RestrictedGate141) :
    Mint46.AW15_RecursiveConstruction :=
  recursive141_of_perCoinGate141 (perCoinGate141_of_restrictedGate141 h)

/-- DISCHARGED (reduction): the restricted field implies
Mint42 whole-cube assembly. -/
theorem assembly141_of_restrictedGate141 {I3 : ℝ} (hI3 : 0 < I3)
    (h : RestrictedGate141) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly141_of_perCoinGate141 hI3 (perCoinGate141_of_restrictedGate141 h)

/-- DISCHARGED: the Mint27 Tilde engine from the per-coin
field (Mint54 chain). -/
theorem tilde141_of_perCoinGate141 {γ : ℝ} (hγ : 0 < γ)
    (h : PerCoinGate141) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint134.tilde134_of_perCoinGate134 hγ h

/-- DISCHARGED: the Mint27 Tilde engine from the
restricted field (Mint54 chain). -/
theorem tilde141_of_restrictedGate141 {γ : ℝ} (hγ : 0 < γ)
    (h : RestrictedGate141) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint134.tilde134_of_perCoinGate134 hγ (perCoinGate141_of_restrictedGate141 h)

/-- DISCHARGED: Mint32 corrected CAPP from the per-coin
field (Mint54 chain). -/
theorem synthesis141_of_perCoinGate141 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : PerCoinGate141) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint134.synthesis134_of_perCoinGate134 hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED: Mint32 corrected CAPP from the restricted
field (Mint54 chain). -/
theorem synthesis141_of_restrictedGate141 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : RestrictedGate141) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint134.synthesis134_of_perCoinGate134 hε0 hε1 hγ0 hγ W0
    (perCoinGate141_of_restrictedGate141 h)

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector141 : ¬ Mint126.PerCoinSelector126 :=
  Mint134.not_perCoinSelector134

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange141 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint134.not_fullRange134

/-- Verdict record for Mint141 (content-carrying): the
seven-level lower bound `dfunBound141 n ε ≤ Dfun89 n ε`
(`dfunLower141`) dominates Mint134's six-level bound; the
canonical coin coverage (window-good fraction `≥ 1 − ε/2`,
cover `WindowGood112 · (ε/2)` with bad fraction `≤ ε/4`,
three `CoinCanon125` fractions) holds unconditionally; the
selector-free panel family is carried at degree `≤ Dfun89`;
the full-range gate reads `thrBit` on every `x` at degree
`≤ n` and closes the per-coin field wherever
`n ≤ dfunBound141 n ε` (`perCoinGate141_of_budget`); the
`j = 0` constant gate and `j > n` zero gate hold
unconditionally; `RestrictedGate141` is exactly the
per-coin field `PerCoinGate141`
(`restrictedGate141_iff_perCoinGate141`), which implies
the pointwise field, the one-step field, Mint46 recursive
construction, the sharp AW15 bound, Mint42 whole-cube
assembly, the Mint27 Tilde engine, and Mint32 corrected
CAPP; the selector and full-range routes stay refuted.
The per-coin gate existence at `1 ≤ j ≤ n`, `n ≥ 10`,
outside the seven-level budget regime is NOT discharged. -/
theorem mint141_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
      (∀ r : Fin (Mint111.RrCanon n),
        Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
      ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4)) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      dfunBound141 n ε ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      Mint134.dfunBound134 n ε ≤ dfunBound141 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      n ≤ dfunBound141 n ε →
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
    (RestrictedGate141 ↔ PerCoinGate141) ∧
    (Pointwise141 ↔ PerCoinGate141) ∧
    (Pointwise141 → OneStep141) ∧
    (Pointwise141 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise141 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate141 → Mint46.AW15_RecursiveConstruction) ∧
    (PerCoinGate141 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (PerCoinGate141 → Mint46.AW15_ThresholdPolySharp) ∧
    (RestrictedGate141 → Mint46.AW15_RecursiveConstruction) ∧
    (RestrictedGate141 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun n hn x ε h0 h4 => canonCover141 n hn x ε h0 h4,
   fun n hn ε => dfunLower141 n ε hn,
   fun n _hn ε => dfunBound141_ge_134 n ε,
   fun n hn ε hD => perCoinGate141_of_budget n hn ε hD,
   fun n ε r => perCoinGate_at_zero141 n r ε,
   fun _n hn j => fullRangeGate141 hn j,
   not_perCoinSelector141, not_fullRange141,
   restrictedGate141_iff_perCoinGate141,
   pointwise141_iff_perCoinGate141,
   fun h => onestep141_of_pointwise141 h,
   fun h => recursive141_of_pointwise141 h,
   fun h => assembly141_of_pointwise141 hI3 h,
   fun h => recursive141_of_perCoinGate141 h,
   fun h => assembly141_of_perCoinGate141 hI3 h,
   fun h => sharp141_of_perCoinGate141 h,
   fun h => recursive141_of_restrictedGate141 h,
   fun h => sharp141_of_restrictedGate141 h⟩

#print axioms oneStep141_iff
#print axioms pointwise141_iff
#print axioms perCoinGate141_iff
#print axioms canonicalCoverage141
#print axioms canonCover141
#print axioms coinCanonFractions141
#print axioms panelFamily141
#print axioms panelFamily_degree141
#print axioms dfunLower141
#print axioms dfunBound141_ge_134
#print axioms dfunBound141_ge_sqrt
#print axioms perCoinGate141_of_budget
#print axioms budget141_le_Dfun
#print axioms perCoinGate141_of_budget134
#print axioms perCoinGate141_of_sqrtBudget
#print axioms restrictedGate141_of_restrictedGate134
#print axioms restrictedGate141_of_perCoinGate141
#print axioms perCoinGate141_of_restrictedGate141
#print axioms restrictedGate141_iff_perCoinGate141
#print axioms pointwise141_iff_perCoinGate141
#print axioms perCoinGate141_of_pointwise141
#print axioms pointwise141_of_perCoinGate141
#print axioms pointwise141_of_restrictedGate141
#print axioms perCoinGate_at_zero141
#print axioms perCoinGate_at_gt141
#print axioms perCoinGate141_base
#print axioms fullRangeGate141
#print axioms degreeAbsorption141
#print axioms degreeBudget141
#print axioms perXGate141
#print axioms windowWeightBand141
#print axioms canonical141_of_pointwise141
#print axioms construction141
#print axioms recursive141
#print axioms sharp141_of_perCoinGate141
#print axioms sharp141_of_restrictedGate141
#print axioms assemblyVia54_141
#print axioms onestep141_of_pointwise141
#print axioms recursive141_of_pointwise141
#print axioms assembly141_of_pointwise141
#print axioms recursive141_of_perCoinGate141
#print axioms assembly141_of_perCoinGate141
#print axioms recursive141_of_restrictedGate141
#print axioms assembly141_of_restrictedGate141
#print axioms tilde141_of_perCoinGate141
#print axioms tilde141_of_restrictedGate141
#print axioms synthesis141_of_perCoinGate141
#print axioms synthesis141_of_restrictedGate141
#print axioms not_perCoinSelector141
#print axioms not_fullRange141
#print axioms mint141_verdict

end Mint141

end FrontierB3bMint
