/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_112
  (`ComposedPointwise111` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint111 isolated the single named field `ComposedPointwise111`
  (= `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint111
  discharged the unpack/pack roundtrip, the per-coin composed
  evaluation, the good-fraction/union-bound accounting with
  `fullClosure111`, the degree absorption chain into `Dfun89`,
  the composition into `OneStep111`, and — new in that mint — the
  balanced sample map itself (`RrCanon`/`σOfCanon`/
  `canonicalBalanced111`).  This mint re-attacks that field and
  discharges a new piece around it (one loop of genuine,
  non-application mathematics):

  * THE UPPER SAMPLING TAIL ON THE CANONICAL COINS, DISCHARGED
    (NEW in this mint): `canonicalUpperBalanced112` proves the
    upper-tail fraction over the canonical coin space
    (`σOfCanon`) is `≤ ε/4` for every `x` (`n ≥ 10`,
    `0 < ε < 1/4`), by transporting the filter card along
    `finFunctionFinEquiv` exactly as Mint111 did for the lower
    tail and applying Mint65's `sampling_upper65`.  Mint111
    discharged only the lower (SampleBad) tail on the canonical
    coins; the two-sided window is now discharged on them.

  * THE WINDOW-GOOD FRACTION ON THE CANONICAL COINS, DISCHARGED
    (NEW in this mint): `canonicalWindowGood112` derives, by an
    explicit union-bound subset argument over the canonical
    coins, that the fraction of coins whose sampled mean lies
    in the two-sided window (`¬SampleBad ∧ ¬UpperBad`) is
    `≥ 1 − ε/2` — i.e. the window-bad fraction is `≤ ε/2`
    unconditionally, with no existential choice.

  * THE EXPLICIT SUBFAMILY-GOOD SET (NEW in this mint): taking
    `B := window-good at ε/2` (an explicit, named predicate over
    the canonical coins) gives bad fraction `≤ ε/4`
    unconditionally (`windowBadQuarter112`): the two tails at
    `ε/2` are each `≤ ε/8`, their union `≤ ε/4`.  The `B`
    existential of `ComposedPointwise111` is therefore
    eliminated: `B` is exhibited, not hypothesized.

  * THE MINIMAL NAMED REMAINDER (`PointwiseOnWindow112`, NOT
    discharged): with `σOf` discharged (Mint111) and `B`
    discharged (this mint), the residue is exactly the
    existence of the degree-`≤ Dfun89 n ε` family `P` reading
    `thrBit j x` pointwise on every window-good canonical coin
    (window at `ε/2`).  `canonical112_of_pointwise112` shows this
    plus the discharged pieces already imply
    `CanonicalComposed111` (Mint111, hence `ComposedPointwise111`
    and `OneStep111`), hence the Mint54 chain.  The original
    field `ComposedPointwise112` (= `ComposedPointwise111` =
    `Mint73.ComposedPointwise73 Dfun89`) is retained as an alias
    and shown to imply `OneStep112`.  The converse
    (`ComposedPointwise111 ⇒ PointwiseOnWindow112`) is NOT
    asserted: transferring an arbitrary witness family to the
    canonical coins is itself analytic work.

  * THE UNPACK + PACK ROUNDTRIP, PER-COIN EVALUATION,
    GOOD-FRACTION BOUND, DEGREE ABSORPTION: Mint111 counterparts
    by application (discharged).

  Verdict: PARTIAL with the single minimal named sub-field
  `PointwiseOnWindow112` (which implies `OneStep89` via the
  canonical chain), with `ComposedPointwise112` retained as the
  original alias field.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint111
import FrontierB3bMint65

namespace FrontierB3bMint

open Filter Classical

namespace Mint112

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint111's `OneStep111`,
i.e. Mint105's `OneStep105` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep112 : Prop :=
  Mint111.OneStep111

/-- DISCHARGED: `OneStep112` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep112_iff :
    OneStep112 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise112` (NOT discharged): Mint111's
`ComposedPointwise111` (= `Mint73.ComposedPointwise73 Dfun89`) —
the pointwise composed-gate correctness on the product coin
space.  Retained as the original alias field; the strictly
smaller minimal remainder is `PointwiseOnWindow112` below. -/
def ComposedPointwise112 : Prop :=
  Mint111.ComposedPointwise111

/-- DISCHARGED: `ComposedPointwise112` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise112_iff :
    ComposedPointwise112 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep112`. -/
theorem onestep112_of_composed112 (h : ComposedPointwise112) :
    OneStep112 :=
  Mint111.onestep111_of_composed111 h

/-! ## The unpack and pack roundtrip (DISCHARGED) -/

/-- DISCHARGED: unpack (Mint111 `composedUnpack111` by application). -/
theorem composedUnpack112 (h : ComposedPointwise112)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
          ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → B r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint111.composedUnpack111 h n ε hn hε0 hε4

/-- DISCHARGED: pack (Mint111 `composedPack111` by application). -/
theorem composedPack112
    (hPack : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
        (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
        (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
            ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
            ((((Finset.univ.filter
              (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
            (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → B r →
              (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) :
    ComposedPointwise112 :=
  Mint111.composedPack111 hPack

/-- DISCHARGED (the roundtrip closure). -/
theorem unpackPackRoundtrip112 (h : ComposedPointwise112) :
    ComposedPointwise112 :=
  composedPack112 (fun n ε hn hε0 hε4 => composedUnpack112 h n ε hn hε0 hε4)

/-- DISCHARGED (unpack-to-onestep closure). -/
theorem onestep112_of_unpack112 (h : ComposedPointwise112) :
    OneStep112 :=
  onestep112_of_composed112 (unpackPackRoundtrip112 h)

/-- DISCHARGED (bare pack-data sufficiency). -/
theorem onestep112_of_packData112
    (hPack : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
        (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
        (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
            ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
            ((((Finset.univ.filter
              (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
            (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → B r →
              (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) :
    OneStep112 :=
  onestep112_of_composed112 (composedPack112 hPack)

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band). -/
theorem perCoinSelectorEval112 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint111.perCoinSelectorEval111 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair). -/
theorem perCoinComposedGoodPair112 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint111.perCoinComposedGoodPair111 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound). -/
theorem goodFractionBound112 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint111.goodFractionBound111 hRr P Q hp hq

/-- DISCHARGED (union bound). -/
theorem unionBound112 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint111.unionBound111 hRr P Q

/-- DISCHARGED (one-step error closure `ε/4 + ε/4 ≤ ε`). -/
theorem goodFractionOnestep112 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint111.goodFractionOnestep111 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction). -/
theorem unionBadFraction112 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint111.unionBadFraction111 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (full closure). -/
theorem fullClosure112 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) ∧
    (2 * D + r ≤ Mint89.Dfun89 n ε) ∧
    (((2 * D + r : Nat) : ℝ) ≤
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    ((Mint89.Dfun89 n ε : ℝ) ≤
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    ((Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) :=
  Mint111.fullClosure111 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED (sampling tail, lower). -/
theorem samplingTail112 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint111.samplingTail111 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper). -/
theorem samplingTailUpper112 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint111.samplingTailUpper111 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption112 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint111.degreeAbsorption111 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget112 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint111.degreeBudget111 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain112 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint111.degreeAbsorptionChain111 hn hε0 hε4 hD hr

/-- DISCHARGED (flat-spectrum background, cited). -/
theorem tollOverflow112 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint111.tollOverflow111 n hn

/-! ## The upper tail on the canonical coins (DISCHARGED in this mint) -/

/-- The upper sampling-bad predicate on a sample `σ` (the complement
side of the two-sided window, Mint65's upper-tail event). -/
noncomputable def UpperBad112 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)

/-- The window-good predicate on a canonical coin: sampled mean in the
two-sided window (not bad on either side).  This is the explicit
subfamily-good set exhibited in this mint. -/
noncomputable def WindowGood112 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) : Prop :=
  ¬Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r) ∧
    ¬UpperBad112 n x ε (Mint111.σOfCanon n r)

/-- DISCHARGED, NEW in this mint (upper tail on the canonical coins):
the upper-bad fraction over the `RrCanon n` canonical coins is
`≤ ε/4` for every `x`.  Proof: transport the filter card along
`finFunctionFinEquiv` and apply Mint65's `sampling_upper65`. -/
theorem canonicalUpperBalanced112 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => UpperBad112 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 := by
  set e := (finFunctionFinEquiv :
    (Fin (Mint57.ceilDiv10 n) → Fin n) ≃
      Fin (n ^ Mint57.ceilDiv10 n)) with he
  have happly : ∀ r, Mint111.σOfCanon n r = e.symm r :=
    fun _r => rfl
  have hcard : (Finset.univ.filter
        (fun r : Fin (Mint111.RrCanon n) => UpperBad112 n x ε (Mint111.σOfCanon n r))).card =
      (Finset.univ.filter
        (fun σ => UpperBad112 n x ε σ)).card := by
    have hkey : Finset.univ.filter
          (fun r : Fin (Mint111.RrCanon n) => UpperBad112 n x ε (Mint111.σOfCanon n r))
        = (Finset.univ.filter (fun σ => UpperBad112 n x ε σ)).image e := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        exact ⟨e.symm r, happly r ▸ hr, Equiv.apply_symm_apply e r⟩
      · rintro ⟨σ, hσ, rfl⟩
        rw [happly (e σ), Equiv.symm_apply_apply]
        exact hσ
    rw [hkey, Finset.card_image_of_injective _ e.injective]
  rw [hcard]
  unfold Mint111.RrCanon
  rw [Nat.cast_pow]
  exact Mint65.sampling_upper65 n hn x ε hε0 hε4

/-- DISCHARGED, NEW in this mint (two-sided window-good fraction on
the canonical coins): the fraction of canonical coins with sampled
mean in the two-sided window is `≥ 1 − ε/2`.  Proof: explicit
union-bound subset argument — window-bad coins are contained in
the union of the two one-sided bad sets, whose cards are bounded
by `canonicalBalanced111` and `canonicalUpperBalanced112`. -/
theorem canonicalWindowGood112 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) := by
  have hR : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) := by
    exact_mod_cast Mint111.RrCanon_pos hn
  have hlow := Mint111.canonicalBalanced111 n hn x ε hε0 hε4
  have hup := canonicalUpperBalanced112 n hn x ε hε0 hε4
  have hsub : (Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)) ⊆
      (Finset.univ.filter (fun r => Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r))) ∪
        (Finset.univ.filter (fun r => UpperBad112 n x ε (Mint111.σOfCanon n r))) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    exact hr ⟨hcon.1, hcon.2⟩
  have hcardle := Finset.card_le_card hsub
  have hcardunion : ((Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)).card : ℝ) ≤
      ((Finset.univ.filter (fun r => Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r))).card : ℝ) +
        ((Finset.univ.filter (fun r => UpperBad112 n x ε (Mint111.σOfCanon n r))).card : ℝ) := by
    exact_mod_cast le_trans hcardle (Finset.card_union_le _ _)
  have hbad : (((Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ hR]
    calc ((Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)).card : ℝ)
        ≤ ((Finset.univ.filter (fun r => Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r))).card : ℝ) +
            ((Finset.univ.filter (fun r => UpperBad112 n x ε (Mint111.σOfCanon n r))).card : ℝ) :=
          hcardunion
      _ ≤ (ε / 4) * ((Mint111.RrCanon n : Nat) : ℝ) +
            (ε / 4) * ((Mint111.RrCanon n : Nat) : ℝ) := by
          gcongr
          · exact (div_le_iff₀ hR).1 hlow
          · exact (div_le_iff₀ hR).1 hup
      _ = ε / 2 * ((Mint111.RrCanon n : Nat) : ℝ) := by ring
  have htotal : (((Finset.univ.filter (fun r => WindowGood112 n x ε r)).card : ℝ) +
      ((Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)).card : ℝ)) =
      ((Mint111.RrCanon n : Nat) : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    simp
  have hgoodcard : (((Finset.univ.filter (fun r => WindowGood112 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) =
      1 - (((Finset.univ.filter (fun r => ¬WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) := by
    rw [eq_sub_iff_add_eq, ← add_div, htotal,
      div_self (by exact_mod_cast ne_of_gt (Mint111.RrCanon_pos hn))]
  linarith

/-- DISCHARGED, NEW in this mint (the explicit subfamily-good set):
with `B := WindowGood112 · · (ε/2)` the bad fraction over the
canonical coins is `≤ ε/4` unconditionally — the two tails at
`ε/2` are each `≤ ε/8`.  Proof: apply `canonicalWindowGood112`
at `ε/2` (so `ε/2 < 1/4`) and use the complement identity; the
`ε/2` rescaling puts the window-bad fraction at exactly the
`ε/4` budget `CanonicalComposed111` requires of `B`. -/
theorem windowBadQuarter112 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter (fun r => ¬WindowGood112 n x (ε / 2) r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 := by
  have hε0' : 0 < ε / 2 := by linarith
  have hε4' : ε / 2 < 1 / 4 := by linarith
  have hR : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) := by
    exact_mod_cast Mint111.RrCanon_pos hn
  have hgood := canonicalWindowGood112 n hn x (ε / 2) hε0' hε4'
  have htotal : (((Finset.univ.filter (fun r => WindowGood112 n x (ε / 2) r)).card : ℝ) +
      ((Finset.univ.filter (fun r => ¬WindowGood112 n x (ε / 2) r)).card : ℝ)) =
      ((Mint111.RrCanon n : Nat) : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    simp
  have hgoodcard : (((Finset.univ.filter (fun r => WindowGood112 n x (ε / 2) r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) =
      1 - (((Finset.univ.filter (fun r => ¬WindowGood112 n x (ε / 2) r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) := by
    rw [eq_sub_iff_add_eq, ← add_div, htotal,
      div_self (by exact_mod_cast ne_of_gt (Mint111.RrCanon_pos hn))]
  linarith

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED MINIMAL SUB-FIELD `PointwiseOnWindow112` (NOT discharged):
the existence of the degree-`≤ Dfun89 n ε` family `P` reading
`thrBit j x` pointwise on every window-good canonical coin
(window at `ε/2`, `σOfCanon` the canonical sample map, coin count
`RrCanon n`).  With `σOf` (Mint111 `canonicalBalanced111`) and `B`
(`windowBadQuarter112`, this mint) both exhibited, this is the
exact residue: see `canonical112_of_pointwise112`. -/
def PointwiseOnWindow112 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)), WindowGood112 n x (ε / 2) r →
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (sufficiency): the minimal remainder implies Mint111's
canonical form `CanonicalComposed111` — take `B` to be the explicit
window-good set at `ε/2`, whose bad fraction is `≤ ε/4` by
`windowBadQuarter112`, the sampling conjunct by
`canonicalBalanced111`, and the pointwise reading directly from
the window-good hypothesis. -/
theorem canonical112_of_pointwise112 (h : PointwiseOnWindow112) :
    Mint111.CanonicalComposed111 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x
  exact ⟨fun r => WindowGood112 n x (ε / 2) r, fun r => Classical.propDecidable _,
    windowBadQuarter112 n hn x ε hε0 hε4,
    Mint111.canonicalBalanced111 n hn x ε hε0 hε4,
    fun r _hr hrwg => hper j hj x r hrwg⟩

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise112`. -/
theorem composed112_of_pointwise112 (h : PointwiseOnWindow112) :
    ComposedPointwise112 :=
  Mint111.composed111_of_canonical111 (canonical112_of_pointwise112 h)

/-- DISCHARGED (reduction): the minimal remainder implies `OneStep112`. -/
theorem onestep112_of_pointwise112 (h : PointwiseOnWindow112) :
    OneStep112 :=
  onestep112_of_composed112 (composed112_of_pointwise112 h)

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction112 (hstep : OneStep112) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint111.construction111 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive112 (hstep : OneStep112) :
    Mint46.AW15_RecursiveConstruction :=
  Mint111.recursive111 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_112 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep112) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint111.assemblyVia54_111 hγ hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive112_of_pointwise112 (h : PointwiseOnWindow112) :
    Mint46.AW15_RecursiveConstruction :=
  recursive112 (onestep112_of_pointwise112 h)

/-- DISCHARGED (reduction): the minimal remainder implies the sharp
probabilistic construction. -/
theorem construction112_of_pointwise112 (h : PointwiseOnWindow112) :
    Mint72.SharpProbabilisticConstruction72 :=
  construction112 (onestep112_of_pointwise112 h)

/-- DISCHARGED (reduction): the minimal remainder implies Mint42
whole-cube assembly. -/
theorem assembly112_of_pointwise112 {γ : ℝ} (hγ : 0 < γ)
    (h : PointwiseOnWindow112) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  assemblyVia54_112 hγ (onestep112_of_pointwise112 h)

/-- Verdict record for Mint112 (content-carrying): the upper and
two-sided window fractions on the canonical coins hold
unconditionally (`canonicalUpperBalanced112`,
`canonicalWindowGood112`), the explicit subfamily-good set
`WindowGood112 · · (ε/2)` has bad fraction `≤ ε/4`
(`windowBadQuarter112`), and the whole chain (recursive →
sharp → whole-cube assembly) follows from the single minimal
named sub-field `PointwiseOnWindow112` (and, via the alias,
from `ComposedPointwise112`). -/
theorem mint112_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ.filter
        (fun r => UpperBad112 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise112 → OneStep112) ∧
    (PointwiseOnWindow112 → OneStep112) ∧
    (PointwiseOnWindow112 → Mint46.AW15_RecursiveConstruction) ∧
    (PointwiseOnWindow112 → Mint42.RemainingField_WholeCubeAssembly γ) :=
  ⟨fun n hn x ε h0 h4 => canonicalUpperBalanced112 n hn x ε h0 h4,
   Mint89.hrec89,
   fun h => onestep112_of_composed112 h,
   fun h => onestep112_of_pointwise112 h,
   fun h => recursive112_of_pointwise112 h,
   fun h => assembly112_of_pointwise112 hγ h⟩

#print axioms perCoinSelectorEval112
#print axioms perCoinComposedGoodPair112
#print axioms composedUnpack112
#print axioms composedPack112
#print axioms unpackPackRoundtrip112
#print axioms onestep112_of_unpack112
#print axioms onestep112_of_packData112
#print axioms goodFractionBound112
#print axioms unionBound112
#print axioms goodFractionOnestep112
#print axioms unionBadFraction112
#print axioms fullClosure112
#print axioms samplingTail112
#print axioms samplingTailUpper112
#print axioms degreeAbsorption112
#print axioms degreeBudget112
#print axioms degreeAbsorptionChain112
#print axioms tollOverflow112
#print axioms onestep112_of_composed112
#print axioms construction112
#print axioms recursive112
#print axioms assemblyVia54_112
#print axioms mint112_verdict
#print axioms canonicalUpperBalanced112
#print axioms canonicalWindowGood112
#print axioms windowBadQuarter112
#print axioms canonical112_of_pointwise112
#print axioms composed112_of_pointwise112
#print axioms onestep112_of_pointwise112

end Mint112

end FrontierB3bMint
